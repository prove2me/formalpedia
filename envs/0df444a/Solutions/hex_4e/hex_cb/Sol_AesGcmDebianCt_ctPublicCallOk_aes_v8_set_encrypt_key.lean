-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_aes_v8_set_encrypt_key
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:27:55.427513+00:00
-- url     : https://prove2.me/submissions/948940d4-c6c0-413a-9473-40fbf26f13ed

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_a1.hex_c9.Def_Arm64_ISA_Eval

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

abbrev T : CodeBlock := opensslDebianAesGcmCtText

theorem lib_text : opensslDebianAesGcmCtLib.text = opensslDebianAesGcmCtText := by
  unfold opensslDebianAesGcmCtLib; rfl

theorem text_code : opensslDebianAesGcmCtText.code = opensslDebianAesGcmCtPlacedCode := by
  unfold opensslDebianAesGcmCtText; rfl

theorem code_length : opensslDebianAesGcmCtPlacedCode.length = 67272 := by decide +kernel

theorem text_length : opensslDebianAesGcmCtLib.text.code.length = 67272 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmCtText.align = 32 := by unfold opensslDebianAesGcmCtText; rfl

theorem text_weak : opensslDebianAesGcmCtText.weakRefs = [] := by unfold opensslDebianAesGcmCtText; rfl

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

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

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

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 67272 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmCtPlacedCode from text_code, code_length] at this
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

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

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

theorem ex_ld1_1 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) false k t) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n))) := by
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

theorem externAt_none_of_fetch {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : p.fetchMem m pc = some i) : p.externAt? pc = none := by
  unfold Program.fetchMem at h
  cases hx : p.externAt? pc with
  | none => rfl
  | some f => simp [hx] at h

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

/-! ## The observation of one step -/

theorem hookName_none {p : Program} {pc : BitVec 64} (h : p.externAt? pc = none) :
    hookName? p pc = none := by
  unfold Program.externAt? Program.hookAtOff? at h
  rw [Option.or_eq_none_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.findSome?_eq_none_iff] at h1 h2
  unfold hookName?
  rw [Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
  constructor
  · rintro ⟨n, o⟩ hx
    have := h1 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all
  · rintro ⟨n, o⟩ hx
    have := h2 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all

theorem stepObs_exec {p : Program} {ar : String → Nat} {s : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) : stepObs p ar s = (s.pc, leakedValues i s) := by
  unfold stepObs
  rw [hookName_none (externAt_none_of_fetch hf), hf]

/-! ## Stop conditions -/

/-! ## Observational equivalence, backwards -/

section rules
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}


/-- One step of the simulation: the stops agree, the observations agree, and each step of the
first run is matched by a step of the second to states again included. -/
theorem obsIncluded_of_step {s₁ s₂ : State} (hstop : stop₁ s₁ ↔ stop₂ s₂)
    (hobs : stepObs p ar s₁ = stepObs p ar s₂)
    (hstep : ∀ s₁', Step p s₁ s₁' → ∃ s₂', Step p s₂ s₂' ∧ ObsIncluded p ar stop₁ stop₂ s₁' s₂') :
    ObsIncluded p ar stop₁ stop₂ s₁ s₂ := by
  intro t f₁ hr
  cases hr with
  | refl => exact ⟨s₂, ObsUntil.refl s₂, hstop⟩
  | @step _ s₁' _ t' hc hs hrest =>
    obtain ⟨s₂', hs₂, hinc⟩ := hstep s₁' hs
    obtain ⟨f₂, hr₂, hiff⟩ := hinc t' f₁ hrest
    refine ⟨f₂, ?_, hiff⟩
    rw [hobs]
    exact ObsUntil.step (fun h => hc (hstop.mpr h)) hs₂ hr₂

/-- Both runs execute instruction `i`, fetched at the same `pc`, revealing the same values. -/
theorem oe_exec (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {i : Instr}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (hf1 : p.fetchMem s₁.mem s₁.pc = some i) (hf2 : p.fetchMem s₂.mem s₂.pc = some i)
    (hl : leakedValues i s₁ = leakedValues i s₂)
    (h : ObsEquiv p ar stop₁ stop₂ (p.evalInst i s₁) (p.evalInst i s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := by
    rw [stepObs_exec hf1, stepObs_exec hf2, hpc, hl]
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_exec_eq hf1 hs]
    exact ⟨_, Step.exec hr2 hf2, h.1⟩
  · intro s₂' hs
    rw [step_exec_eq hf2 hs]
    exact ⟨_, Step.exec hr1 hf1, h.2⟩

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

def stepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

def isMem : Instr → Bool
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .simdLdSt1Multi .. => true
  | _ => false

/-- The successful branch of a memory instruction; any other instruction runs as it is. -/
def eff (i : Instr) (s : State) : State :=
  match i with
  | .ldpSimd sz vt1 vt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeVReg128 vt1
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
      (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + stepBytes sz))).advancePC
  | .stpSimd sz vt1 vt2 addr =>
    (wbk (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized sz
      ((evalAddrMode s addr).1 + stepBytes sz) (s.readVReg128 vt2))) (evalAddrMode s addr).2).advancePC
  | .ldrSimd sz vt addr =>
    ((wbk s (evalAddrMode s addr).2).writeVReg128 vt
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC
  | .strSimd sz vt addr =>
    (wbk (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
      (evalAddrMode s addr).2).advancePC
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    let sz := SimdMemSize.ofQ q
    let ea := s.readReg64 rn
    let total := nregs * sz.bytes
    let finish (s' : State) : State :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
        (s'.writeReg64 rn (ea + inc)).advancePC
      else s'.advancePC
    if isLoad then finish (simdLoadRegs sz s.mem nregs vt ea s)
    else finish (s.setMem (simdStoreRegs sz s.readVReg128 nregs vt ea s.mem))
  | i => execInstWithSvc id i s

/-- The accesses of `i` in `s` are permitted. -/
def Ok (i : Instr) (s : State) : Prop :=
  match i with
  | .ldpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .stpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .ldrSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true
  | .strSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
  | .simdLdSt1Multi isLoad q _ nregs rn _ _ _ =>
    checkRegSPAligned s rn = true ∧
      (if isLoad then s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
       else s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
  | _ => True

/-- What every instruction of a block satisfies. -/
def Good (i : Instr) : Prop :=
  ∀ (svc : State → State) (s : State), Ok i s →
    execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64

/-! ## `Good` per instruction shape -/

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

theorem good_ldr (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.ldrSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_str (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.strSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_ldp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.ldpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_stp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.stpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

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

/-- The instructions of the kernel's blocks. -/
def pubOk : Instr → Bool
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .simdLdSt1Multi .. => true
  | .aes .. | .cryptoSha3FourReg .. | .simdExt .. | .simdImmShift ..
  | .simdPermute .. | .simdPmull .. | .simdThreeSame .. | .simdTwoRegMisc .. => true
  | .simdInsDup _ op _ imm4 _ _ => op || imm4 == 3#4
  | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalShift .. | .logicalImm .. | .bitfield ..
  | .condSelect .. | .dataProc2 _ .LSRV .. | .hint .. => true
  | _ => false

/-- The same registers, stack pointer and flags. -/
def Same (s t : State) : Prop :=
  t.regs = s.regs ∧ t.sp = s.sp ∧ t.pstate = s.pstate ∧ t.mem = s.mem

theorem simdLoadRegs_same (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State), Same s (simdLoadRegs sz m n vt ea s)
  | 0, _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_same sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem same_ite {s a b : State} {c : Prop} [Decidable c] (h1 : Same s a) (h2 : Same s b) :
    Same s (if c then a else b) := by split <;> assumption

/-- Vector instructions other than loads and stores leave registers, `sp` and flags alone. -/
def isVec : Instr → Bool
  | .simdInsDup _ op _ imm4 _ _ => op || imm4 == 3#4
  | .aes .. | .cryptoSha3FourReg .. | .simdExt .. | .simdImmShift ..
  | .simdPermute .. | .simdPmull .. | .simdThreeSame .. | .simdTwoRegMisc .. => true
  | _ => false

set_option maxHeartbeats 4000000 in
theorem same_aes (op a b) (s : State) : Same s (execInstWithSvc id (.aes op a b) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_cryptoSha3FourReg (x a b c d) (s : State) : Same s (execInstWithSvc id (.cryptoSha3FourReg x a b c d) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdExt (q a b c d) (s : State) : Same s (execInstWithSvc id (.simdExt q a b c d) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdImmShift (q a b c d e f) (s : State) : Same s (execInstWithSvc id (.simdImmShift q a b c d e f) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

theorem same_simdInsDup (q op : Bool) (b : BitVec 5) (c : BitVec 4) (d e : BitVec 5)
    (h : (op || c == 3#4) = true) (s : State) :
    Same s (execInstWithSvc id (.simdInsDup q op b c d e) s) := by
  have h1 : (!op && c == 0b0111#4) = false := by
    cases op <;> simp_all
  have h2 : (!op && c == 0b0101#4) = false := by
    cases op <;> simp_all
  simp only [execInstWithSvc, h1, h2, Bool.false_and, Bool.false_eq_true, if_false]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split)

set_option maxHeartbeats 4000000 in
theorem same_simdPermute (q a b c d e) (s : State) : Same s (execInstWithSvc id (.simdPermute q a b c d e) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdPmull (q a b c d) (s : State) : Same s (execInstWithSvc id (.simdPmull q a b c d) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdThreeSame (q a b c d e f) (s : State) : Same s (execInstWithSvc id (.simdThreeSame q a b c d e f) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdTwoRegMisc (q a b c d e) (s : State) : Same s (execInstWithSvc id (.simdTwoRegMisc q a b c d e) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

theorem vec_same (i : Instr) (hi : isVec i = true) (s : State) : Same s (execInstWithSvc id i s) := by
  cases i <;> simp only [isVec, Bool.false_eq_true] at hi
  case aes => exact same_aes ..
  case cryptoSha3FourReg => exact same_cryptoSha3FourReg ..
  case simdExt => exact same_simdExt ..
  case simdImmShift => exact same_simdImmShift ..
  case simdInsDup => exact same_simdInsDup _ _ _ _ _ _ hi _
  case simdPermute => exact same_simdPermute ..
  case simdPmull => exact same_simdPmull ..
  case simdThreeSame => exact same_simdThreeSame ..
  case simdTwoRegMisc => exact same_simdTwoRegMisc ..

/-- Integer instructions. -/
def isInt : Instr → Bool
  | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalShift .. | .logicalImm .. | .bitfield ..
  | .condSelect .. | .dataProc2 _ .LSRV .. | .hint .. => true
  | _ => false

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

def intDest : Instr → Option Reg
  | .addSubImm _ _ rd _ _ _ => some rd
  | .addSubShift _ _ rd _ _ _ _ => some rd
  | .moveWide _ _ rd _ _ => some rd
  | .logicalShift _ _ rd _ _ _ _ => some rd
  | .logicalImm _ _ rd _ _ => some rd
  | .bitfield _ _ rd _ _ _ => some rd
  | .condSelect _ _ rd _ _ _ => some rd
  | .dataProc2 _ _ rd _ _ => some rd
  | _ => none

/-- `t` has the memory of `s`, and its `sp` and register `n` unless `r` names them. -/
def Fr1 (r : Option Reg) (s t : State) : Prop :=
  t.mem = s.mem ∧ (r ≠ some .sp → t.sp = s.sp) ∧
    ∀ n : BitVec 5, r ≠ some (.gpr n) → t.regs.regs n = s.regs.regs n

theorem fr1_refl (r : Option Reg) (s : State) : Fr1 r s s := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem writeReg64_fr (s : State) (r : Reg) (v : BitVec 64) : Fr1 (some r) s (s.writeReg64 r v) := by
  cases r with
  | gpr i =>
    simp only [State.writeReg64]
    split
    · exact fr1_refl _ _
    · refine ⟨rfl, fun _ => rfl, fun n hn => ?_⟩
      have hne : n ≠ i := fun e => hn (by rw [e])
      have := AesGcmCtFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs i v
      rw [AesGcmCtFw.mkS_self, if_neg (by simp_all)] at this
      have e : s.writeReg64 (.gpr i) v = { s with regs := ⟨upd s.regs.regs i v⟩ } := this
      simp only [State.writeReg64] at e
      rw [if_neg (by simp_all)] at e
      rw [e]; exact upd_ne _ _ hne
  | sp => exact ⟨rfl, fun h => absurd rfl h, fun _ _ => rfl⟩
  | xzr => exact fr1_refl _ _

def notSp (d : Option Reg) : Bool := match d with | some .sp => false | _ => true

theorem notSp_ne {d : Option Reg} (h : notSp d = true) : d ≠ some .sp := by
  intro e; rw [e] at h; cases h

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

structure Ag (P : List (BitVec 5)) (fl : Bool) (s t : State) : Prop where
  sp : s.sp = t.sp
  regs : ∀ n ∈ P, s.regs.regs n = t.regs.regs n
  flags : fl = true → s.pstate = t.pstate

def addrRegs : AddrMode → List Reg
  | .Offset b _ => [b]
  | .UnscaledOffset b _ => [b]
  | .PreIndex b _ => [b]
  | .PostIndex b _ => [b]
  | .RegOffset b i _ _ => [b, i]

/-- The general registers whose values an instruction's address or integer result depends on. -/
def srcs : Instr → List Reg
  | .ldrSimd _ _ a | .strSimd _ _ a | .ldpSimd _ _ _ a | .stpSimd _ _ _ a => addrRegs a
  | .simdLdSt1Multi _ _ _ _ rn post rm _ =>
    rn :: (if post && rm != 31#5 then [Reg.fromZRBits rm] else [])
  | .addSubImm _ _ _ rn _ _ => [rn]
  | .addSubShift _ _ _ rn rm _ _ => [rn, rm]
  | .moveWide _ _ rd _ _ => [rd]
  | .logicalShift _ _ _ rn rm _ _ => [rn, rm]
  | .logicalImm _ _ _ rn _ => [rn]
  | .bitfield _ _ rd rn _ _ => [rd, rn]
  | .condSelect _ _ _ rn rm _ => [rn, rm]
  | .dataProc2 _ _ _ rn rm => [rn, rm]
  | _ => []

/-- Sources that need to be public: a move or bit-field that overwrites its destination does not
read it. -/
def reads : Instr → List Reg
  | .moveWide _ .MOVZ _ _ _ => []
  | .bitfield _ .UBFM _ rn _ _ => [rn]
  | i => srcs i

def usesF : Instr → Bool
  | .condSelect .. => true
  | _ => false

def setsF : Instr → Bool
  | .addSubImm _ op _ _ _ _ => op == .SUBS
  | .addSubShift _ op _ _ _ _ _ => op == .SUBS
  | _ => false

def regPub (P : List (BitVec 5)) : Reg → Bool
  | .gpr n => decide (n ∈ P) || n == 31#5
  | _ => true

def newPub : Reg → List (BitVec 5)
  | .gpr n => if n = 31#5 then [] else [n]
  | _ => []

def destP (i : Instr) : List (BitVec 5) :=
  match intDest i with
  | some r => newPub r
  | none => []

/-- No logical instruction that reads the flags back into them. -/
def logicOk : Instr → Bool
  | .logicalShift _ op _ _ _ _ _ => op != .ANDS && op != .BICS
  | .logicalImm _ op _ _ _ => op != .ANDS && op != .BICS
  | _ => true

def checkStep (P : List (BitVec 5)) (fl : Bool) (i : Instr) : Option (List (BitVec 5) × Bool) :=
  if pubOk i && logicOk i && (reads i).all (regPub P) && (!usesF i || fl) then
    some (destP i ++ P, fl || setsF i) else none

theorem read_pub {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (r : Reg)
    (hr : regPub P r = true) : s.readReg64 r = t.readReg64 r := by
  cases r with
  | gpr n =>
    unfold State.readReg64
    simp only
    by_cases e : n = 31#5
    · subst e; rfl
    · unfold regPub at hr
      rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      have := h.regs n (hr.resolve_right e)
      simp only [RegFile.read, this]
  | sp => exact h.sp
  | xzr => rfl

theorem ag_write {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (r : Reg)
    (v : BitVec 64) : Ag (newPub r ++ P) fl (s.writeReg64 r v) (t.writeReg64 r v) := by
  cases r with
  | gpr d =>
    by_cases e31 : d = 31#5
    · have z : ∀ u : State, u.writeReg64 (.gpr d) v = u := fun u => by
        simp [State.writeReg64, e31]
      rw [z, z]
      simpa [newPub, e31] using h
    have F1 := writeReg64_fr s (.gpr d) v
    have F2 := writeReg64_fr t (.gpr d) v
    refine ⟨?_, ?_, ?_⟩
    · rw [F1.2.1 (by simp), F2.2.1 (by simp)]; exact h.sp
    · intro n hn
      by_cases e : d = n
      · subst e
        have w : ∀ u : State, (u.writeReg64 (.gpr d) v).regs.regs d = v := fun u => by
          have := AesGcmCtFw.mkS_writeGpr u u.pc u.regs.regs u.sp u.pstate u.mem u.vregs.regs d v
          rw [AesGcmCtFw.mkS_self, if_neg e31] at this
          rw [this]; exact upd_same _ _ _
        rw [w, w]
      · rw [F1.2.2 n (by simp [e]), F2.2.2 n (by simp [e])]
        simp only [newPub, if_neg e31, List.singleton_append, List.mem_cons] at hn
        exact h.regs n (hn.resolve_left (Ne.symm e))
    · intro hf
      have p : ∀ u : State, (u.writeReg64 (.gpr d) v).pstate = u.pstate := fun u => by
        simp [State.writeReg64, apply_ite State.pstate]
      rw [p, p]; exact h.flags hf
  | sp => exact ⟨rfl, h.regs, h.flags⟩
  | xzr => exact h

theorem ag_writeW {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (w : RegWidth)
    (r : Reg) (v : BitVec 64) : Ag (newPub r ++ P) fl (s.writeReg w r v) (t.writeReg w r v) := by
  unfold State.writeReg; exact ag_write h r _

theorem ag_adv {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) :
    Ag P fl s.advancePC t.advancePC := ⟨h.sp, h.regs, h.flags⟩

theorem ag_setP {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (ps : PState) :
    Ag P true (s.setPState ps) (t.setPState ps) := ⟨h.sp, h.regs, fun _ => rfl⟩

theorem ag_same {P : List (BitVec 5)} {fl : Bool} {s t s' t' : State} (h : Ag P fl s t)
    (h1 : Same s s') (h2 : Same t t') : Ag P fl s' t' :=
  ⟨by rw [h1.2.1, h2.2.1]; exact h.sp, fun n hn => by rw [h1.1, h2.1]; exact h.regs n hn,
    fun hf => by rw [h1.2.2.1, h2.2.2.1]; exact h.flags hf⟩

theorem ag_wbk {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t)
    (wb : Option (Reg × BitVec 64)) : Ag P fl (wbk s wb) (wbk t wb) := by
  rcases wb with _ | ⟨r, v⟩
  · exact h
  · have k := ag_write h r v
    exact ⟨k.sp, fun n hn => k.regs n (List.mem_append_right _ hn), k.flags⟩

theorem ag_weaken {P Q : List (BitVec 5)} {fl fl' : Bool} {s t : State} (h : Ag P fl s t)
    (hs : ∀ n ∈ Q, n ∈ P) (hf : fl' = true → fl = true) : Ag Q fl' s t :=
  ⟨h.sp, fun n hn => h.regs n (hs n hn), fun x => h.flags (hf x)⟩

theorem addr_ag {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (a : AddrMode)
    (hr : (addrRegs a).all (regPub P) = true) : evalAddrMode s a = evalAddrMode t a := by
  have k := List.all_eq_true.mp hr
  cases a <;> simp only [addrRegs, List.mem_cons, List.not_mem_nil, or_false] at k
  all_goals
    first
    | (have e := read_pub h _ (k _ rfl); simp only [evalAddrMode, e])
    | (have e1 := read_pub h _ (k _ (Or.inl rfl)); have e2 := read_pub h _ (k _ (Or.inr rfl))
       simp only [evalAddrMode, e1, e2])

set_option maxHeartbeats 4000000 in
theorem ag_int {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (i : Instr)
    (hi : isInt i = true) (ho : logicOk i = true) (hr : (reads i).all (regPub P) = true) (hf : usesF i = true → fl = true) :
    Ag (destP i ++ P) (fl || setsF i) (execInstWithSvc id i s) (execInstWithSvc id i t) := by
  have k := List.all_eq_true.mp hr
  have r64 : ∀ r ∈ reads i, t.readReg64 r = s.readReg64 r := fun r hm =>
    (read_pub h r (k r hm)).symm
  have rw_ : ∀ r ∈ reads i, ∀ w, t.readReg w r = s.readReg w r := fun r hm w => by
    unfold State.readReg State.readReg32; cases w <;> simp only [r64 r hm]
  have keep : ∀ b : Bool, b = false → (fl || b) = true → fl = true := fun b hb x => by
    rw [hb, Bool.or_false] at x; exact x
  cases i with
  | addSubImm w op rd rn imm12 sh =>
    have e := rw_ rn (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execAddSubImm, e, destP, intDest]
    cases op <;> simp only [evalAddSub] <;> cases w <;>
      first
      | exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
      | exact ag_weaken (ag_adv (ag_setP (ag_writeW h _ _ _) _)) (fun _ x => x) (fun _ => rfl)
      | exact ag_weaken (ag_setP (ag_adv (ag_writeW h _ _ _)) _) (fun _ x => x) (fun _ => rfl)
  | addSubShift w op rd rn rm sh am =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execAddSubShift, e1, e2, destP, intDest]
    cases op <;> simp only [evalAddSub] <;> cases w <;>
      first
      | exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
      | exact ag_weaken (ag_adv (ag_setP (ag_writeW h _ _ _) _)) (fun _ x => x) (fun _ => rfl)
      | exact ag_weaken (ag_setP (ag_adv (ag_writeW h _ _ _)) _) (fun _ x => x) (fun _ => rfl)
  | moveWide w op rd imm hw =>
    cases op with
    | MOVZ =>
      simp only [execInstWithSvc, execMoveWide, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | MOVN =>
      simp only [execInstWithSvc, execMoveWide, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | MOVK =>
      have e := rw_ rd (by simp [reads, srcs]) w
      simp only [execInstWithSvc, execMoveWide, e, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | logicalShift w op rd rn rm sh am =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execLogicalShift, e1, e2, destP, intDest]
    cases op <;> first | exact absurd ho Bool.false_ne_true | skip
    all_goals cases w <;>
      simp only [evalLogical, Bool.false_eq_true, if_false] <;>
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | logicalImm w op rd rn mask =>
    have e := rw_ rn (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execLogicalImm, e, destP, intDest]
    cases op <;> first | exact absurd ho Bool.false_ne_true | skip
    all_goals cases w <;>
      simp only [evalLogical, Bool.false_eq_true, if_false] <;>
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | bitfield w op rd rn immr imms =>
    cases op with
    | UBFM =>
      have e := rw_ rn (by simp [reads]) w
      have ig : ∀ x y z : BitVec 64, evalBitfield w .UBFM x z immr imms =
          evalBitfield w .UBFM y z immr imms := fun x y z => by cases w <;> rfl
      simp only [execInstWithSvc, execBitfield, e, destP, intDest]
      rw [ig (t.readReg w rd) (s.readReg w rd)]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | SBFM =>
      have e1 := rw_ rd (by simp [reads, srcs]) w
      have e2 := rw_ rn (by simp [reads, srcs]) w
      simp only [execInstWithSvc, execBitfield, e1, e2, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | BFM =>
      have e1 := rw_ rd (by simp [reads, srcs]) w
      have e2 := rw_ rn (by simp [reads, srcs]) w
      simp only [execInstWithSvc, execBitfield, e1, e2, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | condSelect w op rd rn rm c =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    have ps : t.pstate = s.pstate := (h.flags (hf rfl)).symm
    simp only [execInstWithSvc, execCondSelect, e1, e2, ps, destP, intDest]
    exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | dataProc2 w op rd rn rm =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execDataProc2, e1, e2, destP, intDest]
    exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | hint imm =>
    simp only [execInstWithSvc, destP, intDest, List.nil_append]
    exact ag_weaken (ag_adv h) (fun _ x => x) (keep _ rfl)
  | _ => simp [isInt] at hi

theorem leak_ag {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (i : Instr)
    (hp : pubOk i = true) (hr : (reads i).all (regPub P) = true) :
    leakedValues i s = leakedValues i t := by
  cases i <;> simp only [pubOk, Bool.false_eq_true] at hp
  case ldpSimd sz a b ad => simp only [leakedValues, addr_ag h ad hr]
  case stpSimd sz a b ad => simp only [leakedValues, addr_ag h ad hr]
  case ldrSimd sz a ad => simp only [leakedValues, addr_ag h ad hr]
  case strSimd sz a ad => simp only [leakedValues, addr_ag h ad hr]
  case simdLdSt1Multi l q sz n rn post rm vt =>
    have e := read_pub h rn (List.all_eq_true.mp hr rn (by simp [reads, srcs]))
    simp only [leakedValues, e]
  case dataProc2 w op rd rn rm => cases op <;> first | rfl | (simp [pubOk] at hp)
  all_goals rfl

/-- The results of a checked instruction are public again. -/
theorem ag_step {P Q : List (BitVec 5)} {fl fl' : Bool} {s t : State} (i : Instr)
    (hc : checkStep P fl i = some (Q, fl')) (h : Ag P fl s t) :
    leakedValues i s = leakedValues i t ∧ Ag Q fl' (eff i s) (eff i t) := by
  unfold checkStep at hc
  split at hc
  case isFalse => cases hc
  case isTrue g =>
    cases hc
    simp only [Bool.and_eq_true] at g
    obtain ⟨⟨⟨hp, ho⟩, hr⟩, hf⟩ := g
    refine ⟨leak_ag h i hp hr, ?_⟩
    by_cases hn : isInt i = true
    · have e : ∀ u : State, eff i u = execInstWithSvc id i u := fun u => by
        cases i <;> first | rfl | (simp only [isInt, Bool.false_eq_true] at hn)
      rw [e, e]
      refine ag_int h i hn ho hr (fun x => ?_)
      rw [x] at hf; simpa using hf
    have nd : destP i = [] ∧ setsF i = false := by
      cases i with
      | dataProc2 w op rd rn rm =>
        cases op <;> first | exact absurd rfl hn | exact absurd hp Bool.false_ne_true
      | _ => first | exact ⟨rfl, rfl⟩ | exact absurd rfl hn
    rw [nd.1, nd.2, Bool.or_false, List.nil_append]
    by_cases hv : isVec i = true
    · have e : ∀ u : State, eff i u = execInstWithSvc id i u := fun u => by
        cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
      rw [e, e]; exact ag_same h (vec_same i hv _) (vec_same i hv _)
    have vreg : ∀ (a b : State) (n : BitVec 5) (x y : BitVec 128), Ag P fl a b →
        Ag P fl (a.writeVReg128 n x) (b.writeVReg128 n y) := fun a b n x y k =>
      ⟨k.sp, k.regs, k.flags⟩
    have mem : ∀ (a b : State) (x y : Memory), Ag P fl a b → Ag P fl (a.setMem x) (b.setMem y) :=
      fun a b x y k => ⟨k.sp, k.regs, k.flags⟩
    cases i with
    | ldpSimd sz a b ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (vreg _ _ _ _ _ (vreg _ _ _ _ _ (ag_wbk h _)))
    | ldrSimd sz a ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (vreg _ _ _ _ _ (ag_wbk h _))
    | stpSimd sz a b ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (ag_wbk (mem _ _ _ _ h) _)
    | strSimd sz a ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (ag_wbk (mem _ _ _ _ h) _)
    | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
      have k := List.all_eq_true.mp hr
      have e : t.readReg64 rn = s.readReg64 rn :=
        (read_pub h rn (k rn (by simp [reads, srcs]))).symm
      have inc : ∀ tot : BitVec 64, postIdx = true →
          (if rm == 31#5 then tot else t.readReg64 (Reg.fromZRBits rm)) =
            (if rm == 31#5 then tot else s.readReg64 (Reg.fromZRBits rm)) := fun tot hpost => by
        by_cases x : rm = 31#5
        · simp [x]
        · have := read_pub h (Reg.fromZRBits rm) (k _ (by simp [reads, srcs, hpost, x]))
          simp [x, this]
      have wr : ∀ (a b : State) (v : BitVec 64), Ag P fl a b →
          Ag P fl (a.writeReg64 rn v) (b.writeReg64 rn v) := fun a b v k => by
        have w := ag_write k rn v
        exact ⟨w.sp, fun n hn => w.regs n (List.mem_append_right _ hn), w.flags⟩
      cases isLoad <;> cases postIdx <;>
        simp only [eff, e, Bool.false_eq_true, if_false, if_true]
      · exact ag_adv (mem _ _ _ _ h)
      · rw [inc _ rfl]; exact ag_adv (wr _ _ _ (mem _ _ _ _ h))
      · exact ag_adv (ag_same h (simdLoadRegs_same _ _ _ _ _ _) (simdLoadRegs_same _ _ _ _ _ _))
      · rw [inc _ rfl]
        exact ag_adv (wr _ _ _ (ag_same h (simdLoadRegs_same _ _ _ _ _ _)
          (simdLoadRegs_same _ _ _ _ _ _)))
    | dataProc2 w op rd rn rm =>
      cases op <;> first | exact absurd rfl hn | exact absurd hp Bool.false_ne_true
    | _ => simp_all [pubOk, isVec, isInt]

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

theorem symbol_mem {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    name ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst := by
  unfold lookup at h
  cases e : opensslDebianAesGcmCtText.symbols.find? (fun p => p.1 == name) with
  | none =>
    first
    | (simp [e] at h; done)
    | exact absurd h (by simp_all)
  | some p =>
    have h1 := List.mem_of_find?_eq_some e
    have h2 := List.find?_some e
    exact List.mem_map.mpr ⟨p, h1, by simpa using h2⟩

/-- To prove an internal contract: prove `CallCT` at the function's offset. -/
theorem callOk_intro {α : Type} {name : String} {n : Nat} {pre : Placement → α → State → SepProp}
    {Pub : α → α → Prop} {Post : Placement → CallPost α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctCallOk name n pre Pub Post := by
  refine ⟨symbol_mem hsym, fun pl ex hE => ?_⟩
  rw [show lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off from fnAddr_of hsym]
  exact h pl ex hE

/-- To prove an exported function's contract. -/
theorem publicCallOk_intro {α : Type} {name : String} {n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : Placement → CallPost α}
    (off : Nat) (hx : name ∈ lib.exports)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctPublicCallOk name n pre Pub Post :=
  ⟨hx, callOk_intro off hsym h⟩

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

theorem Run.running {p : Program} {Q : State → Prop} {s : State} (h : Run p Q s) :
    s.status = .Running := by cases h <;> assumption

/-! ## Public registers as a bit mask -/

structure Pt where
  m : Nat
  fl : Bool
  deriving DecidableEq

def regsOf (m : Nat) : List (BitVec 5) :=
  ((List.range 32).filter fun k => m.testBit k).map (BitVec.ofNat 5)

def bit (n : BitVec 5) : Nat := 2 ^ n.toNat

theorem mem_regsOf {m : Nat} {n : BitVec 5} : n ∈ regsOf m ↔ m.testBit n.toNat = true := by
  unfold regsOf
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, e⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hk
    have : k < 32 := List.mem_range.mp h1
    rw [← e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; exact h2
  · intro h
    refine ⟨n.toNat, List.mem_filter.mpr ⟨List.mem_range.mpr n.isLt, h⟩, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

def maskOf (l : List (BitVec 5)) : Nat := l.foldl (fun m n => m ||| bit n) 0

def dropBit (m : Nat) : Option Reg → Nat
  | some (.gpr n) => if m.testBit n.toNat then m ^^^ bit n else m
  | _ => m

theorem testBit_dropBit {m : Nat} {r : Option Reg} {n : BitVec 5}
    (h : (dropBit m r).testBit n.toNat = true) :
    m.testBit n.toNat = true ∧ r ≠ some (.gpr n) := by
  unfold dropBit at h
  split at h
  case h_2 x => exact ⟨h, fun e => x _ e⟩
  case h_1 d =>
    split at h
    case isFalse c =>
      refine ⟨h, fun e => ?_⟩
      cases e; exact c h
    case isTrue c =>
      have key : ∀ j, (m ^^^ bit d).testBit j = (m.testBit j && !decide (d.toNat = j)) := by
        intro j
        unfold bit
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases x : d.toNat = j
        · subst x; simp [c]
        · simp [x]
      rw [key, Bool.and_eq_true] at h
      refine ⟨h.1, fun e => ?_⟩
      cases e
      simp at h

/-! ## The transfer of one non-branch instruction -/

/-- Integer instructions whose results may be secret: they reveal nothing. -/
def secretOk (i : Instr) : Bool :=
  isInt i || (match i with | .dataProc1 .. => true | _ => false)

def dst : Instr → Option Reg
  | .dataProc1 _ _ rd _ => some rd
  | i => intDest i

def setsF2 : Instr → Bool
  | .logicalShift _ op _ _ _ _ _ => op == .ANDS || op == .BICS
  | .logicalImm _ op _ _ _ => op == .ANDS || op == .BICS
  | .addSubImm _ op _ _ _ _ => op == .SUBS || op == .ADDS
  | .addSubShift _ op _ _ _ _ _ => op == .SUBS || op == .ADDS
  | _ => false

def addrPub (P : List (BitVec 5)) (a : AddrMode) : Bool := (addrRegs a).all (regPub P)

def transfer (i : Instr) (q : Pt) : Option Pt :=
  match checkStep (regsOf q.m) q.fl i with
  | some (Q, fl') => some ⟨maskOf Q, fl'⟩
  | none =>
    match i with
    | .logicalImm _ .ANDS _ rn _ =>
      if regPub (regsOf q.m) rn then some ⟨dropBit q.m (intDest i), true⟩
      else some ⟨dropBit q.m (intDest i), false⟩
    | .str _ _ a => if addrPub (regsOf q.m) a then some q else none
    | .stp _ _ _ a => if addrPub (regsOf q.m) a then some q else none
    | .ldr _ _ _ rt a =>
      if addrPub (regsOf q.m) a then some ⟨dropBit q.m (some rt), q.fl⟩ else none
    | .ldp _ _ r1 r2 a =>
      if addrPub (regsOf q.m) a then some ⟨dropBit (dropBit q.m (some r1)) (some r2), q.fl⟩
      else none
    | i => if secretOk i then some ⟨dropBit q.m (dst i), q.fl && !setsF2 i⟩ else none

abbrev AgP (q : Pt) (s t : State) : Prop := Ag (regsOf q.m) q.fl s t

/-- What one instruction does to two agreeing runs that both stay running. -/
def StepOk (i : Instr) (q q' : Pt) : Prop :=
  ∀ (svc : State → State) (s t : State), s.pc = t.pc → AgP q s t → s.status = .Running →
    t.status = .Running →
    (execInstWithSvc svc i s).status = .Running → (execInstWithSvc svc i t).status = .Running →
    leakedValues i s = leakedValues i t ∧
      AgP q' (execInstWithSvc svc i s) (execInstWithSvc svc i t) ∧
      (execInstWithSvc svc i s).pc = s.pc + 4#64 ∧ (execInstWithSvc svc i t).pc = t.pc + 4#64

theorem maskOf_mem {l : List (BitVec 5)} {n : BitVec 5} (h : (maskOf l).testBit n.toNat = true) :
    n ∈ l := by
  have key : ∀ (l : List (BitVec 5)) (m : Nat),
      (l.foldl (fun m n => m ||| bit n) m).testBit n.toNat = true →
        m.testBit n.toNat = true ∨ n ∈ l := by
    intro l
    induction l with
    | nil => exact fun m h => Or.inl h
    | cons a l ih =>
      intro m h
      rcases ih _ h with h | h
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · exact Or.inl h
        · unfold bit at h
          rw [Nat.testBit_two_pow, decide_eq_true_iff] at h
          exact Or.inr (List.mem_cons.mpr (Or.inl (BitVec.eq_of_toNat_eq h.symm)))
      · exact Or.inr (List.mem_cons_of_mem _ h)
  rcases key l 0 h with h | h
  · simp at h
  · exact h

/-- Memory instructions that stay running did their access. -/
theorem good_of_running {i : Instr} (hm : isMem i = true) (svc : State → State) (s : State)
    (r0 : s.status = .Running) (h : (execInstWithSvc svc i s).status = .Running) : Ok i s := by
  have no : ∀ (m : String), (s.setStatus (.Exception m)).status ≠ .Running := fun m e => by
    cases e
  cases i <;> simp only [isMem, Bool.false_eq_true] at hm
  case ldpSimd sz a b ad =>
    simp only [execInstWithSvc] at h
    unfold Ok
    by_cases c1 : checkAddrSPAligned s ad = true
    · by_cases c2 : s.mem.canRead (evalAddrMode s ad).1 sz.bytes = true
      · by_cases c3 : s.mem.canRead ((evalAddrMode s ad).1 + stepBytes sz) sz.bytes = true
        · exact ⟨c1, c2, c3⟩
        · exfalso; revert h
          cases sz <;> simp_all [stepBytes, State.setStatus]
      · exfalso; revert h
        cases sz <;> simp_all [State.setStatus]
    · exfalso; revert h; simp_all [State.setStatus]
  case stpSimd sz a b ad =>
    simp only [execInstWithSvc] at h
    unfold Ok
    by_cases c1 : checkAddrSPAligned s ad = true
    · by_cases c2 : s.mem.canWrite (evalAddrMode s ad).1 sz.bytes = true
      · by_cases c3 : s.mem.canWrite ((evalAddrMode s ad).1 + stepBytes sz) sz.bytes = true
        · exact ⟨c1, c2, c3⟩
        · exfalso; revert h
          cases sz <;> simp_all [stepBytes, State.setStatus]
      · exfalso; revert h
        cases sz <;> simp_all [State.setStatus]
    · exfalso; revert h; simp_all [State.setStatus]
  case ldrSimd sz a ad =>
    simp only [execInstWithSvc] at h
    unfold Ok
    by_cases c1 : checkAddrSPAligned s ad = true
    · by_cases c2 : s.mem.canRead (evalAddrMode s ad).1 sz.bytes = true
      · exact ⟨c1, c2⟩
      · exfalso; revert h; simp_all [State.setStatus]
    · exfalso; revert h; simp_all [State.setStatus]
  case strSimd sz a ad =>
    simp only [execInstWithSvc] at h
    unfold Ok
    by_cases c1 : checkAddrSPAligned s ad = true
    · by_cases c2 : s.mem.canWrite (evalAddrMode s ad).1 sz.bytes = true
      · exact ⟨c1, c2⟩
      · exfalso; revert h; simp_all [State.setStatus]
    · exfalso; revert h; simp_all [State.setStatus]
  case simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    simp only [execInstWithSvc] at h
    unfold Ok
    by_cases c1 : checkRegSPAligned s rn = true
    · refine ⟨c1, ?_⟩
      by_contra c2
      revert h
      cases isLoad <;> simp_all [State.setStatus]
    · exfalso; revert h; simp_all [State.setStatus]

theorem ite_pc {a b : State} {c : Prop} [Decidable c] {x : BitVec 64}
    (h1 : a.status = .Running → a.pc = x) (h2 : b.status = .Running → b.pc = x) :
    (if c then a else b).status = .Running → (if c then a else b).pc = x := by split <;> assumption

theorem stat_pc {s : State} {m : String} {x : BitVec 64} :
    (s.setStatus (.Exception m)).status = .Running → (s.setStatus (.Exception m)).pc = x :=
  fun h => by cases h

theorem apply_pc (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).status = .Running → (applySimdResult s rd r).pc = s.pc + 4#64 := by
  unfold applySimdResult; split
  · exact fun _ => rfl
  · exact stat_pc

set_option maxHeartbeats 8000000 in
theorem vec_pc (i : Instr) (hi : isVec i = true) (s : State) :
    (execInstWithSvc id i s).status = .Running → (execInstWithSvc id i s).pc = s.pc + 4#64 := by
  cases i <;> simp only [isVec, Bool.false_eq_true] at hi
  case simdInsDup q op b c d e =>
    have h1 : (!op && c == 0b0111#4) = false := by cases op <;> simp_all
    have h2 : (!op && c == 0b0101#4) = false := by cases op <;> simp_all
    simp only [execInstWithSvc, h1, h2, Bool.false_and, Bool.false_eq_true, if_false]
    repeat' (first | exact fun _ => rfl | exact stat_pc | apply ite_pc | split)
  all_goals
    simp only [execInstWithSvc]
    repeat' (first | exact fun _ => rfl | exact stat_pc | exact apply_pc _ _ _ | apply ite_pc | split | dsimp only [applySimdSatResult] | unfold applySimdSatResult)

/-- `t` is `s` up to the register `r`, memory and vector registers; the flags too unless `f`. -/
def Frm (r : Option Reg) (f : Bool) (s t : State) : Prop :=
  (r ≠ some .sp → t.sp = s.sp) ∧ (∀ n : BitVec 5, r ≠ some (.gpr n) → t.regs.regs n = s.regs.regs n)
    ∧ (f = false → t.pstate = s.pstate) ∧ t.pc = s.pc + 4#64

theorem ag_frm {q : Pt} {s t s' t' : State} {r : Option Reg} {f : Bool} (h : AgP q s t)
    (hr : r ≠ some .sp) (a : Frm r f s s') (b : Frm r f t t') :
    AgP ⟨dropBit q.m r, q.fl && !f⟩ s' t' := by
  refine ⟨by rw [a.1 hr, b.1 hr]; exact h.sp, fun n hn => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := testBit_dropBit (mem_regsOf.mp hn)
    rw [a.2.1 n h2, b.2.1 n h2]; exact h.regs n (mem_regsOf.mpr h1)
  · change (q.fl && !f) = true at x
    rw [Bool.and_eq_true, Bool.not_eq_true'] at x
    rw [a.2.2.1 x.2, b.2.2.1 x.2]; exact h.flags x.1

theorem writeReg_frm (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (r ≠ .sp → (s.writeReg w r v).sp = s.sp) ∧
      (∀ n : BitVec 5, r ≠ .gpr n → (s.writeReg w r v).regs.regs n = s.regs.regs n) ∧
      (s.writeReg w r v).pstate = s.pstate ∧ (s.writeReg w r v).pc = s.pc := by
  unfold State.writeReg
  have k := writeReg64_fr s r (match w with | .W32 => (v.truncate 32).zeroExtend 64 | .W64 => v)
  refine ⟨fun h => k.2.1 (by simpa using h), fun n h => k.2.2 n (by simpa using h), ?_, ?_⟩
  · cases r <;> simp only [State.writeReg64]
  · cases r <;> simp only [State.writeReg64]

theorem secret_frm (i : Instr) (hi : secretOk i = true) (svc : State → State) (s : State) :
    Frm (dst i) (setsF2 i) s (execInstWithSvc svc i s) ∧ leakedValues i s = [] := by
  have w : ∀ (x : State) (wd : RegWidth) (r : Reg) (v : BitVec 64),
      Frm (some r) false x (x.writeReg wd r v).advancePC := by
    intro x wd r v
    have k := writeReg_frm x wd r v
    refine ⟨fun h => k.1 (fun e => h (e ▸ rfl)), fun n h => k.2.1 n (fun e => h (e ▸ rfl)),
      fun _ => k.2.2.1, ?_⟩
    show (x.writeReg wd r v).pc + 4#64 = _
    rw [k.2.2.2]
  have wp : ∀ (x : State) (wd : RegWidth) (r : Reg) (v : BitVec 64) (ps : PState),
      Frm (some r) true x ((x.writeReg wd r v).setPState ps).advancePC := by
    intro x wd r v ps
    have k := w x wd r v
    exact ⟨k.1, k.2.1, fun c => absurd c (by decide), k.2.2.2⟩
  have wp' : ∀ (x : State) (wd : RegWidth) (r : Reg) (v : BitVec 64) (ps : PState),
      Frm (some r) true x ((x.writeReg wd r v).advancePC.setPState ps) := by
    intro x wd r v ps
    have k := w x wd r v
    exact ⟨k.1, k.2.1, fun c => absurd c (by decide), k.2.2.2⟩
  cases i with
  | addSubImm wd op rd rn imm sh =>
    refine ⟨?_, rfl⟩
    cases op <;> simp only [execInstWithSvc, execAddSubImm, evalAddSub, dst, intDest, setsF2, setsF] <;>
      cases wd <;> first | exact w _ _ _ _ | exact wp _ _ _ _ _ | exact wp' _ _ _ _ _
  | addSubShift wd op rd rn rm sh am =>
    refine ⟨?_, rfl⟩
    cases op <;> simp only [execInstWithSvc, execAddSubShift, evalAddSub, dst, intDest, setsF2, setsF] <;>
      cases wd <;> first | exact w _ _ _ _ | exact wp _ _ _ _ _ | exact wp' _ _ _ _ _
  | moveWide wd op rd imm hw =>
    refine ⟨?_, rfl⟩
    simp only [execInstWithSvc, execMoveWide, dst, intDest, setsF2, setsF]
    exact w _ _ _ _
  | logicalShift wd op rd rn rm sh am =>
    refine ⟨?_, rfl⟩
    cases op <;> simp only [execInstWithSvc, execLogicalShift, dst, intDest, setsF2] <;>
      cases wd <;> simp only [evalLogical, Bool.false_eq_true, if_false, if_true] <;>
      first | exact w _ _ _ _ | exact wp _ _ _ _ _
  | logicalImm wd op rd rn mask =>
    refine ⟨?_, rfl⟩
    cases op <;> simp only [execInstWithSvc, execLogicalImm, dst, intDest, setsF2] <;>
      cases wd <;> simp only [evalLogical, Bool.false_eq_true, if_false, if_true] <;>
      first | exact w _ _ _ _ | exact wp _ _ _ _ _
  | bitfield wd op rd rn immr imms =>
    refine ⟨?_, rfl⟩
    simp only [execInstWithSvc, execBitfield, dst, intDest, setsF2, setsF]
    exact w _ _ _ _
  | condSelect wd op rd rn rm c =>
    refine ⟨?_, rfl⟩
    simp only [execInstWithSvc, execCondSelect, dst, intDest, setsF2, setsF]
    exact w _ _ _ _
  | dataProc1 wd op rd rn =>
    refine ⟨?_, rfl⟩
    simp only [execInstWithSvc, execDataProc1, dst, setsF2, setsF]
    exact w _ _ _ _
  | dataProc2 wd op rd rn rm =>
    cases op <;> first | (simp [secretOk, isInt] at hi; done) | skip
    refine ⟨?_, rfl⟩
    simp only [execInstWithSvc, execDataProc2, dst, intDest, setsF2, setsF]
    exact w _ _ _ _
  | hint imm =>
    refine ⟨?_, rfl⟩
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl⟩
  | _ => simp [secretOk, isInt] at hi

/-- The flag-setting `AND` on a public source: the flags become public. -/
theorem ands_ok {q : Pt} (wd : RegWidth) (rd rn : Reg) (mask : BitVec 64)
    (hr : regPub (regsOf q.m) rn = true) (hd : rd ≠ .sp) :
    StepOk (.logicalImm wd .ANDS rd rn mask) q
      ⟨dropBit q.m (intDest (.logicalImm wd .ANDS rd rn mask)), true⟩ := by
  intro svc s t _ h _ _ _ _
  have e : t.readReg wd rn = s.readReg wd rn := by
    have := read_pub h rn hr
    unfold State.readReg State.readReg32; cases wd <;> simp only [this]
  have a := (secret_frm (.logicalImm wd .ANDS rd rn mask) rfl svc s).1
  have b := (secret_frm (.logicalImm wd .ANDS rd rn mask) rfl svc t).1
  refine ⟨rfl, ?_, a.2.2.2, b.2.2.2⟩
  have k := ag_frm (f := setsF2 (.logicalImm wd .ANDS rd rn mask)) h
    (by simpa [dst, intDest] using hd) a b
  refine ⟨k.sp, k.regs, fun _ => ?_⟩
  simp only [execInstWithSvc, execLogicalImm, e]
  cases wd <;> rfl

/-- GPR loads and stores. -/
def isGMem : Instr → Bool
  | .ldr .. | .str .. | .ldp .. | .stp .. => true
  | _ => false

/-- Apply an address write-back. -/
theorem ag_wb {q : Pt} {s t : State} (h : AgP q s t) (a : AddrMode)
    (hr : addrPub (regsOf q.m) a = true) :
    evalAddrMode s a = evalAddrMode t a ∧
      AgP q (wbk s (evalAddrMode s a).2) (wbk t (evalAddrMode t a).2) := by
  have e := addr_ag h a hr
  exact ⟨e, e ▸ ag_wbk h _⟩

theorem ag_drop {q : Pt} {s t : State} (h : AgP q s t) (w : RegWidth) (r : Reg) (hr : r ≠ .sp)
    (x y : BitVec 64) : AgP ⟨dropBit q.m (some r), q.fl⟩ (s.writeReg w r x) (t.writeReg w r y) := by
  have a := writeReg_frm s w r x
  have b := writeReg_frm t w r y
  refine ⟨by rw [a.1 hr, b.1 hr]; exact h.sp, fun n hn => ?_, fun f => ?_⟩
  · obtain ⟨h1, h2⟩ := testBit_dropBit (mem_regsOf.mp hn)
    have h2' : r ≠ .gpr n := fun e => h2 (e ▸ rfl)
    rw [a.2.1 n h2', b.2.1 n h2']; exact h.regs n (mem_regsOf.mpr h1)
  · rw [a.2.2.1, b.2.2.1]; exact h.flags f

/-- A GPR load or store that stays running did its access: the successful branch. -/
def gEff (i : Instr) (s : State) : State :=
  match i with
  | .str sz rt a =>
    (wbk (s.setMem (s.mem.writeSized sz (evalAddrMode s a).1 (s.readReg64 rt)))
      (evalAddrMode s a).2).advancePC
  | .stp w rt1 rt2 a =>
    let sb : BitVec 64 := match w with | .W32 => 4#64 | .W64 => 8#64
    let sz : MemWidth := match w with | .W32 => .W32 | .W64 => .X64
    (wbk (s.setMem ((s.mem.writeSized sz (evalAddrMode s a).1 (s.readReg64 rt1)).writeSized sz
      ((evalAddrMode s a).1 + sb) (s.readReg64 rt2))) (evalAddrMode s a).2).advancePC
  | .ldr w sz sg rt a =>
    ((wbk s (evalAddrMode s a).2).writeReg w rt
      (s.mem.readSized sz sg (evalAddrMode s a).1)).advancePC
  | .ldp w sg rt1 rt2 a =>
    let sb : BitVec 64 := if sg then 4#64 else match w with | .W32 => 4#64 | .W64 => 8#64
    let sz : MemWidth := if sg then .W32 else match w with | .W32 => .W32 | .W64 => .X64
    let ow : RegWidth := if sg then .W64 else w
    (((wbk s (evalAddrMode s a).2).writeReg ow rt1
      (s.mem.readSized sz sg (evalAddrMode s a).1)).writeReg ow rt2
      (s.mem.readSized sz sg ((evalAddrMode s a).1 + sb))).advancePC
  | _ => s

theorem guardRun {s x : State} {c : Prop} [Decidable c] {m : String}
    (h : (if c then s.setStatus (.Exception m) else x).status = .Running) :
    (if c then s.setStatus (.Exception m) else x) = x ∧ x.status = .Running := by
  by_cases k : c
  · rw [if_pos k] at h; cases h
  · rw [if_neg k] at h ⊢; exact ⟨rfl, h⟩

theorem gEff_of {i : Instr} (hm : isGMem i = true) (svc : State → State) (s : State)
    (h : (execInstWithSvc svc i s).status = .Running) :
    execInstWithSvc svc i s = gEff i s := by
  cases i <;> simp only [isGMem, Bool.false_eq_true] at hm
  case str sz rt a =>
    simp only [execInstWithSvc, execStr] at h ⊢
    obtain ⟨e1, h1⟩ := guardRun h
    rw [e1]
    obtain ⟨e2, -⟩ := guardRun h1
    rw [e2]; rfl
  case stp w rt1 rt2 a =>
    simp only [execInstWithSvc, execStp] at h ⊢
    obtain ⟨e1, h1⟩ := guardRun h
    rw [e1]
    obtain ⟨e2, -⟩ := guardRun h1
    rw [e2]; cases w <;> rfl
  case ldr w sz sg rt a =>
    simp only [execInstWithSvc, execLdr] at h ⊢
    obtain ⟨e1, h1⟩ := guardRun h
    rw [e1]
    obtain ⟨e2, -⟩ := guardRun h1
    rw [e2]; rfl
  case ldp w sg rt1 rt2 a =>
    simp only [execInstWithSvc, execLdp] at h ⊢
    obtain ⟨e1, h1⟩ := guardRun h
    rw [e1]
    obtain ⟨e2, -⟩ := guardRun h1
    rw [e2]; cases w <;> cases sg <;> rfl

theorem wbk_pc' (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64]

/-- Destinations of loads are general registers. -/
def dstOk : Instr → Bool
  | .ldr _ _ _ rt _ => notSp (some rt)
  | .ldp _ _ r1 r2 _ => notSp (some r1) && notSp (some r2)
  | .logicalImm _ _ rd _ _ => notSp (some rd)
  | i => notSp (dst i)

/-- `ADR`, `ADRP`: the result depends on the program counter only. -/
theorem adr_ok {q : Pt} (pg : Bool) (rd : Reg) (off : BitVec 64) :
    StepOk (.adr pg rd off) q ⟨maskOf (newPub rd ++ regsOf q.m), q.fl⟩ := by
  intro svc s t hpc ag _ _ _ _
  have e : ∀ x : State, execInstWithSvc svc (.adr pg rd off) x =
      (x.writeReg64 rd ((if pg then x.pc &&& 0xfffffffffffff000#64 else x.pc) + off)).advancePC :=
    fun _ => rfl
  have pc : ∀ (x : State) (v : BitVec 64), (x.writeReg64 rd v).advancePC.pc = x.pc + 4#64 := by
    intro x v
    show (x.writeReg64 rd v).pc + 4#64 = _
    cases rd <;> simp only [State.writeReg64]
  refine ⟨rfl, ?_, by rw [e, pc], by rw [e, pc]⟩
  rw [e, e, ← hpc]
  have a := ag_adv (ag_write ag rd ((if pg then s.pc &&& 0xfffffffffffff000#64 else s.pc) + off))
  exact ⟨a.sp, fun n hn => a.regs n (maskOf_mem (mem_regsOf.mp hn)), a.flags⟩

/-- `NOP` and `TBL` touch neither registers nor flags. -/
def quiet : Instr → Bool
  | .nop => true
  | .simdTbl .. => true
  | .simdInsDup _ op _ imm4 _ _ => !op && imm4 == 0#4
  | _ => false

theorem ite_run {a b : State} {c : Prop} [Decidable c] {F : State → Prop}
    (h1 : a.status = .Running → F a) (h2 : b.status = .Running → F b) :
    (if c then a else b).status = .Running → F (if c then a else b) := by split <;> assumption

theorem dup_same (q op : Bool) (b : BitVec 5) (c : BitVec 4) (d e : BitVec 5)
    (h : (!op && c == 0#4) = true) (s : State) :
    (execInstWithSvc id (.simdInsDup q op b c d e) s).status = .Running →
      Same s (execInstWithSvc id (.simdInsDup q op b c d e) s) ∧
        (execInstWithSvc id (.simdInsDup q op b c d e) s).pc = s.pc + 4#64 := by
  rw [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  have e1 : (!false && (0#4 : BitVec 4) == 0b0111#4) = false := by decide
  have e2 : (!false && (0#4 : BitVec 4) == 0b0101#4) = false := by decide
  simp only [execInstWithSvc, e1, e2, Bool.false_and, Bool.false_eq_true, if_false]
  have st : ∀ (m : String) (X : Prop), (s.setStatus (.Exception m)).status = .Running → X :=
    fun m X h => by cases h
  repeat' (first | exact fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ | exact st _ _ | refine ite_run (F := fun t => Same s t ∧ t.pc = s.pc + 4#64) ?_ ?_ | split)

theorem quiet_ok {q : Pt} (i : Instr) (hi : quiet i = true) : StepOk i q q := by
  intro svc s t _ ag _ _ rs rt
  have k : ∀ x : State, (execInstWithSvc svc i x).status = .Running →
      Same x (execInstWithSvc svc i x) ∧
      (execInstWithSvc svc i x).pc = x.pc + 4#64 ∧ leakedValues i x = [] := by
    intro x hx
    cases i <;> simp only [quiet, Bool.false_eq_true] at hi
    case nop => exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    case simdTbl a b c d e f => exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    case simdInsDup a op b c d e =>
      have h := dup_same a op b c d e hi x hx
      exact ⟨h.1, h.2, rfl⟩
  exact ⟨(k s rs).2.2.trans (k t rt).2.2.symm, ag_same ag (k s rs).1 (k t rt).1, (k s rs).2.1,
    (k t rt).2.1⟩

/-- `MOVN` writes a constant. -/
theorem movn_ok {q : Pt} (w : RegWidth) (rd : Reg) (imm : BitVec 16) (hw : Nat) :
    StepOk (.moveWide w .MOVN rd imm hw) q ⟨maskOf (newPub rd ++ regsOf q.m), q.fl⟩ := by
  intro svc s t _ ag _ _ _ _
  have e : ∀ x : State, execInstWithSvc svc (.moveWide w .MOVN rd imm hw) x =
      (x.writeReg w rd (~~~((imm.zeroExtend 64) <<< hw))).advancePC := fun _ => rfl
  have pc : ∀ (x : State) (v : BitVec 64), (x.writeReg w rd v).advancePC.pc = x.pc + 4#64 := by
    intro x v
    show (x.writeReg w rd v).pc + 4#64 = _
    rw [(writeReg_frm x w rd v).2.2.2]
  refine ⟨rfl, ?_, by rw [e, pc], by rw [e, pc]⟩
  rw [e, e]
  have a := ag_adv (ag_writeW ag w rd (~~~((imm.zeroExtend 64) <<< hw)))
  exact ⟨a.sp, fun n hn => a.regs n (maskOf_mem (mem_regsOf.mp hn)), a.flags⟩

/-- `transfer`, refusing secret writes to `sp`. -/
def trans (i : Instr) (q : Pt) : Option Pt :=
  match checkStep (regsOf q.m) q.fl i with
  | some (Q, fl') => some ⟨maskOf Q, fl'⟩
  | none =>
    match i with
    | .adr _ rd _ => some ⟨maskOf (newPub rd ++ regsOf q.m), q.fl⟩
    | .nop => some q
    | .moveWide w op rd imm hw =>
      if op = .MOVN then some ⟨maskOf (newPub rd ++ regsOf q.m), q.fl⟩ else
        if notSp (dst (.moveWide w op rd imm hw)) && dstOk (.moveWide w op rd imm hw) then
          transfer (.moveWide w op rd imm hw) q else none
    | .simdTbl .. => some q
    | .simdInsDup q' op b c d e =>
      if quiet (.simdInsDup q' op b c d e) then some q else
        if notSp (dst (.simdInsDup q' op b c d e)) && dstOk (.simdInsDup q' op b c d e) then
          transfer (.simdInsDup q' op b c d e) q else none
    | i => if notSp (dst i) && dstOk i then transfer i q else none

theorem trans_ok (i : Instr) (q q' : Pt) (h : trans i q = some q') : StepOk i q q' := by
  unfold trans at h
  cases hc : checkStep (regsOf q.m) q.fl i with
  | some r =>
    obtain ⟨Q, fl'⟩ := r
    rw [hc] at h
    cases h
    intro svc s t _ ag r0 t0 rs rt
    have hp : pubOk i = true := by
      unfold checkStep at hc
      split at hc
      · rename_i g; simp only [Bool.and_eq_true] at g; exact g.1.1.1
      · cases hc
    have ex : ∀ x : State, x.status = .Running → (execInstWithSvc svc i x).status = .Running →
        execInstWithSvc svc i x = eff i x ∧ (eff i x).pc = x.pc + 4#64 := by
      intro x x0 xr
      by_cases hm : isMem i = true
      · have ok := good_of_running hm svc x x0 xr
        have g : Good i := by
          cases i <;> simp only [isMem, Bool.false_eq_true] at hm
          · exact good_ldr _ _ _
          · exact good_str _ _ _
          · exact good_ldp _ _ _ _
          · exact good_stp _ _ _ _
          · exact good_multi _ _ _ _ _ _ _ _
        exact ⟨(g svc x ok).1, (g svc x ok).2.2⟩
      · have e : execInstWithSvc svc i x = eff i x := by
          cases i <;> first | rfl | (exact absurd rfl hm) | (simp only [pubOk, Bool.false_eq_true] at hp)
        have e2 : eff i x = execInstWithSvc id i x := by
          cases i <;> first | rfl | (exact absurd rfl hm)
        refine ⟨e, ?_⟩
        rw [e2]
        by_cases hn : secretOk i = true
        · exact (secret_frm i hn id x).1.2.2.2
        · have hv : isVec i = true := by
            cases i with
            | dataProc2 w op rd rn rm =>
              cases op <;> first | (exact absurd rfl hn) | (simp [pubOk] at hp)
            | simdInsDup a b c d e f => exact hp
            | _ => first | rfl | (exact absurd rfl hn) | (exact absurd rfl hm)
                          | (simp only [pubOk, Bool.false_eq_true] at hp)
          exact vec_pc i hv x (e2 ▸ e ▸ xr)
    obtain ⟨es, ps⟩ := ex s r0 rs
    obtain ⟨et, pt⟩ := ex t t0 rt
    obtain ⟨l, a⟩ := ag_step i hc ag
    refine ⟨l, ?_, by rw [es]; exact ps, by rw [et]; exact pt⟩
    rw [es, et]
    exact ⟨a.sp, fun n hn => a.regs n (maskOf_mem (mem_regsOf.mp hn)), a.flags⟩
  | none =>
    rw [hc] at h
    simp only at h
    by_cases ia : ∃ pg rd off, i = .adr pg rd off
    · obtain ⟨pg, rd, off, rfl⟩ := ia
      simp only at h; cases h; exact adr_ok pg rd off
    by_cases iq : quiet i = true
    · have : some q = some q' := by
        cases i <;> first
          | exact h
          | exact (if_pos iq).symm.trans h
          | (simp only [quiet, Bool.false_eq_true] at iq)
      cases this; exact quiet_ok i iq
    by_cases im : ∃ w rd imm hw, i = .moveWide w .MOVN rd imm hw
    · obtain ⟨w, rd, imm, hw, rfl⟩ := im
      change (if MoveWideOp.MOVN = .MOVN then some _ else _) = some q' at h
      rw [if_pos rfl] at h
      cases h; exact movn_ok w rd imm hw
    replace h : (if notSp (dst i) && dstOk i then transfer i q else none) = some q' := by
      cases i with
      | moveWide w op rd imm hw =>
        change (if op = .MOVN then _ else _) = some q' at h
        rwa [if_neg (show op ≠ .MOVN by intro e; subst e; exact im ⟨_, _, _, _, rfl⟩)] at h
      | _ => first
        | exact h | exact (if_neg iq).symm.trans h | exact absurd ⟨_, _, _, rfl⟩ ia
        | exact absurd rfl iq
    split at h
    case isFalse => cases h
    case isTrue g =>
    rw [Bool.and_eq_true] at g
    obtain ⟨gd0, gd'⟩ := g
    have gd : dst i ≠ some .sp := notSp_ne gd0
    have sec : ∀ q'', secretOk i = true →
        q'' = ⟨dropBit q.m (dst i), q.fl && !setsF2 i⟩ → StepOk i q q'' := by
      intro q'' hs e svc s t _ ag _ _ _ _
      subst e
      have a := secret_frm i hs svc s
      have b := secret_frm i hs svc t
      exact ⟨a.2.trans b.2.symm, ag_frm ag gd a.1 b.1, a.1.2.2.2, b.1.2.2.2⟩
    have gm : isGMem i = true → ∀ svc (s t : State), s.status = .Running → t.status = .Running →
        (execInstWithSvc svc i s).status = .Running → (execInstWithSvc svc i t).status = .Running →
        execInstWithSvc svc i s = gEff i s ∧ execInstWithSvc svc i t = gEff i t :=
      fun m svc s t a b c d => ⟨gEff_of m svc s c, gEff_of m svc t d⟩
    have wpc : ∀ (x : State) (w : RegWidth) (r : Reg) (v : BitVec 64),
        (x.writeReg w r v).pc = x.pc := fun x w r v => (writeReg_frm x w r v).2.2.2
    have mem : ∀ (a b : State) (x y : Memory), AgP q a b → AgP q (a.setMem x) (b.setMem y) :=
      fun a b x y k => ⟨k.sp, k.regs, k.flags⟩
    unfold transfer at h
    rw [hc] at h
    cases i with
    | logicalImm w op rd rn mask =>
      cases op <;> simp only at h
      case ANDS =>
        have hd : rd ≠ .sp := fun e => notSp_ne (d := some rd) gd' (e ▸ rfl)
        split at h
        · rename_i c; cases h; exact ands_ok w rd rn mask c hd
        · cases h
          intro svc s t _ ag _ _ _ _
          have a := secret_frm (.logicalImm w .ANDS rd rn mask) rfl svc s
          have b := secret_frm (.logicalImm w .ANDS rd rn mask) rfl svc t
          refine ⟨rfl, ?_, a.1.2.2.2, b.1.2.2.2⟩
          have k := ag_frm ag gd a.1 b.1
          exact ⟨k.sp, k.regs, fun x => absurd x Bool.false_ne_true⟩
      all_goals
        rw [if_pos (show secretOk _ = true from rfl)] at h
        cases h; exact sec _ rfl rfl
    | str sz rt a =>
      simp only at h
      split at h
      case isFalse => cases h
      rename_i ha
      cases h
      intro svc s t _ ag r0 t0 rs rt'
      obtain ⟨es, et⟩ := gm rfl svc s t r0 t0 rs rt'
      obtain ⟨ea, aw⟩ := ag_wb ag a ha
      rw [es, et]
      refine ⟨by simp only [leakedValues, ea], ?_, ?_, ?_⟩
      · simp only [gEff, ← ea]
        exact ag_adv (ag_wbk (mem _ _ _ _ ag) _)
      all_goals
        show (wbk _ _).pc + 4#64 = _
        rw [wbk_pc']; rfl
    | stp w r1 r2 a =>
      simp only at h
      split at h
      case isFalse => cases h
      rename_i ha
      cases h
      intro svc s t _ ag r0 t0 rs rt'
      obtain ⟨es, et⟩ := gm rfl svc s t r0 t0 rs rt'
      obtain ⟨ea, aw⟩ := ag_wb ag a ha
      rw [es, et]
      refine ⟨by simp only [leakedValues, ea], ?_, ?_, ?_⟩
      · simp only [gEff, ← ea]
        exact ag_adv (ag_wbk (mem _ _ _ _ ag) _)
      all_goals
        show (wbk _ _).pc + 4#64 = _
        rw [wbk_pc']; rfl
    | ldr w sz sg rt a =>
      simp only at h
      split at h
      case isFalse => cases h
      rename_i ha
      cases h
      have hd : rt ≠ .sp := fun e => notSp_ne (d := some rt) gd' (e ▸ rfl)
      intro svc s t _ ag r0 t0 rs rt'
      obtain ⟨es, et⟩ := gm rfl svc s t r0 t0 rs rt'
      obtain ⟨ea, aw⟩ := ag_wb ag a ha
      rw [es, et]
      refine ⟨by simp only [leakedValues, ea], ?_, ?_, ?_⟩
      · simp only [gEff, ← ea]
        exact ag_adv (ag_drop (ag_wbk ag _) _ _ hd _ _)
      all_goals
        show (State.writeReg _ _ _ _).pc + 4#64 = _
        rw [wpc, wbk_pc']
    | ldp w sg r1 r2 a =>
      simp only at h
      split at h
      case isFalse => cases h
      rename_i ha
      cases h
      have hd : r1 ≠ .sp ∧ r2 ≠ .sp := by
        change (notSp (some r1) && notSp (some r2)) = true at gd'
        rw [Bool.and_eq_true] at gd'
        exact ⟨fun e => notSp_ne gd'.1 (e ▸ rfl), fun e => notSp_ne gd'.2 (e ▸ rfl)⟩
      intro svc s t _ ag r0 t0 rs rt'
      obtain ⟨es, et⟩ := gm rfl svc s t r0 t0 rs rt'
      obtain ⟨ea, aw⟩ := ag_wb ag a ha
      rw [es, et]
      refine ⟨by simp only [leakedValues, ea], ?_, ?_, ?_⟩
      · simp only [gEff, ← ea]
        exact ag_adv (ag_drop (q := ⟨dropBit q.m (some r1), q.fl⟩)
          (ag_drop (ag_wbk ag _) _ _ hd.1 _ _) _ _ hd.2 _ _)
      all_goals
        show (State.writeReg _ _ _ _).pc + 4#64 = _
        rw [wpc, wpc, wbk_pc']
    | _ =>
      simp only at h
      split at h
      case isFalse => cases h
      rename_i hs
      cases h; exact sec _ hs rfl

/-! ## Branches and the lockstep -/

def sub (T : Nat → Option Pt) (o : Nat) (q : Pt) : Bool :=
  match T o with
  | some r => (r.m &&& q.m == r.m) && (!r.fl || q.fl)
  | none => false

/-- The offset reached from `off` by the displacement `d`. -/
def tgt (off : Nat) (d : BitVec 64) : Nat := (off + d.toNat) % 2 ^ 64

def okAt (T : Nat → Option Pt) (off : Nat) (i : Instr) (q : Pt) : Bool :=
  match i with
  | .b d => sub T (tgt off d) q
  | .bCond _ d => q.fl && sub T (tgt off d) q && sub T (off + 4) q
  | .cbz _ _ rt d => regPub (regsOf q.m) rt && sub T (tgt off d) q && sub T (off + 4) q
  | .ret _ => true
  | i =>
    match trans i q with
    | some q' => sub T (off + 4) q'
    | none => false

theorem sub_ag {T : Nat → Option Pt} {o : Nat} {q : Pt} (h : sub T o q = true) :
    ∃ r, T o = some r ∧ ∀ s t, AgP q s t → AgP r s t := by
  unfold sub at h
  cases e : T o with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨r, rfl, fun s t a => ⟨a.sp, fun n hn => a.regs n ?_, fun x => a.flags ?_⟩⟩
    · rw [mem_regsOf] at hn ⊢
      rw [← h.1, Nat.testBit_and, Bool.and_eq_true] at hn
      exact hn.2
    · rcases h.2 with c | c
      · rw [x] at c; cases c
      · exact c

theorem add_tgt (b : BitVec 64) (off : Nat) (d : BitVec 64) :
    b + BitVec.ofNat 64 off + d = b + BitVec.ofNat 64 (tgt off d) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [tgt, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_add_mod]

/-- What the lockstep needs at the offset `off`: the instruction fetched there, passing the check. -/
def Node (pl : Placement) (ex : String → Option (State → State)) (T : Nat → Option Pt) (off : Nat)
    (q : Pt) : Prop :=
  ∃ i : Instr, (∀ m : Memory, (P pl ex).CodeLoaded m →
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some i) ∧ okAt T off i q = true

section
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}
  {T : Nat → Option Pt} {Q₁ Q₂ : State → Prop}

theorem lock (hc : StopCompat stop₁ stop₂) (hT : ∀ off q, T off = some q → Node pl ex T off q)
    (hQ : ∀ f₁ f₂, Q₁ f₁ → Q₂ f₂ → (P pl ex).CodeLoaded f₁.mem → (P pl ex).CodeLoaded f₂.mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂ f₁ f₂) :
    ∀ (s₁ : State), Run (P pl ex) Q₁ s₁ → ∀ (s₂ : State), Run (P pl ex) Q₂ s₂ →
      ∀ off q, T off = some q → s₁.pc = pl.base + BitVec.ofNat 64 off →
        s₂.pc = pl.base + BitVec.ofNat 64 off → AgP q s₁ s₂ →
        (P pl ex).CodeLoaded s₁.mem → (P pl ex).CodeLoaded s₂.mem →
        ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  intro s₁ h₁
  induction h₁ with
  | @ret s₁ r run1 f1 k1 =>
    intro s₂ h₂ off q hq p1 p2 ag c1 c2
    obtain ⟨i, hf, -⟩ := hT off q hq
    have e : i = .ret r := by
      have := hf _ c1; rw [← p1, f1] at this; cases this; rfl
    subst e
    have f2 : (P pl ex).fetchMem s₂.mem s₂.pc = some (.ret r) := by rw [p2]; exact hf _ c2
    cases h₂ with
    | step _ g n _ => rw [f2] at g; cases g; simp [isRet] at n
    | ret run2 g k2 =>
      rw [f2] at g; cases g
      refine oe_exec (i := .ret r) hc (p1.trans p2.symm) ag.sp run1 run2 f1 f2 rfl ?_
      refine hQ _ _ k1 k2 ?_ ?_
      · exact codeLoaded_steps (Steps.step (Step.exec run1 f1) (Steps.refl _)) c1
      · exact codeLoaded_steps (Steps.step (Step.exec run2 f2) (Steps.refl _)) c2
  | @step s₁ i run1 f1 n1 k1 ih =>
    intro s₂ h₂ off q hq p1 p2 ag c1 c2
    obtain ⟨j, hf, hok⟩ := hT off q hq
    have e : j = i := by
      have := hf _ c1; rw [← p1, f1] at this; cases this; rfl
    subst e
    have f2 : (P pl ex).fetchMem s₂.mem s₂.pc = some j := by rw [p2]; exact hf _ c2
    cases h₂ with
    | ret _ g _ => rw [f2] at g; cases g; simp [isRet] at n1
    | @step _ i2 run2 g n2 k2 =>
      rw [f2] at g; cases g
      have c1' : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) j s₁).mem :=
        codeLoaded_steps (Steps.step (Step.exec run1 f1) (Steps.refl _)) c1
      have c2' : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) j s₂).mem :=
        codeLoaded_steps (Steps.step (Step.exec run2 f2) (Steps.refl _)) c2
      have go : leakedValues j s₁ = leakedValues j s₂ → ∀ o r, T o = some r →
          (execInstWithSvc (evalSvc (P pl ex).svc) j s₁).pc = pl.base + BitVec.ofNat 64 o →
          (execInstWithSvc (evalSvc (P pl ex).svc) j s₂).pc = pl.base + BitVec.ofNat 64 o →
          AgP r (execInstWithSvc (evalSvc (P pl ex).svc) j s₁)
            (execInstWithSvc (evalSvc (P pl ex).svc) j s₂) →
          ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
        intro hl o r hr a b c
        exact oe_exec (i := j) hc (p1.trans p2.symm) ag.sp run1 run2 f1 f2 hl
          (ih _ k2 o r hr a b c c1' c2')
      have gen : (match trans j q with
            | some q' => sub T (off + 4) q'
            | none => false) = true → ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
        intro h
        cases ht : trans j q with
        | none => rw [ht] at h; cases h
        | some q' =>
          rw [ht] at h
          obtain ⟨r, hr, ha⟩ := sub_ag h
          obtain ⟨l, a, pc1, pc2⟩ := trans_ok j q q' ht (evalSvc (P pl ex).svc) s₁ s₂ (p1.trans p2.symm)
            ag run1 run2 k1.running k2.running
          exact go l (off + 4) r hr (by rw [pc1, p1, pc4]) (by rw [pc2, p2, pc4]) (ha _ _ a)
      have br : ∀ (o : Nat) (a b : State) (x : BitVec 64), a.pc = x → b.pc = x →
          x = pl.base + BitVec.ofNat 64 o → sub T o q = true →
          a = execInstWithSvc (evalSvc (P pl ex).svc) j s₁ →
          b = execInstWithSvc (evalSvc (P pl ex).svc) j s₂ → AgP q a b →
          leakedValues j s₁ = leakedValues j s₂ → ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
        intro o a b x pa pb ex' hs ea eb agab hl
        obtain ⟨r, hr, ha⟩ := sub_ag hs
        subst ea eb
        exact go hl o r hr (pa.trans ex') (pb.trans ex') (ha _ _ agab)
      cases j with
      | b d =>
        refine br (tgt off d) _ _ (pl.base + BitVec.ofNat 64 off + d) ?_ ?_ (add_tgt _ _ _) hok
          rfl rfl ⟨ag.sp, ag.regs, ag.flags⟩ rfl
        · show s₁.pc + d = _; rw [p1]
        · show s₂.pc + d = _; rw [p2]
      | bCond c d =>
        have hok' : (q.fl && sub T (tgt off d) q && sub T (off + 4) q) = true := hok
        simp only [Bool.and_eq_true] at hok'
        obtain ⟨⟨hfl, ht⟩, hn⟩ := hok'
        have ps : s₂.pstate = s₁.pstate := (ag.flags hfl).symm
        have ex1 : ∀ x : State, execInstWithSvc (evalSvc (P pl ex).svc) (.bCond c d) x =
            if ConditionHolds c x.pstate then x.setPC (x.pc + d) else x.advancePC := fun _ => rfl
        by_cases hcnd : ConditionHolds c s₁.pstate = true
        · refine br (tgt off d) (s₁.setPC (s₁.pc + d)) (s₂.setPC (s₂.pc + d))
            (pl.base + BitVec.ofNat 64 off + d) ?_ ?_ (add_tgt _ _ _) ht ?_ ?_
            ⟨ag.sp, ag.regs, ag.flags⟩ rfl
          · show s₁.pc + d = _; rw [p1]
          · show s₂.pc + d = _; rw [p2]
          · rw [ex1, if_pos hcnd]
          · rw [ex1, ps, if_pos hcnd]
        · refine br (off + 4) s₁.advancePC s₂.advancePC
            (pl.base + BitVec.ofNat 64 off + 4#64) ?_ ?_ (pc4 _ _) hn ?_ ?_
            ⟨ag.sp, ag.regs, ag.flags⟩ rfl
          · show s₁.pc + 4#64 = _; rw [p1]
          · show s₂.pc + 4#64 = _; rw [p2]
          · rw [ex1, if_neg hcnd]
          · rw [ex1, ps, if_neg hcnd]
      | cbz w nz rt d =>
        have hok' : (regPub (regsOf q.m) rt && sub T (tgt off d) q && sub T (off + 4) q) = true := hok
        simp only [Bool.and_eq_true] at hok'
        obtain ⟨⟨hr, ht⟩, hn⟩ := hok'
        have rv : s₂.readReg w rt = s₁.readReg w rt := by
          have := read_pub ag rt hr
          unfold State.readReg State.readReg32; cases w <;> simp only [this]
        let cnd : State → Bool := fun x =>
          if nz then (x.readReg w rt == 0#64) != true else x.readReg w rt == 0#64
        have ex1 : ∀ x : State, execInstWithSvc (evalSvc (P pl ex).svc) (.cbz w nz rt d) x =
            if cnd x then x.setPC (x.pc + d) else x.advancePC := fun _ => rfl
        have c2e : cnd s₂ = cnd s₁ := by simp only [cnd, rv]
        by_cases hcnd : cnd s₁ = true
        · refine br (tgt off d) (s₁.setPC (s₁.pc + d)) (s₂.setPC (s₂.pc + d))
            (pl.base + BitVec.ofNat 64 off + d) ?_ ?_ (add_tgt _ _ _) ht ?_ ?_
            ⟨ag.sp, ag.regs, ag.flags⟩ rfl
          · show s₁.pc + d = _; rw [p1]
          · show s₂.pc + d = _; rw [p2]
          · rw [ex1, if_pos hcnd]
          · rw [ex1, c2e, if_pos hcnd]
        · refine br (off + 4) s₁.advancePC s₂.advancePC
            (pl.base + BitVec.ofNat 64 off + 4#64) ?_ ?_ (pc4 _ _) hn ?_ ?_
            ⟨ag.sp, ag.regs, ag.flags⟩ rfl
          · show s₁.pc + 4#64 = _; rw [p1]
          · show s₂.pc + 4#64 = _; rw [p2]
          · rw [ex1, if_neg hcnd]
          · rw [ex1, c2e, if_neg hcnd]
      | ret r => simp [isRet] at n1
      | _ => exact gen hok

end
end AesGcmCtAes

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw Leakage
open AesGcmDebianCt (arity opensslDebianAesGcmCtLib opensslDebianAesGcmCtText)

/-- The annotation as a list, one entry per word from the offset `F`. -/
def tblT (F : Nat) (tbl : List (Option Pt)) (off : Nat) : Option Pt :=
  if F ≤ off ∧ off % 4 = 0 then (tbl[(off - F) / 4]?).join else none

/-- The computed check of the word `k` of the slice. -/
def checkAt (F : Nat) (W : List (BitVec 32)) (tbl : List (Option Pt)) (E : List Nat) (k : Nat) :
    Bool :=
  match (tbl[k]?).join with
  | none => true
  | some q =>
    decide (k ∈ E) ||
      match (W[k]?).bind decode with
      | some i => okAt (tblT F tbl) (F + 4 * k) i q
      | none => false

def checkRange (F : Nat) (W : List (BitVec 32)) (tbl : List (Option Pt)) (E : List Nat)
    (a n : Nat) : Bool := (List.range' a n).all (checkAt F W tbl E)

/-- The nodes of a slice: computed, except at the indices `E` (relocated words). -/
theorem nodes {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (hF : F % 4 = 0 ∧ F + 4 * W.length ≤ 67272) (tbl : List (Option Pt)) (E : List Nat)
    (hl : tbl.length ≤ W.length)
    (hr : (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off ∨ (r.off - F) / 4 ∈ E)) = true)
    (h : ∀ k, k < tbl.length → checkAt F W tbl E k = true)
    (hE : ∀ k ∈ E, ∀ q, tblT F tbl (F + 4 * k) = some q → Node pl ex (tblT F tbl) (F + 4 * k) q) :
    ∀ off q, tblT F tbl off = some q → Node pl ex (tblT F tbl) off q := by
  intro off q hq
  have hq' := hq
  unfold tblT at hq'
  split at hq'
  case isFalse => cases hq'
  rename_i g
  obtain ⟨g1, g2⟩ := g
  have e : off = F + 4 * ((off - F) / 4) := by omega
  generalize hk : (off - F) / 4 = k at hq' e
  have klt : k < tbl.length := by
    by_contra c
    rw [List.getElem?_eq_none (by omega)] at hq'
    cases hq'
  by_cases c : k ∈ E
  · rw [e] at hq ⊢; exact hE k c q hq
  have ck := h k klt
  unfold checkAt at ck
  rw [hq'] at ck
  simp only [c, decide_false, Bool.false_or] at ck
  have kW : k < W.length := by omega
  rw [List.getElem?_eq_getElem kW] at ck
  simp only [Option.bind_some] at ck
  cases hd : decode W[k] with
  | none => rw [hd] at ck; cases ck
  | some i =>
    rw [hd] at ck
    refine ⟨i, fun m hm => ?_, by rw [e]; exact ck⟩
    have rn : opensslDebianAesGcmCtText.relocAt? off = none := by
      unfold CodeBlock.relocAt?
      rw [List.find?_eq_none]
      intro r hrm
      have := of_decide_eq_true (List.all_eq_true.mp hr r hrm)
      simp only [beq_iff_eq]
      intro re
      rcases this with x | x | x
      · omega
      · omega
      · rw [re, hk] at x; exact c x
    exact fetch_slice hP hm S k off (List.getElem?_eq_getElem kW) (by omega) rn hd

/-- `checkAt` for all indices, from checks of ranges. -/
theorem range_check {F : Nat} {W : List (BitVec 32)} {tbl : List (Option Pt)} {E : List Nat}
    {a n k : Nat} (h : checkRange F W tbl E a n = true) (h1 : a ≤ k) (h2 : k < a + n) :
    checkAt F W tbl E k = true :=
  List.all_eq_true.mp h k (List.mem_range'.mpr ⟨k - a, by omega, by omega⟩)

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

/-- `adrp xN, sym; add xN, xN, :lo12:sym` (adjacent, relaxed by the linker or not) puts
`sym + addend` into `xN`. -/
theorem adrp_add {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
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


theorem adrp_nodes {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    : ∃ i1 i2 : Instr, (∀ m : Memory, (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some i1 ∧
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) = some i2) ∧
      (i1 = .nop ∨ ∃ imm, i1 = .adr true (.gpr n) imm) ∧
      ((∃ imm, i2 = .adr false (.gpr n) imm) ∨
        (∃ imm, i2 = .addSubImm .W64 .ADD (.gpr n) (.gpr n) imm false)) := by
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
  have f : ∀ m : Memory, (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = decode (T.patchedWord pl off) ∧
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        decode (T.patchedWord pl (off + 4)) :=
    fun m hCL => ⟨fetch_word hP hCL hal1 hlen1, fetch_word hP hCL hal2 hlen2⟩
  cases hx : pl.relax off
  · rw [ht1, k1] at hr1
    simp only [hx, Bool.false_eq_true, if_false] at pw1 pw2
    have d1 := decode_adrp cA hr1
    rw [hrd, fromZR_ne hn, ← pw1] at d1
    have d2 := decode_addLo12 cB (T.target pl r1)
    rw [rd2, rn2, fromSP_ne hn, ← pw2] at d2
    exact ⟨_, _, fun m hCL => ⟨(f m hCL).1.trans d1, (f m hCL).2.trans d2⟩, Or.inr ⟨_, rfl⟩,
      Or.inr ⟨_, rfl⟩⟩
  · have hr2 : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      have := (textPlaceable hP).relaxed_ok off r2 (by rw [← hrx] at hx; exact hx) h2
      rwa [tt] at this
    simp only [hx, if_true] at pw1 pw2
    have d1 : decode (T.patchedWord pl off) = some .nop := by rw [pw1, decode_nopWord]
    have d2 := decode_adrRelaxed w2 hr2
    rw [rd2, fromZR_ne hn, ← pw2] at d2
    exact ⟨_, _, fun m hCL => ⟨(f m hCL).1.trans d1, (f m hCL).2.trans d2⟩, Or.inl rfl,
      Or.inl ⟨_, rfl⟩⟩

end AesGcmCtAes

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebianCt

/-- `spec` with the library's data objects added to its pre- and postcondition. -/
def withDataCt {α : Type} (pl : Placement) (spec : Spec α) : Spec α :=
  { spec with
    pre := fun x s0 => spec.pre x s0 ∗ opensslDebianAesGcmCtLib.dataInit pl
    post := fun x s0 sf => spec.post x s0 sf ∗ opensslDebianAesGcmCtLib.dataInit pl }

/-- The walk of one run of the function `name` under the contract `spec`. -/
def WalkOk {α : Type} (spec : Spec α) (name : String) (pl : Placement)
    (ex : String → Option (State → State)) : Prop :=
  ∀ (g : α) (R : SepProp) (s0 : State), s0.pc = opensslDebianAesGcmCtLib.fnAddr pl name →
    s0.status = .Running → s0.mem ⊨ spec.pre g s0 ∗ R → s0.spAligned = true →
    (AesGcmCtFw.P pl ex).CodeLoaded s0.mem →
    Reach (AesGcmCtFw.P pl ex) s0 (fun sf => SubroutineOutcome spec g R s0 sf)

/-- The state after the last `ret` is running, so a returned outcome is the only one left. -/
theorem Run.mono_running {p : Program} {Q Q' : State → Prop} {s : State} (h : Run p Q s)
    (hq : ∀ f, Q f → f.status = .Running → Q' f) : Run p Q' s := by
  induction h with
  | @ret s r hrun hf k =>
    refine Run.ret hrun hf (hq _ k ?_)
    exact hrun
  | step hrun hf hn _ ih => exact Run.step hrun hf hn ih

theorem walk_returned {α : Type} {spec : Spec α} {name : String} {pl : Placement}
    {ex : String → Option (State → State)} (h : WalkOk spec name pl ex) (g : α) (R : SepProp)
    (s0 : State) (hpc : s0.pc = opensslDebianAesGcmCtLib.fnAddr pl name)
    (hrun : s0.status = .Running) (hm : s0.mem ⊨ spec.pre g s0 ∗ R) (hal : s0.spAligned = true)
    (hc : (AesGcmCtFw.P pl ex).CodeLoaded s0.mem) :
    Run (AesGcmCtFw.P pl ex) (fun f => Returned s0 f ∧ CallingConventionPreserved s0 f ∧
      (f.mem ⊨ spec.post g s0 f ∗ R)) s0 := by
  refine Run.mono_running (h g R s0 hpc hrun hm hal hc) (fun f o r => ?_)
  rcases o with o | ⟨e, -⟩ | ⟨_, e, -⟩ | ⟨e, -⟩
  · exact o
  all_goals (rw [r] at e; cases e)

end AesGcmCtAes

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebianCt

/-- The walk's outcome at the return is the contract's `Ret`. -/
theorem ret_of_walk {pl : Placement} {ex : String → Option (State → State)} {c f : State}
    (r : Returned c f) (cc : CallingConventionPreserved c f)
    (l : (AesGcmCtFw.P pl ex).CodeLoaded f.mem) : Ret pl ex c f := by
  refine ⟨r.1.trans ?_, r.2.1, r.2.2, l, fun k h1 h2 => ?_⟩
  · exact readGpr_eq c 30#5 (by decide)
  have h31 : k ≠ 31#5 := fun e => by subst e; simp at h2
  rw [← readGpr_eq f k h31, ← readGpr_eq c k h31]
  obtain ⟨-, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := cc
  have e : k = BitVec.ofNat 5 k.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  generalize k.toNat = n at h1 h2
  interval_cases n
  exacts [a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29]

/-- A mask of argument registers: the registers it names are below `n`. -/
theorem agP_args {n m : Nat} (hm : m < 2 ^ n) {c₁ c₂ : State} (hsp : c₁.sp = c₂.sp)
    (ha : ArgsEq n c₁ c₂) : AgP ⟨m, false⟩ c₁ c₂ := by
  refine ⟨hsp, fun k hk => ha k ?_, fun h => absurd h Bool.false_ne_true⟩
  have h := mem_regsOf.mp hk
  by_contra c
  have : m < 2 ^ k.toNat := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show (Pt.mk m false).m = m from rfl, Nat.testBit_lt_two_pow this] at h
  cases h

end AesGcmCtAes
end

section
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmCtAes.SetKey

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

/-- Round-key block `j`: words `4j … 4j+3`. -/
def blk (key : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  W key i ++ W key (i + 1) ++ W key (i + 2) ++ W key (i + 3)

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

theorem expandedKey_blk (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i + 4 ≤ 4 * (key.length / 4 + 6) + 4) :
    ((expandedKey key).drop (4 * i)).take 16 = blk key i := by
  rw [expandedKey_eq key hk, show (16 : Nat) = 4 * 4 from rfl,
    flatten_slice (W key) _ i 4 (fun j hj => W_length key hk j hj) hi]
  simp [blk, List.range'_succ, List.append_assoc]

theorem expandedKey_blk2 (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i + 2 ≤ 4 * (key.length / 4 + 6) + 4) :
    ((expandedKey key).drop (4 * i)).take 8 = W key i ++ W key (i + 1) := by
  have h := flatten_slice (W key) _ i 2 (fun j hj => W_length key hk j hj) hi
  rw [← expandedKey_eq key hk] at h
  simpa [List.range'_succ] using h

/-! ## Register operations on byte lists -/

/-- The 16 bytes of a vector register in memory order. -/
def L16 (v : BitVec 128) : List (BitVec 8) := (List.range 16).map fun i => v.extractLsb' (8 * i) 8

theorem L16_xor (a b : BitVec 128) : L16 (a ^^^ b) = xorBytes (L16 a) (L16 b) := by
  apply List.ext_getElem (by simp [L16, xorBytes])
  intro j h1 h2
  simp only [L16, xorBytes, List.getElem_map, List.getElem_range, List.getElem_zipWith]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- `EXT Vd.16B, V0, Vn, #12` with a zero first source: the words move up by one. -/
theorem L16_extz (x : BitVec 128) :
    L16 (((x ++ 0#128) >>> 96).truncate 128) = [0, 0, 0, 0] ++ (L16 x).take 12 := by
  have hb : ∀ j, j < 16 → ((((x ++ 0#128) >>> 96).truncate 128).extractLsb' (8 * j) 8 : BitVec 8) =
      if j < 4 then 0#8 else x.extractLsb' (8 * (j - 4)) 8 := by
    intro j hj
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, show 8 * j + i < 128 by omega]
    by_cases h : j < 4
    · simp [h, show 96 + (8 * j + i) < 128 by omega]
    · simp only [h, if_false, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
        show ¬ 96 + (8 * j + i) < 128 by omega, decide_false, Bool.false_eq_true]
      congr 1; omega
  apply List.ext_getElem (by simp [L16])
  intro j h1 h2
  have hj : j < 16 := by simpa [L16] using h1
  simp only [L16, List.getElem_map, List.getElem_range]
  rw [hb j hj]
  interval_cases j <;> simp [List.range_succ]

/-- The single-register `TBL` of the semantics (16 lanes). -/
def tbl1 (t idxV : BitVec 128) : BitVec 128 := Id.run do
  let mut acc : BitVec 128 := 0#128
  for i in [0:16] do
    let idx := ((idxV >>> (i * 8)) &&& 0xff#128).toNat
    let b : BitVec 128 :=
      if idx < 16 then (t >>> ((idx % 16) * 8)) &&& 0xff#128 else 0#128
    acc := acc ||| (b <<< (i * 8))
  return acc

def tblB (t idxV : BitVec 128) (i : Nat) : BitVec 128 :=
  let idx := ((idxV >>> (i * 8)) &&& 0xff#128).toNat
  if idx < 16 then (t >>> ((idx % 16) * 8)) &&& 0xff#128 else 0#128

theorem tbl1_eq (t m : BitVec 128) :
    tbl1 t m = (List.range 16).foldl (fun acc i => acc ||| (tblB t m i <<< (i * 8))) 0#128 := by
  simp [tbl1, tblB, List.range_eq_range']

theorem tblB_small (t m : BitVec 128) (i k : Nat) (h : 8 ≤ k) : (tblB t m i).getLsbD k = false := by
  unfold tblB
  dsimp only
  split
  · rw [BitVec.getLsbD_and]
    have : (0xff#128).getLsbD k = false := by
      rw [BitVec.getLsbD_ofNat]
      have : Nat.testBit 255 k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
          (Nat.pow_le_pow_right (by decide) h))
      simp [this]
    simp [this]
  · simp

theorem foldl_or_getLsbD (f : Nat → BitVec 128) (l : List Nat) (a : BitVec 128) (k : Nat) :
    (l.foldl (fun acc i => acc ||| f i) a).getLsbD k = (a.getLsbD k || l.any fun i => (f i).getLsbD k) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, Bool.or_assoc]

theorem tbl1_byte (t m : BitVec 128) (j : Nat) (hj : j < 16) :
    (tbl1 t m).extractLsb' (8 * j) 8 = (tblB t m j).extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, Nat.zero_add]
  rw [tbl1_eq, foldl_or_getLsbD]
  simp only [BitVec.getLsbD_zero, Bool.false_or]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [BitVec.getLsbD_shiftLeft] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨_, h2⟩, h3⟩ := h
    by_cases hij : i = j
    · subst hij; rwa [show 8 * i + b - i * 8 = b by omega] at h3
    · rw [tblB_small t m i _ (by omega)] at h3; cases h3
  · intro h
    refine ⟨j, by simpa using hj, ?_⟩
    rw [BitVec.getLsbD_shiftLeft, show 8 * j + b - j * 8 = b by omega, h]
    simp [show 8 * j + b < 128 by omega, show ¬ 8 * j + b < j * 8 by omega]

theorem tblB_byte (t m : BitVec 128) (j : Nat) :
    (tblB t m j).extractLsb' 0 8 = (L16 t).getD (m.extractLsb' (8 * j) 8).toNat 0 := by
  have hidx : ((m >>> (j * 8)) &&& 0xff#128).toNat = (m.extractLsb' (8 * j) 8).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat,
      show (0xff#128).toNat = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]
  unfold tblB
  dsimp only
  rw [hidx]
  generalize (m.extractLsb' (8 * j) 8).toNat = n
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [L16] using h)]
    simp only [L16, List.getElem_map, List.getElem_range, Option.getD_some]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    have : (0xff#128).getLsbD b = true := by
      interval_cases b <;> rfl
    simp [hb, this, Nat.mod_eq_of_lt h, Nat.mul_comm, show b < 128 by omega]
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [L16]; omega)]
    simp

theorem L16_tbl1 (t m : BitVec 128) :
    L16 (tbl1 t m) = (L16 m).map fun i => (L16 t).getD i.toNat 0 := by
  conv_lhs => rw [L16]
  conv_rhs => arg 2; rw [L16]
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  rw [Function.comp, tbl1_byte t m j (by simpa using hj), tblB_byte]

end AesGcmCtAes.SetKey
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open Arm64 AesGcmDebian.Fips197

theorem sbox_table : ∀ y < 256,
    BitVec.ofNat 8 (aesSBoxTable[y]!).toNat = sbox (BitVec.ofNat 8 y) := by decide +kernel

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



theorem L16_aese (d n : BitVec 128) :
    L16 (evalAesOp .AESE d n) = shiftRows (subBytes (xorBytes (L16 d) (L16 n))) := by
  apply List.ext_getElem (by simp [L16, shiftRows])
  intro j h1 h2
  simp only [L16, List.length_map, List.length_range] at h1
  simp only [L16, List.getElem_map, List.getElem_range, shiftRows]
  rw [aese_byte d n j h1]
  interval_cases j <;> simp [aesePerm, subBytes, xorBytes, extract_xor]

/-- The words move up by one (`EXT` with a zero first source). -/
def xw (v : BitVec 128) : BitVec 128 := ((v ++ 0#128) >>> 96).truncate 128

/-- OpenSSL's schedule step: `v ^ x v ^ x² v ^ x³ v ^ t`. -/
def stepW (v t : BitVec 128) : BitVec 128 := v ^^^ xw v ^^^ xw (xw v) ^^^ xw (xw (xw v)) ^^^ t

def rep4 (u : Word) : List (BitVec 8) := u ++ u ++ u ++ u

theorem len4 {u : Word} (h : u.length = 4) : ∃ a b c d, u = [a, b, c, d] := by
  match u, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem L16_xw (v : BitVec 128) : L16 (xw v) = [0, 0, 0, 0] ++ (L16 v).take 12 := L16_extz v

theorem L16_stepW (v t : BitVec 128) (a b c d u : Word) (ha : a.length = 4) (hb : b.length = 4)
    (hc : c.length = 4) (hd : d.length = 4) (hu : u.length = 4)
    (hv : L16 v = a ++ b ++ c ++ d) (ht : L16 t = rep4 u) :
    L16 (stepW v t) = xorBytes a u ++ xorBytes b (xorBytes a u) ++
      xorBytes c (xorBytes b (xorBytes a u)) ++ xorBytes d (xorBytes c (xorBytes b (xorBytes a u))) := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := len4 ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := len4 hb
  obtain ⟨c0, c1, c2, c3, rfl⟩ := len4 hc
  obtain ⟨d0, d1, d2, d3, rfl⟩ := len4 hd
  obtain ⟨u0, u1, u2, u3, rfl⟩ := len4 hu
  unfold stepW
  simp only [L16_xor, L16_xw, hv, ht, rep4]
  simp only [xorBytes, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.zipWith_cons_cons, List.zipWith_nil_right, BitVec.xor_zero, BitVec.zero_xor,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ac_rfl

/-- `AESE` against zero on a state of four equal columns is `SUBWORD` on each column. -/
theorem xor_zeroBytes (x : BitVec 128) : xorBytes (L16 x) (L16 0#128) = L16 x := by
  rw [← L16_xor, BitVec.xor_zero]

theorem L16_aese_rep (x : BitVec 128) (u : Word) (hu : u.length = 4) (hx : L16 x = rep4 u) :
    L16 (evalAesOp .AESE x 0#128) = rep4 (subWord u) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := len4 hu
  rw [L16_aese, xor_zeroBytes, hx]
  rfl

end AesGcmCtAes.SetKey
end

section
/-! # Instruction lemmas of `aes_v8_set_encrypt_key` not in the shared framework -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebian.Fips197

/-- A 32-bit word repeated in the four lanes. -/
def rep (w : BitVec 32) : BitVec 128 := w ++ w ++ w ++ w

/-- `V` register after `LD1 {Vt.8B}`. -/
def zx (x : BitVec 64) : BitVec 128 := x.zeroExtend 128

theorem rep_getLsbD (w : BitVec 32) (i : Nat) (hi : i < 128) :
    (rep w).getLsbD i = w.getLsbD (i % 32) := by
  simp only [rep, BitVec.getLsbD_append]
  by_cases h1 : i < 32
  · simp [h1, Nat.mod_eq_of_lt h1]
  · by_cases h2 : i - 32 < 32
    · simp [h1, h2, show i % 32 = i - 32 by omega]
    · by_cases h3 : i - 32 - 32 < 32
      · simp [h1, h2, h3, show i % 32 = i - 32 - 32 by omega]
      · simp [h1, h2, h3, show i % 32 = i - 32 - 32 - 32 by omega]

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_tbl (rm n d : BitVec 5) :
    execInstWithSvc svc (.simdTbl true rm 0#2 false n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (tbl1 (v n) (v rm))) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  have key : tbl1 (v n) (v rm) = (List.range 16).foldl (fun acc i =>
      acc ||| ((if ((v rm >>> (i * 8)) &&& 0xff#128).toNat < 16 * 1 then
        ((v (n + BitVec.ofNat 5 (((v rm >>> (i * 8)) &&& 0xff#128).toNat / 16))) >>>
          ((((v rm >>> (i * 8)) &&& 0xff#128).toNat % 16) * 8)) &&& 0xff#128
        else 0#128) <<< (i * 8))) 0#128 := by
    rw [tbl1_eq]
    congr 1
    funext acc i
    unfold tblB
    dsimp only
    congr 2
    by_cases h : ((v rm >>> (i * 8)) &&& 0xff#128).toNat < 16
    · rw [if_pos h, if_pos (by omega), Nat.div_eq_of_lt h]
      simp
    · rw [if_neg h, if_neg (by omega)]
  rw [key]
  simp [execInstWithSvc, mkS_readV, List.range_eq_range']

theorem ex_movi8 (d : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x08#5 d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (rep 0x08080808#32)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

/-- `SUB V2.16B, V2.16B, V6.16B` on the values it meets. -/
theorem ex_sub16 (h2 : v 2#5 = rep 0x0c0f0e0d#32) (h6 : v 6#5 = rep 0x08080808#32) :
    execInstWithSvc svc (.simdThreeSame true true 0x0#2 0x06#5 0x10#5 0x02#5 0x02#5)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v 2#5 (rep 0x04070605#32)) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp [execInstWithSvc, h2, h6]
  have e : (zipSimdLanes true 8 (rep 0x0c0f0e0d#32) (rep 0x08080808#32) fun a b => a - b) =
      rep 0x04070605#32 := by decide +kernel
  exact congrArg (fun x => mkS s0 (pc + 4#64) r sp ps m (upd v 2#5 x)) e

/-- `SHL V1.16B, V1.16B, #1` on a replicated word. -/
theorem ex_shl1 (c c' : BitVec 32) (h : v 1#5 = rep c)
    (he : (mapSimdLanes true 8 (rep c) (fun x => x <<< 1)) = rep c') :
    execInstWithSvc svc (.simdImmShift true false 0x1#4 0x1#3 0x0a#5 0x01#5 0x01#5)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v 1#5 (rep c')) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp [execInstWithSvc, h]
  exact congrArg (fun x => mkS s0 (pc + 4#64) r sp ps m (upd v 1#5 x)) he

theorem ex_dup3 (n d : BitVec 5) :
    execInstWithSvc svc (.simdInsDup true false 0x1c#5 0x0#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (rep ((v n).extractLsb' 96 32))) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp [execInstWithSvc]
  refine congrArg (fun x => mkS s0 (pc + 4#64) r sp ps m (upd v d x)) ?_
  generalize v n = x
  simp [mapSimdLanes, getSimdLane, List.range', rep]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e : ((BitVec.extractLsb' 96 32 x ++ BitVec.extractLsb' 96 32 x ++ BitVec.extractLsb' 96 32 x ++
      BitVec.extractLsb' 96 32 x : BitVec 128)).getLsbD i = x.getLsbD (96 + i % 32) := by
    refine (rep_getLsbD (x.extractLsb' 96 32) i hi).trans ?_
    rw [BitVec.getLsbD_extractLsb']
    simp [show i % 32 < 32 by omega]
  rw [e]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat,
    Nat.testBit_eq_decide_div_mod_eq]

theorem ex_ld1_8_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 8 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true false sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 8#64)) sp ps m (upd v t (zx (m.read64 (r n)))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc, zx]

theorem ex_st1_8_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 8 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false false sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 8#64)) sp ps (m.write64 (r n) ((v t).truncate 64)) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

theorem ex_movn64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVN (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (~~~(imm.zeroExtend 64))) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_cmp32 (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hn]

theorem ex_subs32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS (.gpr d) (.gpr d) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d ((AddWithCarry32 ((r d).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).1.zeroExtend 64))
        sp (AddWithCarry32 ((r d).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd]

theorem ex_tst32 (n : BitVec 5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .ANDS .xzr (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        { n := (((r n).truncate 32).zeroExtend 64 &&& mask |>.truncate 32).msb,
          z := ((((r n).truncate 32).zeroExtend 64 &&& mask).truncate 32 == 0#32),
          c := false, v := false } m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32, hn]

theorem ex_str32 (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5)
    (hw : m.canWrite (r n) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr a) (.Offset (.gpr n) 0#64)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n) ((r a).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldr_post_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead sp 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 sp)) (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

theorem awc32_dec : ∀ k < 16,
    (AddWithCarry32 (BitVec.ofNat 32 (k + 1)) (~~~(1#32)) true).1 = BitVec.ofNat 32 k ∧
    (AddWithCarry32 (BitVec.ofNat 32 (k + 1)) (~~~(1#32)) true).2.z = decide (k = 0) := by
  decide +kernel

section
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- `EXT Vd, V0, Vk, #12` with `V0 = 0`. -/
theorem ex_xw (k n d : BitVec 5) (h : v n = 0#128) :
    execInstWithSvc svc (.simdExt true k 12#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (xw (v k))) := by
  rw [ex_ext, h]; rfl

end

end AesGcmCtAes.SetKey
end

section
/-! # The three schedule steps against `KEYEXPANSION` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open Arm64 AesGcmDebian.Fips197

/-- The round constant byte of round `j` (`1 ≤ j ≤ 10`). -/
def rcv (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ([1, 2, 4, 8, 16, 32, 64, 128, 27, 54].getD (j - 1) 0)

def rcB (j : Nat) : Word := (List.range 4).map fun i => (rcv j).extractLsb' (8 * i) 8

theorem rcon_eq (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ 10) : rcon j = rcB j := by
  have : ∀ j < 11, 1 ≤ j → rcon j = rcB j := by decide +kernel
  exact this j (by omega) h1

theorem L16_rep (w : BitVec 32) :
    L16 (rep w) = rep4 ((List.range 4).map fun i => w.extractLsb' (8 * i) 8) := by
  have h : ∀ j, j < 16 → (rep w).extractLsb' (8 * j) 8 = w.extractLsb' (8 * (j % 4)) 8 := by
    intro j hj
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [rep_getLsbD w _ (by omega), show (8 * j + i) % 32 = 8 * (j % 4) + i by omega]
  unfold L16 rep4
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < 16 := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  rw [h j hj]
  interval_cases j <;> rfl

theorem L16_word3 (v : BitVec 128) (a b c d : Word) (ha : a.length = 4) (hb : b.length = 4)
    (hc : c.length = 4) (hd : d.length = 4) (hv : L16 v = a ++ b ++ c ++ d) :
    L16 (rep (v.extractLsb' 96 32)) = rep4 d := by
  rw [L16_rep]
  congr 1
  have : (List.range 4).map (fun i => (v.extractLsb' 96 32).extractLsb' (8 * i) 8) =
      (L16 v).drop 12 := by
    have e : ∀ i, i < 4 → (v.extractLsb' 96 32).extractLsb' (8 * i) 8 =
        v.extractLsb' (8 * (12 + i)) 8 := by
      intro i hi
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        show 8 * i + k < 32 by omega]
      congr 1; omega
    have e0 : (v.extractLsb' 96 32).extractLsb' 0 8 = v.extractLsb' 96 8 := by
      simpa using e 0 (by omega)
    simp [L16, List.range_succ, e0, e 1, e 2, e 3]
  rw [this, hv, List.drop_left' (by simp [ha, hb, hc])]

/-- The mask that rotates the last word into all four columns. -/
abbrev M1 : BitVec 128 := rep 0x0c0f0e0d#32
/-- The mask that rotates the second word into all four columns. -/
abbrev M2 : BitVec 128 := rep 0x04070605#32

theorem L16_M1 : L16 M1 = [13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12] := by
  decide +kernel

theorem L16_M2 : L16 M2 = [5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7, 4] := by
  decide +kernel

theorem L16_tbl_M1 (v : BitVec 128) (a b c d : Word) (ha : a.length = 4) (hb : b.length = 4)
    (hc : c.length = 4) (hd : d.length = 4) (hv : L16 v = a ++ b ++ c ++ d) :
    L16 (tbl1 v M1) = rep4 (rotWord d) := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := len4 ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := len4 hb
  obtain ⟨c0, c1, c2, c3, rfl⟩ := len4 hc
  obtain ⟨d0, d1, d2, d3, rfl⟩ := len4 hd
  rw [L16_tbl1, L16_M1, hv]
  rfl

theorem L16_tbl_M2 (v : BitVec 128) (a b : Word) (rest : List (BitVec 8)) (ha : a.length = 4)
    (hb : b.length = 4) (hv : L16 v = a ++ b ++ rest) :
    L16 (tbl1 v M2) = rep4 (rotWord b) := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := len4 ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := len4 hb
  rw [L16_tbl1, L16_M2, hv]
  rfl

theorem rotWord_length (d : Word) (hd : d.length = 4) : (rotWord d).length = 4 := by
  simp [rotWord, hd]

theorem subWord_length (d : Word) (hd : d.length = 4) : (subWord d).length = 4 := by
  simp [subWord, hd]

theorem rep4_xor (a b : Word) (h : a.length = b.length) :
    xorBytes (rep4 a) (rep4 b) = rep4 (xorBytes a b) := by
  simp only [rep4, xorBytes]
  rw [List.zipWith_append (by simp [h]), List.zipWith_append (by simp [h]),
    List.zipWith_append h]

/-- The schedule's temporary: `AESE` of the rotated word, XORed with the round constant. -/
theorem L16_temp (x : BitVec 128) (d : Word) (hd : d.length = 4) (hx : L16 x = rep4 d) (j : Nat)
    (h1 : 1 ≤ j) (h2 : j ≤ 10) :
    L16 (evalAesOp .AESE x 0#128 ^^^ rep (rcv j)) = rep4 (xorBytes (subWord d) (rcon j)) := by
  rw [L16_xor, L16_aese_rep x d hd hx, L16_rep, rep4_xor _ _ (by simp [subWord, hd]),
    rcon_eq j h1 h2]
  rfl

theorem xorBytes_length4 (a b : Word) (ha : a.length = 4) (hb : b.length = 4) :
    (xorBytes a b).length = 4 := by simp [xorBytes, ha, hb]

/-- Four new words from four old ones and the temporary `t`. -/
theorem blk_step (key : List (BitVec 8)) (hk : KeyLenOk key.length) (nk j : Nat)
    (hnk : nk = key.length / 4) (v t : BitVec 128) (u : Word) (i : Nat)
    (hv : L16 v = blk key i) (hi : i + nk + 4 ≤ 4 * (key.length / 4 + 6) + 4)
    (hu : u.length = 4) (ht : L16 t = rep4 u)
    (h0 : u = temp nk (i + nk) (W key (i + nk - 1)))
    (h1 : (i + nk + 1) % nk ≠ 0) (h2 : (i + nk + 2) % nk ≠ 0) (h3 : (i + nk + 3) % nk ≠ 0)
    (g1 : ¬ (6 < nk ∧ (i + nk + 1) % nk = 4)) (g2 : ¬ (6 < nk ∧ (i + nk + 2) % nk = 4))
    (g3 : ¬ (6 < nk ∧ (i + nk + 3) % nk = 4)) (_hj : j = 0) :
    L16 (stepW v t) = blk key (i + nk) := by
  have hnk4 : 4 ≤ nk := by rcases hk with h | h | h <;> omega
  have l : ∀ m, m < i + nk + 4 → (W key m).length = 4 := fun m hm => W_length key hk m (by omega)
  rw [L16_stepW v t (W key i) (W key (i+1)) (W key (i+2)) (W key (i+3)) u (l _ (by omega))
    (l _ (by omega)) (l _ (by omega)) (l _ (by omega)) hu hv ht]
  have r : ∀ m, nk ≤ m → W key m = xorBytes (W key (m - nk)) (temp nk m (W key (m - 1))) := by
    intro m hm; rw [hnk] at hm ⊢; exact W_rec key m (by omega) hm
  have e0 : W key (i + nk) = xorBytes (W key i) u := by
    rw [r _ (by omega), show i + nk - nk = i by omega, h0]
  have step : ∀ s, 1 ≤ s → (i + nk + s) % nk ≠ 0 → ¬ (6 < nk ∧ (i + nk + s) % nk = 4) →
      W key (i + nk + s) = xorBytes (W key (i + s)) (W key (i + nk + s - 1)) := by
    intro s hs a b
    rw [r _ (by omega), show i + nk + s - nk = i + s by omega, temp, if_neg a, if_neg b]
  have e1 := step 1 (by omega) h1 g1
  have e2 := step 2 (by omega) h2 g2
  have e3 := step 3 (by omega) h3 g3
  rw [show i + nk + 1 - 1 = i + nk by omega, e0] at e1
  rw [show i + nk + 2 - 1 = i + nk + 1 by omega, e1] at e2
  rw [show i + nk + 3 - 1 = i + nk + 2 by omega, e2] at e3
  unfold blk
  rw [e0, e1, e2, e3]

/-- AES-128: one step. -/
theorem step128 (key : List (BitVec 8)) (hk : key.length = 16) (i : Nat) (hi : i < 10)
    (v : BitVec 128) (hv : L16 v = blk key (4 * i)) :
    L16 (stepW v (evalAesOp .AESE (tbl1 v M1) 0#128 ^^^ rep (rcv (i + 1)))) = blk key (4 * (i + 1)) := by
  have hk' : KeyLenOk key.length := Or.inl hk
  have l : ∀ m, m < 44 → (W key m).length = 4 := fun m hm => W_length key hk' m (by omega)
  have ht := L16_temp (tbl1 v M1) (rotWord (W key (4 * i + 3)))
    (rotWord_length _ (l _ (by omega)))
    (L16_tbl_M1 v _ _ _ _ (l _ (by omega)) (l _ (by omega)) (l _ (by omega)) (l _ (by omega)) hv)
    (i + 1) (by omega) (by omega)
  rw [show 4 * (i + 1) = 4 * i + 4 by omega]
  refine blk_step key hk' 4 0 (by omega) v _ _ (4 * i) hv (by omega)
    (xorBytes_length4 _ _ (subWord_length _ (rotWord_length _ (l _ (by omega)))) rfl) ht ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  rw [temp, if_pos (by omega), show (4 * i + 4) / 4 = i + 1 by omega,
    show 4 * i + 4 - 1 = 4 * i + 3 by omega]

/-- The new second half in the AES-192 loop. -/
def next4 (w p t : BitVec 128) : BitVec 128 :=
  xw w ^^^ (rep (p.extractLsb' 96 32) ^^^ w) ^^^ t

theorem L16_next4 (w p t : BitVec 128) (e f : Word) (rest : List (BitVec 8)) (d u : Word)
    (he : e.length = 4) (hf : f.length = 4) (hr : rest.length = 8) (hd : d.length = 4)
    (hu : u.length = 4) (hw : L16 w = e ++ f ++ rest)
    (hp : L16 (rep (p.extractLsb' 96 32)) = rep4 (xorBytes d u)) (ht : L16 t = rep4 u) :
    (L16 (next4 w p t)).take 8 = xorBytes e d ++ xorBytes f (xorBytes e d) := by
  obtain ⟨e0, e1, e2, e3, rfl⟩ := len4 he
  obtain ⟨f0, f1, f2, f3, rfl⟩ := len4 hf
  obtain ⟨d0, d1, d2, d3, rfl⟩ := len4 hd
  obtain ⟨u0, u1, u2, u3, rfl⟩ := len4 hu
  match rest, hr with
  | [q0, q1, q2, q3, q4, q5, q6, q7], _ =>
    unfold next4
    rw [L16_xor, L16_xor, L16_xor, L16_xw, hp, ht, hw]
    simp only [rep4, xorBytes, List.cons_append, List.nil_append, List.take_succ_cons,
      List.take_zero, List.zipWith_cons_cons, List.zipWith_nil_right, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro k _; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero])
    · cases e0.getLsbD k <;> cases d0.getLsbD k <;> cases u0.getLsbD k <;> simp
    · cases e1.getLsbD k <;> cases d1.getLsbD k <;> cases u1.getLsbD k <;> simp
    · cases e2.getLsbD k <;> cases d2.getLsbD k <;> cases u2.getLsbD k <;> simp
    · cases e3.getLsbD k <;> cases d3.getLsbD k <;> cases u3.getLsbD k <;> simp
    · cases e0.getLsbD k <;> cases f0.getLsbD k <;> cases d0.getLsbD k <;> cases u0.getLsbD k <;> simp
    · cases e1.getLsbD k <;> cases f1.getLsbD k <;> cases d1.getLsbD k <;> cases u1.getLsbD k <;> simp
    · cases e2.getLsbD k <;> cases f2.getLsbD k <;> cases d2.getLsbD k <;> cases u2.getLsbD k <;> simp
    · cases e3.getLsbD k <;> cases f3.getLsbD k <;> cases d3.getLsbD k <;> cases u3.getLsbD k <;> simp

/-- AES-192: one step, six words. -/
theorem step192 (key : List (BitVec 8)) (hk : key.length = 24) (i : Nat) (hi : i < 8)
    (v w : BitVec 128) (hv : L16 v = blk key (6 * i)) (rest : List (BitVec 8))
    (hrest : rest.length = 8)
    (hw : L16 w = W key (6 * i + 4) ++ W key (6 * i + 5) ++ rest) :
    L16 (stepW v (evalAesOp .AESE (tbl1 w M2) 0#128 ^^^ rep (rcv (i + 1)))) = blk key (6 * (i + 1)) ∧
    (i + 1 < 8 →
      (L16 (next4 w (stepW v 0#128) (evalAesOp .AESE (tbl1 w M2) 0#128 ^^^ rep (rcv (i + 1))))).take 8 =
        W key (6 * (i + 1) + 4) ++ W key (6 * (i + 1) + 5)) := by
  have hk' : KeyLenOk key.length := Or.inr (Or.inl hk)
  have l : ∀ m, m < 52 → (W key m).length = 4 := fun m hm => W_length key hk' m (by omega)
  have l5 := l (6 * i + 5) (by omega)
  have ht := L16_temp (tbl1 w M2) (rotWord (W key (6 * i + 5)))
    (rotWord_length _ l5) (L16_tbl_M2 w _ _ _ (l _ (by omega)) l5 hw) (i + 1) (by omega) (by omega)
  have hu : (xorBytes (subWord (rotWord (W key (6 * i + 5)))) (rcon (i + 1))).length = 4 :=
    xorBytes_length4 _ _ (subWord_length _ (rotWord_length _ l5)) rfl
  have hT : xorBytes (subWord (rotWord (W key (6 * i + 5)))) (rcon (i + 1)) =
      temp 6 (6 * i + 6) (W key (6 * i + 6 - 1)) := by
    rw [temp, if_pos (by omega), show (6 * i + 6) / 6 = i + 1 by omega,
      show 6 * i + 6 - 1 = 6 * i + 5 by omega]
  have A : L16 (stepW v (evalAesOp .AESE (tbl1 w M2) 0#128 ^^^ rep (rcv (i + 1)))) =
      blk key (6 * (i + 1)) := by
    rw [show 6 * (i + 1) = 6 * i + 6 by omega]
    exact blk_step key hk' 6 0 (by omega) v _ _ (6 * i) hv (by omega) hu ht hT
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  refine ⟨A, fun hi' => ?_⟩
  generalize evalAesOp .AESE (tbl1 w M2) 0#128 ^^^ rep (rcv (i + 1)) = t at ht A ⊢
  generalize hU : xorBytes (subWord (rotWord (W key (6 * i + 5)))) (rcon (i + 1)) = u at ht hu hT
  have l6 : ∀ s, s < 4 → (W key (6 * i + 6 + s)).length = 4 := fun s hs => l _ (by omega)
  -- the last word of the prefix XOR
  have hp : L16 (rep ((stepW v 0#128).extractLsb' 96 32)) =
      rep4 (xorBytes (W key (6 * i + 9)) u) := by
    have z : L16 (0#128) = rep4 [0, 0, 0, 0] := by decide +kernel
    have h := L16_stepW v 0#128 (W key (6 * i)) (W key (6 * i + 1)) (W key (6 * i + 2))
      (W key (6 * i + 3)) [0, 0, 0, 0] (l _ (by omega)) (l _ (by omega)) (l _ (by omega))
      (l _ (by omega)) rfl hv z
    have h' := L16_stepW v t (W key (6 * i)) (W key (6 * i + 1)) (W key (6 * i + 2))
      (W key (6 * i + 3)) u (l _ (by omega)) (l _ (by omega)) (l _ (by omega))
      (l _ (by omega)) hu hv ht
    rw [A] at h'
    have d4 : W key (6 * (i + 1) + 3) = xorBytes (W key (6 * i + 3))
        (xorBytes (W key (6 * i + 2)) (xorBytes (W key (6 * i + 1)) (xorBytes (W key (6 * i)) u))) := by
      unfold blk at h'
      have len : ∀ s, s < 3 → (W key (6 * (i + 1) + s)).length = 4 := fun s hs => l _ (by omega)
      have a0 := l (6 * i) (by omega)
      have a1 := l (6 * i + 1) (by omega)
      have a2 := l (6 * i + 2) (by omega)
      have x0 := xorBytes_length4 _ _ a0 hu
      have x1 := xorBytes_length4 _ _ a1 x0
      have x2 := xorBytes_length4 _ _ a2 x1
      have := (List.append_inj h' (by
        simp only [List.length_append, show (W key (6 * (i + 1))).length = 4 from len 0 (by omega),
          len 1 (by omega), len 2 (by omega), x0, x1, x2])).2
      exact this
    have e9 : 6 * (i + 1) + 3 = 6 * i + 9 := by omega
    rw [e9] at d4
    have hd := L16_word3 (stepW v 0#128) _ _ _ _ (xorBytes_length4 _ _ (l _ (by omega)) rfl)
      (xorBytes_length4 _ _ (l _ (by omega)) (xorBytes_length4 _ _ (l _ (by omega)) rfl))
      (xorBytes_length4 _ _ (l _ (by omega)) (xorBytes_length4 _ _ (l _ (by omega))
        (xorBytes_length4 _ _ (l _ (by omega)) rfl)))
      (xorBytes_length4 _ _ (l _ (by omega)) (xorBytes_length4 _ _ (l _ (by omega))
        (xorBytes_length4 _ _ (l _ (by omega)) (xorBytes_length4 _ _ (l _ (by omega)) rfl)))) h
    rw [hd, d4]
    congr 1
    obtain ⟨a0, a1, a2, a3, ea⟩ := len4 (l (6 * i) (by omega))
    obtain ⟨b0, b1, b2, b3, eb⟩ := len4 (l (6 * i + 1) (by omega))
    obtain ⟨c0, c1, c2, c3, ec⟩ := len4 (l (6 * i + 2) (by omega))
    obtain ⟨d0, d1, d2, d3, ed⟩ := len4 (l (6 * i + 3) (by omega))
    obtain ⟨u0, u1, u2, u3, eu⟩ := len4 hu
    rw [ea, eb, ec, ed, eu]
    simp only [xorBytes, List.zipWith_cons_cons, List.zipWith_nil_right, BitVec.xor_zero,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro k _; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero])
    · cases a0.getLsbD k <;> cases b0.getLsbD k <;> cases c0.getLsbD k <;> cases d0.getLsbD k <;>
        cases u0.getLsbD k <;> simp
    · cases a1.getLsbD k <;> cases b1.getLsbD k <;> cases c1.getLsbD k <;> cases d1.getLsbD k <;>
        cases u1.getLsbD k <;> simp
    · cases a2.getLsbD k <;> cases b2.getLsbD k <;> cases c2.getLsbD k <;> cases d2.getLsbD k <;>
        cases u2.getLsbD k <;> simp
    · cases a3.getLsbD k <;> cases b3.getLsbD k <;> cases c3.getLsbD k <;> cases d3.getLsbD k <;>
        cases u3.getLsbD k <;> simp
  have r : ∀ m, 6 ≤ m → m < 52 → W key m = xorBytes (W key (m - 6)) (temp 6 m (W key (m - 1))) := by
    intro m h1 _
    have := W_rec key m (by omega) (by omega)
    rwa [show key.length / 4 = 6 by omega] at this
  have e10 : W key (6 * (i + 1) + 4) = xorBytes (W key (6 * i + 4)) (W key (6 * i + 9)) := by
    rw [r _ (by omega) (by omega), show 6 * (i + 1) + 4 - 6 = 6 * i + 4 by omega, temp,
      if_neg (by omega), if_neg (by omega), show 6 * (i + 1) + 4 - 1 = 6 * i + 9 by omega]
  have e11 : W key (6 * (i + 1) + 5) = xorBytes (W key (6 * i + 5)) (W key (6 * (i + 1) + 4)) := by
    rw [r _ (by omega) (by omega), show 6 * (i + 1) + 5 - 6 = 6 * i + 5 by omega, temp,
      if_neg (by omega), if_neg (by omega),
      show 6 * (i + 1) + 5 - 1 = 6 * (i + 1) + 4 by omega]
  rw [e11, e10]
  exact L16_next4 w _ t _ _ rest _ u (l _ (by omega)) l5 hrest (l _ (by omega)) hu hw hp ht

/-- AES-256, first half: words `8i+8 … 8i+11`. -/
theorem step256a (key : List (BitVec 8)) (hk : key.length = 32) (i : Nat) (hi : i < 7)
    (v w : BitVec 128) (hv : L16 v = blk key (8 * i)) (hw : L16 w = blk key (8 * i + 4)) :
    L16 (stepW v (evalAesOp .AESE (tbl1 w M1) 0#128 ^^^ rep (rcv (i + 1)))) =
      blk key (8 * (i + 1)) := by
  have hk' : KeyLenOk key.length := Or.inr (Or.inr hk)
  have l : ∀ m, m < 60 → (W key m).length = 4 := fun m hm => W_length key hk' m (by omega)
  have l7 := l (8 * i + 7) (by omega)
  have ht := L16_temp (tbl1 w M1) (rotWord (W key (8 * i + 7))) (rotWord_length _ l7)
    (L16_tbl_M1 w (W key (8 * i + 4)) (W key (8 * i + 5)) (W key (8 * i + 6)) _
      (l (8 * i + 4) (by omega)) (l (8 * i + 5) (by omega)) (l (8 * i + 6) (by omega)) l7
      (by rw [hw]; rfl))
    (i + 1) (by omega) (by omega)
  rw [show 8 * (i + 1) = 8 * i + 8 by omega]
  refine blk_step key hk' 8 0 (by omega) v _ _ (8 * i) hv (by omega)
    (xorBytes_length4 _ _ (subWord_length _ (rotWord_length _ l7)) rfl) ht ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  rw [temp, if_pos (by omega), show (8 * i + 8) / 8 = i + 1 by omega,
    show 8 * i + 8 - 1 = 8 * i + 7 by omega]

/-- AES-256, second half: words `8i+12 … 8i+15`. -/
theorem step256b (key : List (BitVec 8)) (hk : key.length = 32) (i : Nat) (hi : i < 6)
    (v w : BitVec 128) (hv : L16 v = blk key (8 * (i + 1))) (hw : L16 w = blk key (8 * i + 4)) :
    L16 (stepW w (evalAesOp .AESE (rep (v.extractLsb' 96 32)) 0#128)) =
      blk key (8 * (i + 1) + 4) := by
  have hk' : KeyLenOk key.length := Or.inr (Or.inr hk)
  have l : ∀ m, m < 60 → (W key m).length = 4 := fun m hm => W_length key hk' m (by omega)
  have l11 := l (8 * i + 11) (by omega)
  have hv' : L16 v = W key (8 * i + 8) ++ W key (8 * i + 9) ++ W key (8 * i + 10) ++
      W key (8 * i + 11) := by rw [hv, show 8 * (i + 1) = 8 * i + 8 by omega]; rfl
  have hr := L16_word3 v _ _ _ _ (l _ (by omega)) (l _ (by omega)) (l _ (by omega)) l11 hv'
  have ht := L16_aese_rep _ _ l11 hr
  rw [show 8 * (i + 1) + 4 = 8 * i + 4 + 8 by omega]
  refine blk_step key hk' 8 0 (by omega) w _ _ (8 * i + 4) hw (by omega)
    (subWord_length _ l11) ht ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  rw [temp, if_neg (by omega), if_pos (by omega), show 8 * i + 4 + 8 - 1 = 8 * i + 11 by omega]

end AesGcmCtAes.SetKey
end

section
/-! Code slice and fetch lemmas of `aes_v8_set_encrypt_key` (generated). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

def words : List (BitVec 32) := [
0xd503245f#32,
  0xa9bf7bfd#32,
  0x910003fd#32,
  0x92800003#32,
  0xf100001f#32,
  0x54000fc0#32,
  0xf100005f#32,
  0x54000f80#32,
  0x92800023#32,
  0x7102003f#32,
  0x54000f2b#32,
  0x7104003f#32,
  0x54000eec#32,
  0x7200143f#32,
  0x54000ea1#32,
  0x90000003#32,
  0x91000063#32,
  0x7103003f#32,
  0x6e201c00#32,
  0x4cdf7003#32,
  0x52800101#32,
  0x4cdfa861#32,
  0x540000cb#32,
  0x54000620#32,
  0x1400004c#32,
  0xd503201f#32,
  0xd503201f#32,
  0xd503201f#32,
  0x4e020066#32,
  0x6e036005#32,
  0x4c9f7843#32,
  0x4e284806#32,
  0x71000421#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e211cc6#32,
  0x6e251c63#32,
  0x4f095421#32,
  0x6e261c63#32,
  0x54fffe61#32,
  0x4c407861#32,
  0x4e020066#32,
  0x6e036005#32,
  0x4c9f7843#32,
  0x4e284806#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e211cc6#32,
  0x6e251c63#32,
  0x4f095421#32,
  0x6e261c63#32,
  0x4e020066#32,
  0x6e036005#32,
  0x4c9f7843#32,
  0x4e284806#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e211cc6#32,
  0x6e251c63#32,
  0x6e261c63#32,
  0x4c007843#32,
  0x91014042#32,
  0x5280014c#32,
  0x1400003c#32,
  0xd503201f#32,
  0xd503201f#32,
  0x0cdf7004#32,
  0x4f00e506#32,
  0x4c9f7843#32,
  0x6e268442#32,
  0x4e020086#32,
  0x6e036005#32,
  0x0c9f7044#32,
  0x4e284806#32,
  0x71000421#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e251c63#32,
  0x4e1c0465#32,
  0x6e241ca5#32,
  0x6e211cc6#32,
  0x6e046004#32,
  0x4f095421#32,
  0x6e251c84#32,
  0x6e261c63#32,
  0x6e261c84#32,
  0x4c9f7843#32,
  0x54fffda1#32,
  0x5280018c#32,
  0x91008042#32,
  0x1400001f#32,
  0xd503201f#32,
  0x4c407004#32,
  0x528000e1#32,
  0x528001cc#32,
  0x4c9f7843#32,
  0x4e020086#32,
  0x6e036005#32,
  0x4c9f7844#32,
  0x4e284806#32,
  0x71000421#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e251c63#32,
  0x6e056005#32,
  0x6e211cc6#32,
  0x6e251c63#32,
  0x4f095421#32,
  0x6e261c63#32,
  0x4c9f7843#32,
  0x54000160#32,
  0x4e1c0466#32,
  0x6e046005#32,
  0x4e284806#32,
  0x6e251c84#32,
  0x6e056005#32,
  0x6e251c84#32,
  0x6e056005#32,
  0x6e251c84#32,
  0x6e261c84#32,
  0x17ffffe8#32,
  0xb900004c#32,
  0xd2800003#32,
  0xaa0303e0#32,
  0xf84107fd#32,
  0xd65f03c0#32]

theorem sl : Slice 0 words := by
  unfold Slice words; decide +kernel

theorem nr0 : (opensslDebianAesGcmCtText.relocs.all fun r => decide (r.off < 0 ∨ 0 + 60 ≤ r.off)) = true := by
  unfold opensslDebianAesGcmCtText; decide +kernel

theorem nr1 : (opensslDebianAesGcmCtText.relocs.all fun r => decide (r.off < 68 ∨ 68 + 468 ≤ r.off)) = true := by
  unfold opensslDebianAesGcmCtText; decide +kernel

theorem f0 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0) = some (Arm64.Instr.hint 0x22#7) :=
  fetch_slice hP hCL sl 0 0 (w := 0xd503245f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f4 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4) = some (Arm64.Instr.stp   (Arm64.RegWidth.W64)   (Arm64.Reg.gpr 0x1d#5)   (Arm64.Reg.gpr 0x1e#5)   (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xfffffffffffffff0#64)) :=
  fetch_slice hP hCL sl 1 4 (w := 0xa9bf7bfd#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f8 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 8) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) :=
  fetch_slice hP hCL sl 2 8 (w := 0x910003fd#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f12 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 12) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVN) (Arm64.Reg.gpr 0x03#5) 0x0000#16 0) :=
  fetch_slice hP hCL sl 3 12 (w := 0x92800003#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f16 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 16) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) 0x000#12 false) :=
  fetch_slice hP hCL sl 4 16 (w := 0xf100001f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f20 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 20) = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000001f8#64) :=
  fetch_slice hP hCL sl 5 20 (w := 0x54000fc0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f24 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 24) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x000#12 false) :=
  fetch_slice hP hCL sl 6 24 (w := 0xf100005f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f28 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 28) = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000001f0#64) :=
  fetch_slice hP hCL sl 7 28 (w := 0x54000f80#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f32 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 32) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVN) (Arm64.Reg.gpr 0x03#5) 0x0001#16 0) :=
  fetch_slice hP hCL sl 8 32 (w := 0x92800023#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f36 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 36) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) :=
  fetch_slice hP hCL sl 9 36 (w := 0x7102003f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f40 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 40) = some (Arm64.Instr.bCond (Arm64.CondCode.LT) 0x00000000000001e4#64) :=
  fetch_slice hP hCL sl 10 40 (w := 0x54000f2b#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f44 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 44) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x100#12 false) :=
  fetch_slice hP hCL sl 11 44 (w := 0x7104003f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f48 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 48) = some (Arm64.Instr.bCond (Arm64.CondCode.GT) 0x00000000000001dc#64) :=
  fetch_slice hP hCL sl 12 48 (w := 0x54000eec#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f52 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 52) = some (Arm64.Instr.logicalImm   (Arm64.RegWidth.W32)   (Arm64.LogicalOp.ANDS)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x01#5)   0x0000003f0000003f#64) :=
  fetch_slice hP hCL sl 13 52 (w := 0x7200143f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f56 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 56) = some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x00000000000001d4#64) :=
  fetch_slice hP hCL sl 14 56 (w := 0x54000ea1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr0 (by omega) (by omega)) (by rfl)

theorem f68 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 68) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x0c0#12 false) :=
  fetch_slice hP hCL sl 17 68 (w := 0x7103003f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f72 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 72) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 18 72 (w := 0x6e201c00#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f76 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 76) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 19 76 (w := 0x4cdf7003#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f80 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 80) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0008#16 0) :=
  fetch_slice hP hCL sl 20 80 (w := 0x52800101#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f84 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 84) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 2 (Arm64.Reg.gpr 0x03#5) true 0x1f#5 0x01#5) :=
  fetch_slice hP hCL sl 21 84 (w := 0x4cdfa861#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f88 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 88) = some (Arm64.Instr.bCond (Arm64.CondCode.LT) 0x0000000000000018#64) :=
  fetch_slice hP hCL sl 22 88 (w := 0x540000cb#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f92 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 92) = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000000c4#64) :=
  fetch_slice hP hCL sl 23 92 (w := 0x54000620#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f96 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 96) = some (Arm64.Instr.b 0x0000000000000130#64) :=
  fetch_slice hP hCL sl 24 96 (w := 0x1400004c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f112 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 112) = some (Arm64.Instr.simdTbl true 0x02#5 0x0#2 false 0x03#5 0x06#5) :=
  fetch_slice hP hCL sl 28 112 (w := 0x4e020066#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f116 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 116) = some (Arm64.Instr.simdExt true 0x03#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 29 116 (w := 0x6e036005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f120 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 120) = some (Arm64.Instr.simdLdSt1Multi false true 0x2#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 30 120 (w := 0x4c9f7843#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f124 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 124) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x00#5) :=
  fetch_slice hP hCL sl 31 124 (w := 0x4e284806#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f128 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 128) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.SUBS)   (Arm64.Reg.gpr 0x01#5)   (Arm64.Reg.gpr 0x01#5)   0x001#12   false) :=
  fetch_slice hP hCL sl 32 128 (w := 0x71000421#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f132 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 132) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 33 132 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f136 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 136) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 34 136 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f140 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 140) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 35 140 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f144 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 144) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 36 144 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f148 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 148) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl 37 148 (w := 0x6e211cc6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f152 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 152) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 38 152 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f156 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 156) = some (Arm64.Instr.simdImmShift true false 0x1#4 0x1#3 0x0a#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 39 156 (w := 0x4f095421#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f160 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 160) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 40 160 (w := 0x6e261c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f164 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 164) = some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffcc#64) :=
  fetch_slice hP hCL sl 41 164 (w := 0x54fffe61#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f168 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 168) = some (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl 42 168 (w := 0x4c407861#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f172 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 172) = some (Arm64.Instr.simdTbl true 0x02#5 0x0#2 false 0x03#5 0x06#5) :=
  fetch_slice hP hCL sl 43 172 (w := 0x4e020066#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f176 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 176) = some (Arm64.Instr.simdExt true 0x03#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 44 176 (w := 0x6e036005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f180 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 180) = some (Arm64.Instr.simdLdSt1Multi false true 0x2#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 45 180 (w := 0x4c9f7843#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f184 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 184) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x00#5) :=
  fetch_slice hP hCL sl 46 184 (w := 0x4e284806#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f188 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 188) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 47 188 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f192 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 192) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 48 192 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f196 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 196) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 49 196 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f200 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 200) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 50 200 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f204 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 204) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl 51 204 (w := 0x6e211cc6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f208 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 208) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 52 208 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f212 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 212) = some (Arm64.Instr.simdImmShift true false 0x1#4 0x1#3 0x0a#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 53 212 (w := 0x4f095421#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f216 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 216) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 54 216 (w := 0x6e261c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f220 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 220) = some (Arm64.Instr.simdTbl true 0x02#5 0x0#2 false 0x03#5 0x06#5) :=
  fetch_slice hP hCL sl 55 220 (w := 0x4e020066#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f224 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 224) = some (Arm64.Instr.simdExt true 0x03#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 56 224 (w := 0x6e036005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f228 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 228) = some (Arm64.Instr.simdLdSt1Multi false true 0x2#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 57 228 (w := 0x4c9f7843#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f232 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 232) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x00#5) :=
  fetch_slice hP hCL sl 58 232 (w := 0x4e284806#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f236 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 236) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 59 236 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f240 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 240) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 60 240 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f244 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 244) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 61 244 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f248 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 248) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 62 248 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f252 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 252) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl 63 252 (w := 0x6e211cc6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f256 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 256) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 64 256 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f260 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 260) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 65 260 (w := 0x6e261c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f264 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 264) = some (Arm64.Instr.simdLdSt1Multi false true 0x2#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x03#5) :=
  fetch_slice hP hCL sl 66 264 (w := 0x4c007843#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f268 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 268) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x02#5)   (Arm64.Reg.gpr 0x02#5)   0x050#12   false) :=
  fetch_slice hP hCL sl 67 268 (w := 0x91014042#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f272 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 272) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x000a#16 0) :=
  fetch_slice hP hCL sl 68 272 (w := 0x5280014c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f276 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 276) = some (Arm64.Instr.b 0x00000000000000f0#64) :=
  fetch_slice hP hCL sl 69 276 (w := 0x1400003c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f288 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 288) = some (Arm64.Instr.simdLdSt1Multi true false 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) :=
  fetch_slice hP hCL sl 72 288 (w := 0x0cdf7004#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f292 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 292) = some (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x08#5 0x06#5) :=
  fetch_slice hP hCL sl 73 292 (w := 0x4f00e506#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f296 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 296) = some (Arm64.Instr.simdLdSt1Multi false true 0x2#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 74 296 (w := 0x4c9f7843#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f300 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 300) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x10#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl 75 300 (w := 0x6e268442#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f304 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 304) = some (Arm64.Instr.simdTbl true 0x02#5 0x0#2 false 0x04#5 0x06#5) :=
  fetch_slice hP hCL sl 76 304 (w := 0x4e020086#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f308 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 308) = some (Arm64.Instr.simdExt true 0x03#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 77 308 (w := 0x6e036005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f312 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 312) = some (Arm64.Instr.simdLdSt1Multi false false 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x04#5) :=
  fetch_slice hP hCL sl 78 312 (w := 0x0c9f7044#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f316 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 316) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x00#5) :=
  fetch_slice hP hCL sl 79 316 (w := 0x4e284806#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f320 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 320) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.SUBS)   (Arm64.Reg.gpr 0x01#5)   (Arm64.Reg.gpr 0x01#5)   0x001#12   false) :=
  fetch_slice hP hCL sl 80 320 (w := 0x71000421#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f324 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 324) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 81 324 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f328 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 328) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 82 328 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f332 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 332) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 83 332 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f336 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 336) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 84 336 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f340 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 340) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 85 340 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f344 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 344) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x0#4 0x03#5 0x05#5) :=
  fetch_slice hP hCL sl 86 344 (w := 0x4e1c0465#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f348 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 348) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl 87 348 (w := 0x6e241ca5#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f352 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 352) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl 88 352 (w := 0x6e211cc6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f356 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 356) = some (Arm64.Instr.simdExt true 0x04#5 0xc#4 0x00#5 0x04#5) :=
  fetch_slice hP hCL sl 89 356 (w := 0x6e046004#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f360 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 360) = some (Arm64.Instr.simdImmShift true false 0x1#4 0x1#3 0x0a#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 90 360 (w := 0x4f095421#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f364 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 364) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 91 364 (w := 0x6e251c84#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f368 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 368) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 92 368 (w := 0x6e261c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f372 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 372) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 93 372 (w := 0x6e261c84#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f376 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 376) = some (Arm64.Instr.simdLdSt1Multi false true 0x2#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 94 376 (w := 0x4c9f7843#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f380 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 380) = some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffb4#64) :=
  fetch_slice hP hCL sl 95 380 (w := 0x54fffda1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f384 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 384) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x000c#16 0) :=
  fetch_slice hP hCL sl 96 384 (w := 0x5280018c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f388 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 388) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W64)   (Arm64.AddSubOp.ADD)   (Arm64.Reg.gpr 0x02#5)   (Arm64.Reg.gpr 0x02#5)   0x020#12   false) :=
  fetch_slice hP hCL sl 97 388 (w := 0x91008042#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f392 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 392) = some (Arm64.Instr.b 0x000000000000007c#64) :=
  fetch_slice hP hCL sl 98 392 (w := 0x1400001f#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f400 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 400) = some (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x04#5) :=
  fetch_slice hP hCL sl 100 400 (w := 0x4c407004#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f404 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 404) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0007#16 0) :=
  fetch_slice hP hCL sl 101 404 (w := 0x528000e1#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f408 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 408) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x000e#16 0) :=
  fetch_slice hP hCL sl 102 408 (w := 0x528001cc#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f412 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 412) = some (Arm64.Instr.simdLdSt1Multi false true 0x2#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 103 412 (w := 0x4c9f7843#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f416 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 416) = some (Arm64.Instr.simdTbl true 0x02#5 0x0#2 false 0x04#5 0x06#5) :=
  fetch_slice hP hCL sl 104 416 (w := 0x4e020086#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f420 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 420) = some (Arm64.Instr.simdExt true 0x03#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 105 420 (w := 0x6e036005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f424 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 424) = some (Arm64.Instr.simdLdSt1Multi false true 0x2#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x04#5) :=
  fetch_slice hP hCL sl 106 424 (w := 0x4c9f7844#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f428 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 428) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x00#5) :=
  fetch_slice hP hCL sl 107 428 (w := 0x4e284806#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f432 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 432) = some (Arm64.Instr.addSubImm   (Arm64.RegWidth.W32)   (Arm64.AddSubOp.SUBS)   (Arm64.Reg.gpr 0x01#5)   (Arm64.Reg.gpr 0x01#5)   0x001#12   false) :=
  fetch_slice hP hCL sl 108 432 (w := 0x71000421#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f436 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 436) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 109 436 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f440 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 440) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 110 440 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f444 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 444) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 111 444 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f448 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 448) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 112 448 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f452 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 452) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl 113 452 (w := 0x6e211cc6#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f456 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 456) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 114 456 (w := 0x6e251c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f460 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 460) = some (Arm64.Instr.simdImmShift true false 0x1#4 0x1#3 0x0a#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 115 460 (w := 0x4f095421#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f464 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 464) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl 116 464 (w := 0x6e261c63#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f468 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 468) = some (Arm64.Instr.simdLdSt1Multi false true 0x2#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x03#5) :=
  fetch_slice hP hCL sl 117 468 (w := 0x4c9f7843#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f472 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 472) = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000002c#64) :=
  fetch_slice hP hCL sl 118 472 (w := 0x54000160#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f476 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 476) = some (Arm64.Instr.simdInsDup true false 0x1c#5 0x0#4 0x03#5 0x06#5) :=
  fetch_slice hP hCL sl 119 476 (w := 0x4e1c0466#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f480 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 480) = some (Arm64.Instr.simdExt true 0x04#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 120 480 (w := 0x6e046005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f484 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 484) = some (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x00#5) :=
  fetch_slice hP hCL sl 121 484 (w := 0x4e284806#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f488 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 488) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 122 488 (w := 0x6e251c84#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f492 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 492) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 123 492 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f496 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 496) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 124 496 (w := 0x6e251c84#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f500 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 500) = some (Arm64.Instr.simdExt true 0x05#5 0xc#4 0x00#5 0x05#5) :=
  fetch_slice hP hCL sl 125 500 (w := 0x6e056005#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f504 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 504) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 126 504 (w := 0x6e251c84#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f508 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 508) = some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl 127 508 (w := 0x6e261c84#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f512 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 512) = some (Arm64.Instr.b 0xffffffffffffffa0#64) :=
  fetch_slice hP hCL sl 128 512 (w := 0x17ffffe8#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f516 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 516) = some (Arm64.Instr.str   (Arm64.MemWidth.W32)   (Arm64.Reg.gpr 0x0c#5)   (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) :=
  fetch_slice hP hCL sl 129 516 (w := 0xb900004c#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f520 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 520) = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0000#16 0) :=
  fetch_slice hP hCL sl 130 520 (w := 0xd2800003#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f524 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 524) = some (Arm64.Instr.logicalShift   (Arm64.RegWidth.W64)   (Arm64.LogicalOp.ORR)   (Arm64.Reg.gpr 0x00#5)   (Arm64.Reg.xzr)   (Arm64.Reg.gpr 0x03#5)   (Arm64.ShiftType.LSL)   0) :=
  fetch_slice hP hCL sl 131 524 (w := 0xaa0303e0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f528 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 528) = some (Arm64.Instr.ldr   (Arm64.RegWidth.W64)   (Arm64.MemWidth.X64)   false   (Arm64.Reg.gpr 0x1d#5)   (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fetch_slice hP hCL sl 132 528 (w := 0xf84107fd#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

theorem f532 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 532) = some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fetch_slice hP hCL sl 133 532 (w := 0xd65f03c0#32) (by unfold words; rfl) (by omega)
    (relocAt_none_of_range nr1 (by omega) (by omega)) (by rfl)

end AesGcmCtAes.SetKey
end

section
/-! # Memory invariant of the key schedule loops -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Fips197
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

abbrev data0 : List (BitVec 8) := opensslDebianAesGcmCtPlacedData0

/-- `Placeable`, wrapped so the kernel need not unfold the library to type a structure field. -/
def Plc (pl : Placement) : Prop := opensslDebianAesGcmCtLib.Placeable pl

/-- `CodeLoaded`, wrapped likewise. -/
def Loaded (pl : Placement) (ex : String → Option (State → State)) (m : Memory) : Prop :=
  (P pl ex).CodeLoaded m

/-- The fixed data of a run: addresses and the memory the function does not change. -/
structure Ctx where
  pl : Placement
  ex : String → Option (State → State)
  s0 : State
  hP : Plc pl
  hrun : s0.status = .Running
  /-- user key address, `AES_KEY` address, stack frame address, round constants -/
  U : BitVec 64
  K : BitVec 64
  F : BitVec 64
  D : BitVec 64
  ro : Bool
  uk : List (BitVec 8)
  Q : SepProp

def Ctx.Rest (c : Ctx) : SepProp := bytesIn c.ro c.U c.uk ∗ (c.D ↦ᵣ data0) ∗ c.Q

/-- Memory with `kb` at the key, `fr` in the frame. -/
def Ctx.Mem (c : Ctx) (m : Memory) (kb fr : List (BitVec 8)) : Prop :=
  m ⊨ (c.K ↦ₛ kb) ∗ (c.F ↦ₛ fr) ∗ c.Rest

theorem Ctx.readU {c : Ctx} {m : Memory} {kb fr : List (BitVec 8)} (h : c.Mem m kb fr) :
    Readable m c.U c.uk := by
  unfold Ctx.Mem Ctx.Rest at h
  exact readable_of_bytesIn (ro := c.ro) (F := (c.K ↦ₛ kb) ∗ (c.F ↦ₛ fr) ∗ (c.D ↦ᵣ data0) ∗ c.Q)
    (Satisfies.of_eq h (by ac_rfl))

theorem Ctx.readD {c : Ctx} {m : Memory} {kb fr : List (BitVec 8)} (h : c.Mem m kb fr) :
    Readable m c.D data0 := by
  unfold Ctx.Mem Ctx.Rest at h
  exact readable_of_ro (F := (c.K ↦ₛ kb) ∗ (c.F ↦ₛ fr) ∗ bytesIn c.ro c.U c.uk ∗ c.Q)
    (Satisfies.of_eq h (by ac_rfl))

theorem splice_take (kb new E : List (BitVec 8)) (off : Nat) (hoff : off + new.length ≤ kb.length)
    (hk : kb.take off = E.take off) (hn : new = (E.drop off).take new.length) :
    (splice kb off new).take (off + new.length) = E.take (off + new.length) := by
  have l1 : (kb.take off).length = off := by simp; omega
  unfold splice
  rw [List.take_left' (by rw [List.length_append, l1]), List.take_add, ← hn, hk]

/-- A 16-byte store of the schedule bytes at offset `off`. -/
theorem Ctx.store16 {c : Ctx} {m : Memory} {kb fr : List (BitVec 8)} (h : c.Mem m kb fr)
    (E : List (BitVec 8)) (off : Nat) (w : BitVec 128) (hkb : kb.length = 244) (hoff : off + 16 ≤ 244)
    (hk : kb.take off = E.take off) (hw : L16 w = (E.drop off).take 16) :
    m.canWrite (c.K + BitVec.ofNat 64 off) 16 = true ∧
    ∃ kb', c.Mem (m.write128 (c.K + BitVec.ofNat 64 off) w) kb' fr ∧ kb'.length = 244 ∧
      kb'.take (off + 16) = E.take (off + 16) := by
  have h' := sat_write128 (F := (c.F ↦ₛ fr) ∗ c.Rest) h off (by omega) w
  have l : (leBytes 16 w).length = 16 := leBytes_length _ _
  refine ⟨h'.1, _, h'.2, by rw [splice_length _ _ _ (by omega), hkb], ?_⟩
  have := splice_take kb (leBytes 16 w) E off (by omega) hk (by rw [l]; exact hw)
  rwa [l] at this

/-- An 8-byte store of the schedule bytes at offset `off`. -/
theorem Ctx.store8 {c : Ctx} {m : Memory} {kb fr : List (BitVec 8)} (h : c.Mem m kb fr)
    (E : List (BitVec 8)) (off : Nat) (w : BitVec 64) (hkb : kb.length = 244) (hoff : off + 8 ≤ 244)
    (hk : kb.take off = E.take off) (hw : unpack64 w = (E.drop off).take 8) :
    m.canWrite (c.K + BitVec.ofNat 64 off) 8 = true ∧
    ∃ kb', c.Mem (m.write64 (c.K + BitVec.ofNat 64 off) w) kb' fr ∧ kb'.length = 244 ∧
      kb'.take (off + 8) = E.take (off + 8) := by
  have h' := sat_write64' (F := (c.F ↦ₛ fr) ∗ c.Rest) h off (by omega) w
  have l : (unpack64 w).length = 8 := unpack64_length _
  refine ⟨h'.1, _, h'.2, by rw [splice_length _ _ _ (by omega), hkb], ?_⟩
  have := splice_take kb (unpack64 w) E off (by omega) hk (by rw [l]; exact hw)
  rwa [l] at this

/-- The 16 bytes read from inside readable bytes. -/
theorem L16_read128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    L16 (m.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  apply List.ext_getElem (by simp [L16]; omega)
  intro j h1 h2
  have hj : j < 16 := by simpa [L16] using h1
  simp only [L16, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  exact read128_of h off hn j hj

theorem eq_of_L16 {a b : BitVec 128} (h : L16 a = L16 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := List.getElem_of_eq h (show i / 8 < (L16 a).length by simp [L16]; omega)
  simp only [L16, List.getElem_map, List.getElem_range] at this
  have e := congrArg (fun x => x.getLsbD (i % 8)) this
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 8),
    show 8 * (i / 8) + i % 8 = i by omega] using e

theorem blk_slice (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i + 4 ≤ 4 * (key.length / 4 + 6) + 4) :
    blk key i = ((expandedKey key).drop (4 * i)).take 16 := (expandedKey_blk key hk i hi).symm

end AesGcmCtAes.SetKey
end

section
/-! # The AES-128 loop -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Fips197
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

/-- Registers other than `x1`, `x2` and `V0`-`V6` are unchanged. -/
def Keep (r r' : BitVec 5 → BitVec 64) (v v' : BitVec 5 → BitVec 128) : Prop :=
  (∀ i, i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 12#5 → r' i = r i) ∧ (∀ i, 7 ≤ i.toNat → v' i = v i)

theorem Keep.trans {r r' r'' : BitVec 5 → BitVec 64} {v v' v'' : BitVec 5 → BitVec 128}
    (h : Keep r r' v v') (h' : Keep r' r'' v' v'') : Keep r r'' v v'' :=
  ⟨fun i a b c d => (h'.1 i a b c d).trans (h.1 i a b c d), fun i a => (h'.2 i a).trans (h.2 i a)⟩

/-- State at the head of the AES-128 loop, `j` iterations done. -/
structure Inv128 (c : Ctx) (fr : List (BitVec 8)) (j : Nat) (r : BitVec 5 → BitVec 64)
    (v : BitVec 5 → BitVec 128) (m : Memory) : Prop where
  r1 : r 1#5 = BitVec.ofNat 64 (8 - j)
  r2 : r 2#5 = c.K + BitVec.ofNat 64 (16 * j)
  r3 : r 3#5 = c.D + BitVec.ofNat 64 32
  v0 : v 0#5 = 0#128
  v1 : j < 8 → v 1#5 = rep (rcv (j + 1))
  v2 : v 2#5 = M1
  v3 : L16 (v 3#5) = blk c.uk (4 * j)
  code : Loaded c.pl c.ex m
  mem : ∃ kb, c.Mem m kb fr ∧ kb.length = 244 ∧
    kb.take (16 * j) = (expandedKey c.uk).take (16 * j)

set_option maxHeartbeats 4000000 in
theorem iter128 (c : Ctx) (fr : List (BitVec 8)) (hk : c.uk.length = 16) (j : Nat) (hj : j < 8)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (I : Inv128 c fr j r v m) (Goal : State → Prop)
    (cont : ∀ r' ps' m' v', Inv128 c fr (j + 1) r' v' m' → Keep r r' v v' →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (if j + 1 < 8 then 112 else 168))
        r' sp ps' m' v') Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 112) r sp ps m v) Goal := by
  obtain ⟨h1, h2, h3, hv0, hv1', hv2, hv3, hCL, kb, hm, hkb, htk⟩ := I
  have hk' : KeyLenOk c.uk.length := Or.inl hk
  have hrun := c.hrun
  have hP := c.hP
  have hv1 := hv1' hj
  -- the store of this iteration
  obtain ⟨hw, kb', hm', hkb', htk'⟩ := Ctx.store16 hm (expandedKey c.uk) (16 * j) (v 3#5) hkb
    (by omega) htk (by rw [hv3, blk_slice c.uk hk' _ (by omega), show 4 * (4 * j) = 16 * j by omega])
  refine Reach.mk hrun (f112 hP hCL) ?_
  rw [ex_tbl, pc4]
  refine Reach.mk hrun (f116 hP hCL) ?_
  rw [ex_ext, pc4]
  refine Reach.mkC hrun hCL (f120 hP hCL) fun hCL' => ?_
  rw [ex_st1_1_post _ _ _ (by decide) (by rw [h2]; exact hw), pc4] at hCL' ⊢
  simp only [mkS_mem, upd_ne _ _ (show (3#5 : BitVec 5) ≠ 6#5 by decide),
    upd_ne _ _ (show (3#5 : BitVec 5) ≠ 5#5 by decide), h2] at hCL' ⊢
  refine Reach.mk hrun (f124 hP hCL') ?_
  rw [ex_aes, pc4]
  refine Reach.mk hrun (f128 hP hCL') ?_
  rw [ex_subs32 1#5 (by decide), pc4]
  refine Reach.mk hrun (f132 hP hCL') ?_
  rw [ex_veor, pc4]
  refine Reach.mk hrun (f136 hP hCL') ?_
  rw [ex_ext, pc4]
  refine Reach.mk hrun (f140 hP hCL') ?_
  rw [ex_veor, pc4]
  refine Reach.mk hrun (f144 hP hCL') ?_
  rw [ex_ext, pc4]
  refine Reach.mk hrun (f148 hP hCL') ?_
  rw [ex_veor, pc4]
  refine Reach.mk hrun (f152 hP hCL') ?_
  rw [ex_veor, pc4]
  refine Reach.mk hrun (f156 hP hCL') ?_
  have shl : ∀ j < 8, mapSimdLanes true 8 (rep (rcv (j + 1))) (fun x => x <<< 1) =
      rep (if j < 7 then rcv (j + 2) else 0#32) := by decide +kernel
  rw [ex_shl1 (rcv (j + 1)) _ (by simp [upd, hv1]) (shl j hj), pc4]
  refine Reach.mk hrun (f160 hP hCL') ?_
  rw [ex_veor, pc4]
  refine Reach.mk hrun (f164 hP hCL') ?_
  rw [ex_bcond]
  have e1 : (BitVec.truncate 32 (upd r 2#5 (c.K + BitVec.ofNat 64 (16 * j) + 16#64) 1#5)) =
      BitVec.ofNat 32 (7 - j + 1) := by
    rw [upd_ne _ _ (by decide), h1, show 8 - j = 7 - j + 1 by omega]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e2 : BitVec.truncate 32 (BitVec.zeroExtend 64 1#12) = 1#32 := by decide
  have a := awc32_dec (7 - j) (by omega)
  rw [e1, e2]
  have hc : ConditionHolds CondCode.NE
      (AddWithCarry32 (BitVec.ofNat 32 (7 - j + 1)) (~~~1#32) true).2 = decide (j + 1 < 8) := by
    simp only [ConditionHolds, a.2]
    by_cases h : j + 1 < 8
    · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false h]; rfl
  rw [hc, a.1]
  have hpc : (if decide (j + 1 < 8) = true then
        c.pl.base + BitVec.ofNat 64 (112 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) +
          18446744073709551564#64
      else c.pl.base + BitVec.ofNat 64 (112 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) +
          4#64) = c.pl.base + BitVec.ofNat 64 (if j + 1 < 8 then 112 else 168) := by
    by_cases h : j + 1 < 8
    · rw [decide_eq_true h, if_pos rfl, if_pos h, BitVec.add_assoc]; rfl
    · rw [decide_eq_false h, if_neg (by decide), if_neg h, BitVec.add_assoc]; rfl
  rw [hpc]
  have hstep := step128 c.uk hk j (by omega) (v 3#5) hv3
  refine cont _ _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL', kb', hm', hkb', ?_⟩ ⟨?_, ?_⟩
  · rw [upd_same, show 7 - j = 8 - (j + 1) by omega]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]; omega
  · rw [upd_ne _ _ (by decide), upd_same, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), h3]
  · simp [upd, hv0]
  · intro h
    simp only [upd_ne _ _ (show (1#5 : BitVec 5) ≠ 3#5 by decide), upd_same,
      if_pos (show j < 7 by omega)]
  · simp [upd, hv2]
  · rw [show 4 * (j + 1) = 4 * (j + 1) from rfl, ← hstep]
    congr 1
    simp [upd, hv0, hv1, hv2, stepW, xw]
  · rwa [show 16 * (j + 1) = 16 * j + 16 by omega]
  · intro i h1' h2' _ _
    rw [upd_ne _ _ h1', upd_ne _ _ h2']
  · intro i hi
    have n : ∀ k : BitVec 5, k.toNat < 7 → i ≠ k := fun k hk e => by subst e; omega
    simp only [upd_ne _ _ (n 6#5 (by decide)), upd_ne _ _ (n 5#5 (by decide)),
      upd_ne _ _ (n 3#5 (by decide)), upd_ne _ _ (n 1#5 (by decide))]

end AesGcmCtAes.SetKey
end

section
/-! # The AES-192 loop -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Fips197
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

/-- State at the head of the AES-192 loop (offset 304), `j` iterations done. -/
structure Inv192 (c : Ctx) (fr : List (BitVec 8)) (j : Nat) (r : BitVec 5 → BitVec 64)
    (v : BitVec 5 → BitVec 128) (m : Memory) : Prop where
  r1 : r 1#5 = BitVec.ofNat 64 (8 - j)
  r2 : r 2#5 = c.K + BitVec.ofNat 64 (16 + 24 * j)
  v0 : v 0#5 = 0#128
  v1 : j < 8 → v 1#5 = rep (rcv (j + 1))
  v2 : v 2#5 = M2
  v3 : L16 (v 3#5) = blk c.uk (6 * j)
  v4 : j < 8 → ∃ rest : List (BitVec 8), rest.length = 8 ∧
    L16 (v 4#5) = W c.uk (6 * j + 4) ++ W c.uk (6 * j + 5) ++ rest
  code : Loaded c.pl c.ex m
  mem : ∃ kb, c.Mem m kb fr ∧ kb.length = 244 ∧
    kb.take (16 + 24 * j) = (expandedKey c.uk).take (16 + 24 * j)

theorem unpack64_L16 (w : BitVec 128) (a b rest : List (BitVec 8)) (ha : a.length = 4)
    (hb : b.length = 4) (h : L16 w = a ++ b ++ rest) :
    unpack64 (w.truncate 64) = a ++ b := by
  have e : unpack64 (w.truncate 64) = (L16 w).take 8 := by
    have h1 : ∀ i, i < 8 → (w.truncate 64).extractLsb' (8 * i) 8 = w.extractLsb' (8 * i) 8 := by
      intro i hi
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
        show 8 * i + k < 64 by omega]
    rw [unpack64_eq_leBytes]
    unfold L16 leBytes
    rw [← List.map_take, List.take_range]
    apply List.map_congr_left
    intro i hi
    exact h1 i (by simpa using hi)
  rw [e, h, List.take_left' (by simp [ha, hb])]

set_option maxHeartbeats 4000000 in
theorem iter192 (c : Ctx) (fr : List (BitVec 8)) (hk : c.uk.length = 24) (j : Nat) (hj : j < 8)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (I : Inv192 c fr j r v m) (Goal : State → Prop)
    (cont : ∀ r' ps' m' v', Inv192 c fr (j + 1) r' v' m' → Keep r r' v v' →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 (if j + 1 < 8 then 304 else 384))
        r' sp ps' m' v') Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 304) r sp ps m v) Goal := by
  obtain ⟨h1, h2, hv0, hv1', hv2, hv3, hv4', hCL, kb, hm, hkb, htk⟩ := I
  have hk' : KeyLenOk c.uk.length := Or.inr (Or.inl hk)
  have hrun := c.hrun
  have hP := c.hP
  have hv1 := hv1' hj
  obtain ⟨rest, hrest, hv4⟩ := hv4' hj
  have lW : ∀ i, i < 52 → (W c.uk i).length = 4 := fun i hi => W_length c.uk hk' i (by omega)
  have E8 : unpack64 ((v 4#5).truncate 64) =
      ((expandedKey c.uk).drop (16 + 24 * j)).take 8 := by
    rw [unpack64_L16 _ _ _ _ (lW _ (by omega)) (lW _ (by omega)) hv4,
      ← expandedKey_blk2 c.uk hk' (6 * j + 4) (by omega)]
    congr 2; omega
  obtain ⟨hw1, kb1, hm1, hkb1, htk1⟩ := Ctx.store8 hm (expandedKey c.uk) (16 + 24 * j)
    ((v 4#5).truncate 64) hkb (by omega) htk E8
  have st := step192 c.uk hk j hj (v 3#5) (v 4#5) hv3 rest hrest hv4
  have E16 : L16 (stepW (v 3#5) (evalAesOp .AESE (tbl1 (v 4#5) M2) 0#128 ^^^ rep (rcv (j + 1)))) =
      ((expandedKey c.uk).drop (16 + 24 * j + 8)).take 16 := by
    rw [st.1, blk_slice c.uk hk' _ (by omega)]; congr 2; omega
  obtain ⟨hw2, kb2, hm2, hkb2, htk2⟩ := Ctx.store16 hm1 (expandedKey c.uk) (16 + 24 * j + 8) _ hkb1
    (by omega) htk1 E16
  have R : True := trivial
  refine Reach.mk hrun (f304 hP hCL) ?_
  rw [ex_tbl, pc4]
  refine Reach.mk hrun (f308 hP hCL) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mkC hrun hCL (f312 hP hCL) fun hCL1 => ?_
  rw [ex_st1_8_post _ _ _ (by decide) (by rw [h2]; exact hw1), pc4] at hCL1 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, h2] at hCL1 ⊢
  refine Reach.mk hrun (f316 hP hCL1) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f320 hP hCL1) ?_
  rw [ex_subs32 1#5 (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f324 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f328 hP hCL1) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f332 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f336 hP hCL1) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f340 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f344 hP hCL1) ?_
  rw [ex_dup3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f348 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f352 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f356 hP hCL1) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f360 hP hCL1) ?_
  have shl : ∀ j < 8, mapSimdLanes true 8 (rep (rcv (j + 1))) (fun x => x <<< 1) =
      rep (if j < 7 then rcv (j + 2) else 0#32) := by decide +kernel
  rw [ex_shl1 (rcv (j + 1)) _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv1) (shl j hj), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f364 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f368 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f372 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  have hX : (v 3#5 ^^^ xw (v 3#5) ^^^ xw (xw (v 3#5)) ^^^ xw (xw (xw (v 3#5))) ^^^
      (evalAesOp AesOp.AESE (tbl1 (v 4#5) (v 2#5)) (v 0#5) ^^^ v 1#5)) =
      stepW (v 3#5) (evalAesOp .AESE (tbl1 (v 4#5) M2) 0#128 ^^^ rep (rcv (j + 1))) := by
    rw [hv0, hv1, hv2]; rfl
  rw [hX]
  refine Reach.mkC hrun hCL1 (f376 hP hCL1) fun hCL2 => ?_
  have hw2' : (m.write64 (c.K + BitVec.ofNat 64 (16 + 24 * j)) ((v 4#5).truncate 64)).canWrite
      (c.K + BitVec.ofNat 64 (16 + 24 * j) + 8#64) 16 = true := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]; exact hw2
  rw [ex_st1_1_post _ _ _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same]; exact hw2'), pc4] at hCL2 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same] at hCL2 ⊢
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat] at hCL2 ⊢
  refine Reach.mk hrun (f380 hP hCL2) ?_
  rw [ex_bcond]
  have e1 : BitVec.truncate 32 (r 1#5) = BitVec.ofNat 32 (7 - j + 1) := by
    rw [h1, show 8 - j = 7 - j + 1 by omega]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e2 : BitVec.truncate 32 (BitVec.zeroExtend 64 1#12) = 1#32 := by decide
  have a := awc32_dec (7 - j) (by omega)
  rw [e1, e2]
  have hc : ConditionHolds CondCode.NE
      (AddWithCarry32 (BitVec.ofNat 32 (7 - j + 1)) (~~~1#32) true).2 = decide (j + 1 < 8) := by
    simp only [ConditionHolds, a.2]
    by_cases h : j + 1 < 8
    · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false h]; rfl
  rw [hc, a.1]
  have hpc : (if decide (j + 1 < 8) = true then
        c.pl.base + BitVec.ofNat 64 (304 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) +
          18446744073709551540#64
      else c.pl.base + BitVec.ofNat 64 (304 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) +
          4#64) = c.pl.base + BitVec.ofNat 64 (if j + 1 < 8 then 304 else 384) := by
    by_cases h : j + 1 < 8
    · rw [decide_eq_true h, if_pos rfl, if_pos h, BitVec.add_assoc]; rfl
    · rw [decide_eq_false h, if_neg (by decide), if_neg h, BitVec.add_assoc]; rfl
  rw [hpc]
  have hA : L16 (stepW (v 3#5) (evalAesOp .AESE (tbl1 (v 4#5) M2) 0#128 ^^^ rep (rcv (j + 1)))) =
      blk c.uk (6 * (j + 1)) := st.1
  have hm2' : c.Mem ((m.write64 (c.K + BitVec.ofNat 64 (16 + 24 * j)) ((v 4#5).truncate 64)).write128
      (c.K + BitVec.ofNat 64 (16 + 24 * j + 8))
      (stepW (v 3#5) (evalAesOp .AESE (tbl1 (v 4#5) M2) 0#128 ^^^ rep (rcv (j + 1))))) kb2 fr := hm2
  have e24 : c.K + BitVec.ofNat 64 (16 + 24 * j + 8) + 16#64 = c.K + BitVec.ofNat 64 (16 + 24 * (j + 1)) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; congr 2
  rw [e24]
  refine cont _ _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL2, kb2, hm2', hkb2, ?_⟩ ⟨?_, ?_⟩
  · rw [upd_ne _ _ (by decide), upd_same, show 7 - j = 8 - (j + 1) by omega]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  · rw [upd_same]
  · simp (disch := decide) only [upd_ne, upd_same]; exact hv0
  · intro h
    simp (disch := decide) only [upd_ne, upd_same]
    rw [if_pos (show j < 7 by omega)]
  · simp (disch := decide) only [upd_ne, upd_same]; exact hv2
  · simp (disch := decide) only [upd_ne, upd_same]; exact hA
  · intro h
    simp (disch := decide) only [upd_ne, upd_same]
    have h2' := st.2 h
    refine ⟨(L16 (next4 (v 4#5) (stepW (v 3#5) 0#128)
      (evalAesOp .AESE (tbl1 (v 4#5) M2) 0#128 ^^^ rep (rcv (j + 1))))).drop 8, by simp [L16], ?_⟩
    have en : (xw (v 4#5) ^^^ (rep (BitVec.extractLsb' 96 32
          (v 3#5 ^^^ xw (v 3#5) ^^^ xw (xw (v 3#5)) ^^^ xw (xw (xw (v 3#5))))) ^^^ v 4#5) ^^^
          (evalAesOp AesOp.AESE (tbl1 (v 4#5) (v 2#5)) (v 0#5) ^^^ v 1#5)) =
        next4 (v 4#5) (stepW (v 3#5) 0#128)
          (evalAesOp .AESE (tbl1 (v 4#5) M2) 0#128 ^^^ rep (rcv (j + 1))) := by
      rw [hv0, hv1, hv2]; simp only [next4, stepW, BitVec.xor_zero]
    rw [en, ← h2', List.take_append_drop]
  · rwa [show 16 + 24 * (j + 1) = 16 + 24 * j + 8 + 16 by omega]
  · intro i h1' h2' _ _
    simp only [upd_ne _ _ h1', upd_ne _ _ h2']
  · intro i hi
    have n : ∀ k : BitVec 5, k.toNat < 7 → i ≠ k := fun k hk e => by subst e; omega
    simp only [upd_ne _ _ (n 6#5 (by decide)), upd_ne _ _ (n 5#5 (by decide)),
      upd_ne _ _ (n 4#5 (by decide)), upd_ne _ _ (n 3#5 (by decide)),
      upd_ne _ _ (n 1#5 (by decide))]

end AesGcmCtAes.SetKey
end

section
/-! # The AES-256 loop -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Fips197
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

/-- State at the head of the AES-256 loop (offset 416), `j` iterations done. -/
structure Inv256 (c : Ctx) (fr : List (BitVec 8)) (j : Nat) (r : BitVec 5 → BitVec 64)
    (v : BitVec 5 → BitVec 128) (m : Memory) : Prop where
  r1 : r 1#5 = BitVec.ofNat 64 (7 - j)
  r2 : r 2#5 = c.K + BitVec.ofNat 64 (16 + 32 * j)
  r12 : r 12#5 = 14#64
  v0 : v 0#5 = 0#128
  v1 : v 1#5 = rep (rcv (j + 1))
  v2 : v 2#5 = M1
  v3 : L16 (v 3#5) = blk c.uk (8 * j)
  v4 : L16 (v 4#5) = blk c.uk (8 * j + 4)
  code : Loaded c.pl c.ex m
  mem : ∃ kb, c.Mem m kb fr ∧ kb.length = 244 ∧
    kb.take (16 + 32 * j) = (expandedKey c.uk).take (16 + 32 * j)

set_option maxHeartbeats 4000000 in
theorem iter256 (c : Ctx) (fr : List (BitVec 8)) (hk : c.uk.length = 32) (j : Nat) (hj : j < 7)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (I : Inv256 c fr j r v m) (Goal : State → Prop)
    (cont : ∀ r' ps' m' v', j < 6 → Inv256 c fr (j + 1) r' v' m' → Keep r r' v v' →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 416) r' sp ps' m' v') Goal)
    (exit : ∀ r' ps' m' v', j = 6 → (P c.pl c.ex).CodeLoaded m' →
      (∃ kb, c.Mem m' kb fr ∧ kb.length = 244 ∧
        kb.take (16 + 32 * (j + 1)) = (expandedKey c.uk).take (16 + 32 * (j + 1))) →
      r' 2#5 = c.K + BitVec.ofNat 64 (16 + 32 * (j + 1)) → r' 12#5 = 14#64 → Keep r r' v v' →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 516) r' sp ps' m' v') Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 416) r sp ps m v) Goal := by
  obtain ⟨h1, h2, h12, hv0, hv1, hv2, hv3, hv4, hCL, kb, hm, hkb, htk⟩ := I
  have hk' : KeyLenOk c.uk.length := Or.inr (Or.inr hk)
  have hrun := c.hrun
  have hP := c.hP
  obtain ⟨hw1, kb1, hm1, hkb1, htk1⟩ := Ctx.store16 hm (expandedKey c.uk) (16 + 32 * j)
    (v 4#5) hkb (by omega) htk (by
      rw [hv4, blk_slice c.uk hk' _ (by omega)]; congr 2; omega)
  have hA := step256a c.uk hk j hj (v 3#5) (v 4#5) hv3 hv4
  generalize hN : stepW (v 3#5) (evalAesOp .AESE (tbl1 (v 4#5) M1) 0#128 ^^^ rep (rcv (j + 1))) = N at hA
  have E16 : L16 N = ((expandedKey c.uk).drop (16 + 32 * j + 16)).take 16 := by
    rw [hA, blk_slice c.uk hk' _ (by omega)]; congr 2; omega
  obtain ⟨hw2, kb2, hm2, hkb2, htk2⟩ := Ctx.store16 hm1 (expandedKey c.uk) (16 + 32 * j + 16) N hkb1
    (by omega) htk1 E16
  refine Reach.mk hrun (f416 hP hCL) ?_
  rw [ex_tbl, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f420 hP hCL) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mkC hrun hCL (f424 hP hCL) fun hCL1 => ?_
  rw [ex_st1_1_post _ _ _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same, h2]; exact hw1), pc4] at hCL1 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, h2] at hCL1 ⊢
  refine Reach.mk hrun (f428 hP hCL1) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f432 hP hCL1) ?_
  rw [ex_subs32 1#5 (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f436 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f440 hP hCL1) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f444 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f448 hP hCL1) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f452 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f456 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f460 hP hCL1) ?_
  have shl : ∀ j < 7, mapSimdLanes true 8 (rep (rcv (j + 1))) (fun x => x <<< 1) =
      rep (rcv (j + 2)) := by decide +kernel
  rw [ex_shl1 (rcv (j + 1)) _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv1) (shl j hj), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f464 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  have hX : (v 3#5 ^^^ xw (v 3#5) ^^^ xw (xw (v 3#5)) ^^^ xw (xw (xw (v 3#5))) ^^^
      (evalAesOp AesOp.AESE (tbl1 (v 4#5) (v 2#5)) (v 0#5) ^^^ v 1#5)) = N := by
    rw [← hN, hv0, hv1, hv2]; rfl
  rw [hX]
  refine Reach.mkC hrun hCL1 (f468 hP hCL1) fun hCL2 => ?_
  have hw2' : (m.write128 (c.K + BitVec.ofNat 64 (16 + 32 * j)) (v 4#5)).canWrite
      (c.K + BitVec.ofNat 64 (16 + 32 * j) + 16#64) 16 = true := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; exact hw2
  rw [ex_st1_1_post _ _ _ (by decide) (by
    simp (disch := decide) only [upd_ne, upd_same]; exact hw2'), pc4] at hCL2 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same] at hCL2 ⊢
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat] at hCL2 ⊢
  rw [show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl,
    show c.K + BitVec.ofNat 64 (16 + 32 * j + 16) + 16#64 =
      c.K + BitVec.ofNat 64 (16 + 32 * (j + 1)) by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; congr 2]
  refine Reach.mk hrun (f472 hP hCL2) ?_
  rw [ex_bcond]
  have e1 : BitVec.truncate 32 (r 1#5) = BitVec.ofNat 32 (6 - j + 1) := by
    rw [h1, show 7 - j = 6 - j + 1 by omega]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e2 : BitVec.truncate 32 (BitVec.zeroExtend 64 1#12) = 1#32 := by decide
  have a := awc32_dec (6 - j) (by omega)
  rw [e1, e2]
  have hc : ConditionHolds CondCode.EQ
      (AddWithCarry32 (BitVec.ofNat 32 (6 - j + 1)) (~~~1#32) true).2 = decide (j = 6) := by
    simp only [ConditionHolds, a.2]
    by_cases h : j = 6
    · rw [decide_eq_true (by omega), decide_eq_true h]; try rfl
    · rw [decide_eq_false (by omega), decide_eq_false h]; try rfl
  rw [hc, a.1]
  have hm2' : c.Mem ((m.write128 (c.K + BitVec.ofNat 64 (16 + 32 * j)) (v 4#5)).write128
      (c.K + BitVec.ofNat 64 (16 + 32 * j + 16)) N) kb2 fr := hm2
  have hr1' : BitVec.zeroExtend 64 (BitVec.ofNat 32 (6 - j)) = BitVec.ofNat 64 (7 - (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  have htk3 : kb2.take (16 + 32 * (j + 1)) = (expandedKey c.uk).take (16 + 32 * (j + 1)) := by
    rwa [show 16 + 32 * (j + 1) = 16 + 32 * j + 16 + 16 by omega]
  by_cases h6 : j = 6
  · rw [decide_eq_true h6, if_pos rfl]
    have hpc : c.pl.base + BitVec.ofNat 64 (416 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) +
        44#64 = c.pl.base + BitVec.ofNat 64 516 := by rw [BitVec.add_assoc]; rfl
    rw [hpc]
    refine exit _ _ _ _ h6 hCL2 ⟨kb2, hm2', hkb2, htk3⟩ ?_ ?_ ⟨?_, ?_⟩
    · simp (disch := decide) only [upd_ne, upd_same]
    · simp (disch := decide) only [upd_ne]; exact h12
    · intro i h1' h2' _ _
      simp only [upd_ne _ _ h1', upd_ne _ _ h2']
    · intro i hi
      have n : ∀ k : BitVec 5, k.toNat < 7 → i ≠ k := fun k hk e => by subst e; omega
      simp only [upd_ne _ _ (n 6#5 (by decide)), upd_ne _ _ (n 5#5 (by decide)),
        upd_ne _ _ (n 3#5 (by decide)), upd_ne _ _ (n 1#5 (by decide))]
  rw [decide_eq_false h6, if_neg (by decide), pc4]
  have hj6 : j < 6 := by omega
  have hN' : L16 N = blk c.uk (8 * (j + 1)) := hA
  have hB := step256b c.uk hk j hj6 N (v 4#5) hN' hv4
  refine Reach.mk hrun (f476 hP hCL2) ?_
  rw [ex_dup3, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f480 hP hCL2) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f484 hP hCL2) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f488 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f492 hP hCL2) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f496 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f500 hP hCL2) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f504 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f508 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  have hY : (v 4#5 ^^^ xw (v 4#5) ^^^ xw (xw (v 4#5)) ^^^ xw (xw (xw (v 4#5))) ^^^
      evalAesOp AesOp.AESE (rep (BitVec.extractLsb' 96 32 N)) (v 0#5)) =
      stepW (v 4#5) (evalAesOp .AESE (rep (N.extractLsb' 96 32)) 0#128) := by
    rw [hv0]; rfl
  rw [hY]
  refine Reach.mk hrun (f512 hP hCL2) ?_
  rw [ex_b]
  have hpc : c.pl.base + BitVec.ofNat 64 (416 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 +
      4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) + 18446744073709551520#64 =
      c.pl.base + BitVec.ofNat 64 416 := by rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine cont _ _ _ _ hj6 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL2, kb2, hm2', hkb2, htk3⟩ ⟨?_, ?_⟩
  · simp (disch := decide) only [upd_ne, upd_same]; exact hr1'
  · simp (disch := decide) only [upd_ne, upd_same]
  · simp (disch := decide) only [upd_ne, upd_same]; exact h12
  · simp (disch := decide) only [upd_ne, upd_same]; exact hv0
  · simp (disch := decide) only [upd_ne, upd_same]
  · simp (disch := decide) only [upd_ne, upd_same]; exact hv2
  · simp (disch := decide) only [upd_ne, upd_same]; exact hN'
  · simp (disch := decide) only [upd_ne, upd_same]
    rw [show 8 * (j + 1) + 4 = 8 * (j + 1) + 4 from rfl]; exact hB
  · intro i h1' h2' _ _
    simp only [upd_ne _ _ h1', upd_ne _ _ h2']
  · intro i hi
    have n : ∀ k : BitVec 5, k.toNat < 7 → i ≠ k := fun k hk e => by subst e; omega
    simp only [upd_ne _ _ (n 6#5 (by decide)), upd_ne _ _ (n 5#5 (by decide)),
      upd_ne _ _ (n 4#5 (by decide)), upd_ne _ _ (n 3#5 (by decide)),
      upd_ne _ _ (n 1#5 (by decide))]

end AesGcmCtAes.SetKey
end

section
/-! # `aes_v8_set_encrypt_key`: prologue, the three paths, epilogue and error returns -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Fips197
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

abbrev dsym : String := "libcrypto_lib_aesv8_armx:.rodata"

/-- The data objects after the AES round constants. -/
def dataRest (pl : Placement) : SepProp :=
  sepAll ((opensslDebianAesGcmCtData.drop 1).map fun d =>
    if d.readOnly then pointsToBytesRO (pl.ρ d.sym) (opensslDebianAesGcmCtLib.patchedData pl d)
    else pointsToBytes (pl.ρ d.sym) (opensslDebianAesGcmCtLib.patchedData pl d))

theorem dataInit_eq (pl : Placement) :
    opensslDebianAesGcmCtLib.dataInit pl = (pl.ρ dsym ↦ᵣ data0) ∗ dataRest pl := by
  unfold PlacedLib.dataInit dataRest
  have h : opensslDebianAesGcmCtLib.data = opensslDebianAesGcmCtData := by
    unfold opensslDebianAesGcmCtLib; rfl
  rw [h]
  unfold opensslDebianAesGcmCtData
  rfl

theorem data0_rc1 : (data0.drop 0).take 16 = L16 (rep (rcv 1)) := by
  unfold data0 opensslDebianAesGcmCtPlacedData0; decide +kernel
theorem data0_M1 : (data0.drop 16).take 16 = L16 M1 := by
  unfold data0 opensslDebianAesGcmCtPlacedData0; decide +kernel
theorem data0_rc9 : (data0.drop 32).take 16 = L16 (rep (rcv 9)) := by
  unfold data0 opensslDebianAesGcmCtPlacedData0; decide +kernel
theorem data0_length : data0.length = 48 := by
  unfold data0 opensslDebianAesGcmCtPlacedData0; decide +kernel

theorem read_data {m : Memory} {D : BitVec 64} (h : Readable m D data0) (off : Nat)
    (ho : off + 16 ≤ 48) (w : BitVec 128) (e : (data0.drop off).take 16 = L16 w) :
    m.canRead (D + BitVec.ofNat 64 off) 16 = true ∧ m.read128 (D + BitVec.ofNat 64 off) = w := by
  refine ⟨canRead_slice h off 16 (by rw [data0_length]; exact ho), eq_of_L16 ?_⟩
  rw [L16_read128 h off (by rw [data0_length]; exact ho), e]

/-! ## Signed comparisons with an immediate -/

theorem ssum_msb (x y : BitVec 32) :
    ((1#33 + ((~~~y).signExtend 33 + x.signExtend 33)).msb = decide (x.toInt < y.toInt)) := by
  have hx := BitVec.toInt_signExtend_of_le (x := x) (show 32 ≤ 33 by decide)
  have hy := BitVec.toInt_signExtend_of_le (x := ~~~y) (show 32 ≤ 33 by decide)
  have hn : (~~~y).toInt = -y.toInt - 1 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]
    have := y.isLt
    split <;> split <;> omega
  have e : (1#33 + ((~~~y).signExtend 33 + x.signExtend 33)).toInt = x.toInt - y.toInt := by
    rw [BitVec.toInt_add, BitVec.toInt_add, hx, hy, hn]
    have h1 : (1#33).toInt = 1 := by decide
    rw [h1]
    have := BitVec.le_toInt x; have := BitVec.toInt_lt (x := x)
    have := BitVec.le_toInt y; have := BitVec.toInt_lt (x := y)
    rw [Int.add_bmod_bmod, Int.bmod_eq_of_le (by simp at *; omega) (by simp at *; omega)]
    omega
  rw [BitVec.msb_eq_toInt, e]
  exact decide_eq_decide.mpr (by omega)

theorem lt_cmp32 (x y : BitVec 32) :
    ConditionHolds .LT (AddWithCarry32 x (~~~y) true).2 = decide (x.toInt < y.toInt) := by
  rw [← ssum_msb x y]
  simp only [ConditionHolds, AddWithCarry32, if_true]
  cases (BitVec.truncate 32 (1#33 + (BitVec.zeroExtend 33 (~~~y) + BitVec.zeroExtend 33 x))).msb <;>
    cases (1#33 + (BitVec.signExtend 33 (~~~y) + BitVec.signExtend 33 x)).msb <;> rfl

theorem gt_cmp32 (x y : BitVec 32) :
    ConditionHolds .GT (AddWithCarry32 x (~~~y) true).2 = decide (y.toInt < x.toInt) := by
  have h := ssum_msb x y
  have z : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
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
  have nv : ((AddWithCarry32 x (~~~y) true).2.n == (AddWithCarry32 x (~~~y) true).2.v) =
      !(decide (x.toInt < y.toInt)) := by
    rw [← h]
    simp only [AddWithCarry32, if_true]
    cases (BitVec.truncate 32 (1#33 + (BitVec.zeroExtend 33 (~~~y) + BitVec.zeroExtend 33 x))).msb <;>
      cases (1#33 + (BitVec.signExtend 33 (~~~y) + BitVec.signExtend 33 x)).msb <;> rfl
  simp only [ConditionHolds]
  rw [z, nv]
  have : (x = y) ↔ x.toInt = y.toInt := ⟨fun e => e ▸ rfl, BitVec.eq_of_toInt_eq⟩
  rw [Bool.eq_iff_iff]
  simp [this]; omega

/-! ## The frame and the return -/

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

/-- `.Ldone`: `mov x0, x3; ldr x29, [sp], #16; ret`. -/
theorem exit524 (c : Ctx) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hCL : (P c.pl c.ex).CodeLoaded m) (H : SepProp)
    (hm : m ⊨ (c.F ↦ₛ saved c.s0) ∗ H) (hF : c.F = c.s0.sp - 16#64)
    (hal : (c.s0.sp &&& 0b1111#64) = 0#64) (h30 : r 30#5 = c.s0.regs.regs 30#5)
    (Goal : State → Prop)
    (k : Goal (mkS c.s0 (c.s0.regs.regs 30#5)
      (upd (upd r 0#5 (r 3#5)) 29#5 (c.s0.regs.regs 29#5)) c.s0.sp ps m v)) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 524) r c.F ps m v) Goal := by
  have hrun := c.hrun
  have hP := c.hP
  have halF : (c.F &&& 0b1111#64) = 0#64 := by
    rw [hF]; exact al16_sub c.s0.sp 16 rfl (by decide) hal
  obtain ⟨rd, cr⟩ := read64_saved hm
  refine Reach.mk hrun (f524 hP hCL) ?_
  rw [ex_mov 0#5 3#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (f528 hP hCL) ?_
  rw [ex_ldr_post_sp 29#5 (by decide) _ halF cr, pc4, rd]
  refine Reach.ret hrun (f532 hP hCL) ?_
  rw [ex_ret]
  have e1 : upd (upd r 0#5 (r 3#5)) 29#5 (c.s0.regs.regs 29#5) 30#5 = c.s0.regs.regs 30#5 := by
    simp (disch := decide) only [upd_ne]; exact h30
  have e2 : c.F + 16#64 = c.s0.sp := by rw [hF]; exact BitVec.sub_add_cancel _ _
  rw [e1, e2]
  exact k

end AesGcmCtAes.SetKey
end

section
/-! # The three contracts of `aes_v8_set_encrypt_key` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Fips197
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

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

/-- The state at offset 516: all round keys stored, `x2 = key + 240`, `w12 = Nr`. -/
structure Done (c : Ctx) (r : BitVec 5 → BitVec 64) (m : Memory) : Prop where
  r2 : r 2#5 = c.K + BitVec.ofNat 64 240
  r12 : r 12#5 = BitVec.ofNat 64 (rounds c.uk.length)
  code : Loaded c.pl c.ex m
  mem : ∃ kb, c.Mem m kb (saved c.s0) ∧ kb.length = 244 ∧
    kb.take (16 * (rounds c.uk.length + 1)) = (expandedKey c.uk).take (16 * (rounds c.uk.length + 1))

/-- Callee-saved registers and `x30` are those of the entry state. -/
def Saved (s0 : State) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) : Prop :=
  (∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 29#5 → r i = s0.regs.regs i) ∧
    (∀ i : BitVec 5, 8 ≤ i.toNat → v i = s0.vregs.regs i)

theorem Saved.upd_r {s0 : State} {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128}
    (h : Saved s0 r v) (k : BitVec 5) (hk : k.toNat < 19) (x : BitVec 64) :
    Saved s0 (upd r k x) v := by
  refine ⟨fun i hi h29 => ?_, h.2⟩
  have : i ≠ k := fun e => by subst e; omega
  rw [upd_ne _ _ this]; exact h.1 i hi h29

/-- From a returned state with callee-saved registers preserved to the outcome. -/
theorem outcome_of {α : Type} (spec : Spec α) (g : α) (R : SepProp) (s0 : State)
    (hrun : s0.status = .Running) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (x : BitVec 64) (hs : Saved s0 r v)
    (hpost : m ⊨ spec.post g s0 (mkS s0 (s0.regs.regs 30#5)
      (upd (upd r 0#5 x) 29#5 (s0.regs.regs 29#5)) s0.sp ps m v) ∗ R) :
    SubroutineOutcome spec g R s0 (mkS s0 (s0.regs.regs 30#5)
      (upd (upd r 0#5 x) 29#5 (s0.regs.regs 29#5)) s0.sp ps m v) := by
  refine Or.inl ⟨⟨?_, rfl, hrun⟩, ⟨rfl, ?_⟩, hpost⟩
  · show s0.regs.regs 30#5 = s0.readReg64 (.gpr 30#5)
    rw [readGpr_eq _ _ (by decide)]
  have key : ∀ i : BitVec 5, i ≠ 31#5 → 19 ≤ i.toNat → i ≠ 29#5 →
      (mkS s0 (s0.regs.regs 30#5) (upd (upd r 0#5 x) 29#5 (s0.regs.regs 29#5)) s0.sp ps m
        v).readReg64 (.gpr i) = s0.readReg64 (.gpr i) := by
    intro i h31 h19 h29
    have h0 : i ≠ 0#5 := fun e => by subst e; simp at h19
    rw [mkS_readGpr, if_neg h31, readGpr_eq _ _ h31, upd_ne _ _ h29, upd_ne _ _ h0]
    exact hs.1 i h19 h29
  refine ⟨key _ (by decide) (by decide) (by decide), key _ (by decide) (by decide) (by decide),
    key _ (by decide) (by decide) (by decide), key _ (by decide) (by decide) (by decide),
    key _ (by decide) (by decide) (by decide), key _ (by decide) (by decide) (by decide),
    key _ (by decide) (by decide) (by decide), key _ (by decide) (by decide) (by decide),
    key _ (by decide) (by decide) (by decide), key _ (by decide) (by decide) (by decide), ?_, ?_⟩
  · show (mkS s0 _ _ _ _ _ _).readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5)
    rw [mkS_readGpr, if_neg (by decide), upd_same, readGpr_eq _ _ (by decide)]
  · have e : ∀ i : BitVec 5, 8 ≤ i.toNat → v i = s0.vregs.regs i := hs.2
    show VRegFile.calleeSaved ⟨v⟩ = VRegFile.calleeSaved s0.vregs
    simp only [VRegFile.calleeSaved, VRegFile.read]
    rw [e 8#5 (by decide), e 9#5 (by decide), e 10#5 (by decide), e 11#5 (by decide),
      e 12#5 (by decide), e 13#5 (by decide), e 14#5 (by decide), e 15#5 (by decide)]

/-- The state after the frame is set up and the checks of the pointers have passed. -/
structure Pre (pl : Placement) (ex : String → Option (State → State)) (s0 : State) : Prop where
  env : EnvOk pl ex
  pc : s0.pc = pl.base + BitVec.ofNat 64 0
  run : s0.status = .Running
  al : (s0.sp &&& 0b1111#64) = 0#64

/-- The frame as owned bytes. -/
theorem frame_open {m : Memory} {a : BitVec 64} {H : SepProp} (h : m ⊨ memRegion a 16 ∗ H) :
    ∃ bs : List (BitVec 8), bs.length = 16 ∧ m ⊨ (a ↦ₛ bs) ∗ H := by
  have h' := sat_sep_mono h (memRegion_entails_bytes a 16 (by decide))
  rw [sepExists_sepConj] at h'
  obtain ⟨bs, hb⟩ := sat_sepExists.mp h'
  rw [sepConj_assoc] at hb
  obtain ⟨hl, hb⟩ := sat_pure_sep.mp hb
  exact ⟨bs, hl, hb⟩

/-- `bti; stp x29, x30, [sp, #-16]!; mov x29, sp; mov x3, #-1; cmp x0, #0`: up to offset 20. -/
theorem prologue {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
    (p : Pre pl ex s0) (hCL : (P pl ex).CodeLoaded s0.mem) (H : SepProp)
    (hm : s0.mem ⊨ memRegion (s0.sp - 16#64) 16 ∗ H) (Goal : State → Prop)
    (k : ∀ m1, (P pl ex).CodeLoaded m1 → m1 ⊨ ((s0.sp - 16#64) ↦ₛ saved s0) ∗ H →
      Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 20)
        (upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64)) (s0.sp - 16#64)
        (AddWithCarry64 (s0.regs.regs 0#5) (~~~0#64) true).2 m1 s0.vregs.regs) Goal) :
    Reach (P pl ex) s0 Goal := by
  have hP := placeable p.env
  have hrun := p.run
  obtain ⟨bs, hbl, hb⟩ := frame_open hm
  have s1 := sat_write64' hb 0 (by omega) (s0.regs.regs 29#5)
  have l1 : (splice bs 0 (unpack64 (s0.regs.regs 29#5))).length = 16 := by
    rw [splice_length _ _ _ (by simp; omega), hbl]
  have s2 := sat_write64' s1.2 8 (by omega) (s0.regs.regs 30#5)
  have c2 := (sat_write64' hb 8 (by omega) (s0.regs.regs 30#5)).1
  have e : splice (splice bs 0 (unpack64 (s0.regs.regs 29#5))) 8 (unpack64 (s0.regs.regs 30#5)) =
      saved s0 := by
    unfold saved splice
    simp only [List.take_zero, List.nil_append, unpack64_length, Nat.zero_add]
    have a : (unpack64 (s0.regs.regs 29#5) ++ bs.drop 8).take 8 = unpack64 (s0.regs.regs 29#5) :=
      List.take_left' (unpack64_length _)
    have b : (unpack64 (s0.regs.regs 29#5) ++ bs.drop 8).drop (8 + 8) = [] :=
      List.drop_of_length_le (by simp; omega)
    rw [a, b, List.append_nil]
  rw [e] at s2
  have z0 : s0.sp - 16#64 + BitVec.ofNat 64 0 = s0.sp - 16#64 := BitVec.add_zero _
  rw [z0] at s1 s2
  have al : (s0.sp &&& 0b1111#64) = 0#64 := p.al
  have es : s0.sp + 18446744073709551600#64 = s0.sp - 16#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have es2 : s0.sp - 16#64 + 8#64 = s0.sp - 16#64 + BitVec.ofNat 64 8 := rfl
  have hs : s0 = mkS s0 (pl.base + BitVec.ofNat 64 0) s0.regs.regs s0.sp s0.pstate s0.mem
      s0.vregs.regs := by rw [← p.pc]; exact (mkS_self s0).symm
  refine Reach.congr hs.symm ?_
  refine Reach.mk hrun (f0 hP hCL) ?_
  rw [ex_hint, pc4]
  refine Reach.mkC hrun hCL (f4 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ al (by rw [es]; exact s1.1)
    (by rw [es, es2]; exact c2), pc4, es, es2] at hCL1 ⊢
  simp only [mkS_mem] at hCL1 ⊢
  refine Reach.mk hrun (f8 hP hCL1) ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pc4]
  refine Reach.mk hrun (f12 hP hCL1) ?_
  rw [ex_movn64 3#5 (by decide), pc4]
  refine Reach.mk hrun (f16 hP hCL1) ?_
  rw [ex_cmp_imm 0#5 (by decide), pc4]
  have e1 : s0.sp - 16#64 + BitVec.zeroExtend 64 0#12 = s0.sp - 16#64 := BitVec.add_zero _
  have e2 : upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~BitVec.zeroExtend 64 0#16) 0#5 =
      s0.regs.regs 0#5 := by simp (disch := decide) only [upd_ne]
  have e3 : BitVec.zeroExtend 64 0#12 = (0#64 : BitVec 64) := rfl
  have e4 : BitVec.zeroExtend 64 0#16 = (0#64 : BitVec 64) := rfl
  rw [e1]
  rw [e2, e3, e4]
  exact k _ hCL1 s2.2

theorem z64 (x : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~0#64) true).2 = decide (x = 0#64) := by
  simp only [ConditionHolds, res_eq]

/-- Offset 516: `str w12, [x2]; mov x3, #0` and the return. -/
theorem epilogue (c : Ctx) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (d : Done c r m) (hs : Saved c.s0 r v)
    (h30 : r 30#5 = c.s0.regs.regs 30#5) (hF : c.F = c.s0.sp - 16#64)
    (hal : (c.s0.sp &&& 0b1111#64) = 0#64) (hk : KeyLenOk c.uk.length)
    (Goal : State → Prop)
    (k : ∀ m' kb r', c.Mem m' kb (saved c.s0) → KeySchedOk c.uk kb → Saved c.s0 r' v →
      ∀ ps', Goal (mkS c.s0 (c.s0.regs.regs 30#5)
        (upd (upd r' 0#5 0#64) 29#5 (c.s0.regs.regs 29#5)) c.s0.sp ps' m' v)) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 516) r c.F ps m v) Goal := by
  obtain ⟨h2, h12, hCL, kb, hm, hkb, htk⟩ := d
  have hrun := c.hrun
  have hP := c.hP
  have hnr : rounds c.uk.length ≤ 14 ∧ 16 * (rounds c.uk.length + 1) ≤ 240 := by
    rcases hk with h | h | h <;> simp [rounds, h]
  obtain ⟨cw, kb', hm', hl', ht', hv', _⟩ := sat_write32 (H := (c.F ↦ₛ saved c.s0) ∗ c.Rest) hm 240
    (by omega) (BitVec.ofNat 32 (rounds c.uk.length))
  have e12 : (r 12#5).truncate 32 = BitVec.ofNat 32 (rounds c.uk.length) := by
    rw [h12]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine Reach.mkC hrun hCL (f516 hP hCL) fun hCL1 => ?_
  rw [ex_str32 12#5 2#5 (by decide) (by decide) (by rw [h2]; exact cw), pc4, h2, e12] at hCL1 ⊢
  simp only [mkS_mem] at hCL1 ⊢
  refine Reach.mk hrun (f520 hP hCL1) ?_
  rw [ex_movz64 3#5 (by decide), pc4]
  have hm'' : m.write32 (c.K + 240#64) (BitVec.ofNat 32 (rounds c.uk.length)) ⊨
      (c.F ↦ₛ saved c.s0) ∗ (c.K ↦ₛ kb') ∗ c.Rest := Satisfies.of_eq hm' (by ac_rfl)
  refine exit524 c _ _ _ _ hCL1 ((c.K ↦ₛ kb') ∗ c.Rest) hm'' hF hal (by simp (disch := decide) only [upd_ne]; exact h30)
    Goal ?_
  have e3 : upd r 3#5 (BitVec.zeroExtend 64 0#16) 3#5 = 0#64 := by rw [upd_same]; rfl
  rw [e3]
  refine k _ kb' _ hm' ?_ (hs.upd_r 3#5 (by decide) _) _
  refine ⟨hk, by rw [hl', hkb], ?_, ?_⟩
  · have el := expandedKey_length c.uk hk
    have er : 16 * (rounds c.uk.length + 1) = 16 * (c.uk.length / 4 + 7) := by simp [rounds]
    have e1 : kb'.take (16 * (rounds c.uk.length + 1)) = kb.take (16 * (rounds c.uk.length + 1)) := by
      have := congrArg (List.take (16 * (rounds c.uk.length + 1))) ht'
      rwa [List.take_take, List.take_take, Nat.min_eq_left hnr.2] at this
    rw [e1, htk, List.take_of_length_le (by omega)]
  · rw [show (kb'.drop 240).take 4 = kb'.drop 240 from
      List.take_of_length_le (by simp; omega)] at hv'
    exact hv'

end AesGcmCtAes.SetKey
end

section
/-! # The three paths and the contracts -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Fips197
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

/-! ## Loop inductions -/

theorem loop128 (c : Ctx) (fr : List (BitVec 8)) (hk : c.uk.length = 16) (sp : BitVec 64)
    (Goal : State → Prop) (n : Nat) : ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128), j + (n + 1) = 8 → Inv128 c fr j r v m →
    (∀ r' ps' m' v', Inv128 c fr 8 r' v' m' → Keep r r' v v' →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 168) r' sp ps' m' v') Goal) →
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 112) r sp ps m v) Goal := by
  induction n with
  | zero =>
    intro j r ps m v hj I cont
    refine iter128 c fr hk j (by omega) r sp ps m v I Goal fun r' ps' m' v' I' K => ?_
    rw [if_neg (by omega)]
    have : j + 1 = 8 := by omega
    rw [this] at I'
    exact cont _ _ _ _ I' K
  | succ n ih =>
    intro j r ps m v hj I cont
    refine iter128 c fr hk j (by omega) r sp ps m v I Goal fun r' ps' m' v' I' K => ?_
    rw [if_pos (by omega)]
    exact ih (j + 1) r' ps' m' v' (by omega) I' fun r'' ps'' m'' v'' I'' K' =>
      cont _ _ _ _ I'' (K.trans K')

theorem loop192 (c : Ctx) (fr : List (BitVec 8)) (hk : c.uk.length = 24) (sp : BitVec 64)
    (Goal : State → Prop) (n : Nat) : ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128), j + (n + 1) = 8 → Inv192 c fr j r v m →
    (∀ r' ps' m' v', Inv192 c fr 8 r' v' m' → Keep r r' v v' →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 384) r' sp ps' m' v') Goal) →
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 304) r sp ps m v) Goal := by
  induction n with
  | zero =>
    intro j r ps m v hj I cont
    refine iter192 c fr hk j (by omega) r sp ps m v I Goal fun r' ps' m' v' I' K => ?_
    rw [if_neg (by omega)]
    have : j + 1 = 8 := by omega
    rw [this] at I'
    exact cont _ _ _ _ I' K
  | succ n ih =>
    intro j r ps m v hj I cont
    refine iter192 c fr hk j (by omega) r sp ps m v I Goal fun r' ps' m' v' I' K => ?_
    rw [if_pos (by omega)]
    exact ih (j + 1) r' ps' m' v' (by omega) I' fun r'' ps'' m'' v'' I'' K' =>
      cont _ _ _ _ I'' (K.trans K')

theorem loop256 (c : Ctx) (fr : List (BitVec 8)) (hk : c.uk.length = 32) (sp : BitVec 64)
    (Goal : State → Prop) (n : Nat) : ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128), j + n = 6 → Inv256 c fr j r v m →
    (∀ r' ps' m' v', (P c.pl c.ex).CodeLoaded m' →
      (∃ kb, c.Mem m' kb fr ∧ kb.length = 244 ∧ kb.take 240 = (expandedKey c.uk).take 240) →
      r' 2#5 = c.K + BitVec.ofNat 64 240 → r' 12#5 = 14#64 → Keep r r' v v' →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 516) r' sp ps' m' v') Goal) →
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 416) r sp ps m v) Goal := by
  induction n with
  | zero =>
    intro j r ps m v hj I cont
    have h6 : j = 6 := by omega
    refine iter256 c fr hk j (by omega) r sp ps m v I Goal (fun _ _ _ _ h => by omega) ?_
    intro r' ps' m' v' _ hCL hm h2 h12 K
    subst h6
    exact cont _ _ _ _ hCL hm h2 h12 K
  | succ n ih =>
    intro j r ps m v hj I cont
    refine iter256 c fr hk j (by omega) r sp ps m v I Goal ?_ (fun _ _ _ _ h => by omega)
    intro r' ps' m' v' _ I' K
    exact ih (j + 1) r' ps' m' v' (by omega) I' fun r'' ps'' m'' v'' a b d e K' =>
      cont _ _ _ _ a b d e (K.trans K')

/-! ## The initial blocks -/

theorem blk_key (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i + 4 ≤ key.length / 4) : blk key i = (key.drop (4 * i)).take 16 := by
  unfold blk
  rw [W_init key i (by omega), W_init key (i + 1) (by omega), W_init key (i + 2) (by omega),
    W_init key (i + 3) (by omega), show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl,
    List.take_add, List.take_add, List.take_add, List.drop_drop, List.drop_drop, List.drop_drop]
  simp only [List.append_assoc, show 4 * (i + 1) = 4 * i + 4 by omega,
    show 4 * (i + 2) = 4 * i + 4 + 4 by omega, show 4 * (i + 3) = 4 * i + 4 + 4 + 4 by omega]

/-- The 128-bit load of the key at offset `off`. -/
theorem load_uk (c : Ctx) {m : Memory} {kb fr : List (BitVec 8)} (h : c.Mem m kb fr)
    (hk : KeyLenOk c.uk.length) (off : Nat) (ho : 4 * off + 16 ≤ c.uk.length) :
    m.canRead (c.U + BitVec.ofNat 64 (4 * off)) 16 = true ∧
      L16 (m.read128 (c.U + BitVec.ofNat 64 (4 * off))) = blk c.uk off := by
  have r := c.readU h
  refine ⟨canRead_slice r _ _ ho, ?_⟩
  rw [L16_read128 r _ ho, blk_key c.uk hk off (by omega)]

/-! ## The 128-bit tail -/

theorem tail128 (c : Ctx) (hk : c.uk.length = 16) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (I : Inv128 c (saved c.s0) 8 r v m)
    (Goal : State → Prop)
    (cont : ∀ r' ps' m' v', Done c r' m' → Keep r r' v v' →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 516) r' c.F ps' m' v') Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 168) r c.F ps m v) Goal := by
  obtain ⟨_, h2, h3, hv0, _, hv2, hv3, hCL, kb, hm, hkb, htk⟩ := I
  have hk' : KeyLenOk c.uk.length := Or.inl hk
  have hrun := c.hrun
  have hP := c.hP
  obtain ⟨rd, rv⟩ := read_data (c.readD hm) 32 (by omega) _ data0_rc9
  have hA := step128 c.uk hk 8 (by omega) (v 3#5) hv3
  generalize hN : stepW (v 3#5) (evalAesOp .AESE (tbl1 (v 3#5) M1) 0#128 ^^^ rep (rcv 9)) = N at hA
  have hB := step128 c.uk hk 9 (by omega) N hA
  generalize hO : stepW N (evalAesOp .AESE (tbl1 N M1) 0#128 ^^^ rep (rcv 10)) = O at hB
  obtain ⟨w1, kb1, m1', l1, t1⟩ := Ctx.store16 hm (expandedKey c.uk) 128 (v 3#5) hkb (by omega)
    htk (by rw [hv3, blk_slice c.uk hk' _ (by omega)])
  obtain ⟨w2, kb2, m2', l2, t2⟩ := Ctx.store16 m1' (expandedKey c.uk) 144 N l1 (by omega)
    t1 (by rw [hA, blk_slice c.uk hk' _ (by omega)])
  obtain ⟨w3, kb3, m3', l3, t3⟩ := Ctx.store16 m2' (expandedKey c.uk) 160 O l2 (by omega)
    t2 (by rw [hB, blk_slice c.uk hk' _ (by omega)])
  refine Reach.mk hrun (f168 hP hCL) ?_
  rw [ex_ld1_1 _ 3#5 _ 1#5 (by decide) (by rw [h3]; exact rd), pc4, h3, rv]
  refine Reach.mk hrun (f172 hP hCL) ?_
  rw [ex_tbl, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f176 hP hCL) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mkC hrun hCL (f180 hP hCL) fun hCL1 => ?_
  rw [ex_st1_1_post _ _ _ (by decide) (by rw [h2]; exact w1), pc4] at hCL1 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same, h2] at hCL1 ⊢
  refine Reach.mk hrun (f184 hP hCL1) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f188 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f192 hP hCL1) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f196 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f200 hP hCL1) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f204 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f208 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f212 hP hCL1) ?_
  have shl9 : mapSimdLanes true 8 (rep (rcv 9)) (fun x => x <<< 1) = rep (rcv 10) := by
    decide +kernel
  rw [ex_shl1 (rcv 9) _ (by simp (disch := decide) only [upd_ne, upd_same]) shl9, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f216 hP hCL1) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  have e1 : (v 3#5 ^^^ xw (v 3#5) ^^^ xw (xw (v 3#5)) ^^^ xw (xw (xw (v 3#5))) ^^^
      (evalAesOp AesOp.AESE (tbl1 (v 3#5) (v 2#5)) (v 0#5) ^^^ rep (rcv 9))) = N := by
    rw [← hN, hv0, hv2]; rfl
  rw [e1]
  refine Reach.mk hrun (f220 hP hCL1) ?_
  rw [ex_tbl, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f224 hP hCL1) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  have w2' : (m.write128 (c.K + BitVec.ofNat 64 128) (v 3#5)).canWrite
      (c.K + BitVec.ofNat 64 128 + 16#64) 16 = true := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; exact w2
  refine Reach.mkC hrun hCL1 (f228 hP hCL1) fun hCL2 => ?_
  rw [ex_st1_1_post _ _ _ (by decide) (by simp (disch := decide) only [upd_ne, upd_same]; exact w2'),
    pc4] at hCL2 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same] at hCL2 ⊢
  have ea : c.K + BitVec.ofNat 64 128 + 16#64 = c.K + BitVec.ofNat 64 144 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  rw [ea] at hCL2 ⊢
  refine Reach.mk hrun (f232 hP hCL2) ?_
  rw [ex_aes, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f236 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f240 hP hCL2) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f244 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f248 hP hCL2) ?_
  rw [ex_xw _ _ _ (by simp (disch := decide) only [upd_ne, upd_same]; exact hv0), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f252 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f256 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f260 hP hCL2) ?_
  rw [ex_veor, pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  have e2 : (N ^^^ xw N ^^^ xw (xw N) ^^^ xw (xw (xw N)) ^^^
      (evalAesOp AesOp.AESE (tbl1 N (v 2#5)) (v 0#5) ^^^ rep (rcv 10))) = O := by
    rw [← hO, hv0, hv2]; rfl
  rw [e2]
  have w3' : ((m.write128 (c.K + BitVec.ofNat 64 128) (v 3#5)).write128 (c.K + BitVec.ofNat 64 144)
      N).canWrite (c.K + BitVec.ofNat 64 144 + 16#64) 16 = true := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; exact w3
  refine Reach.mkC hrun hCL2 (f264 hP hCL2) fun hCL3 => ?_
  have ea2 : c.K + BitVec.ofNat 64 144 + 16#64 = c.K + BitVec.ofNat 64 160 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  rw [ex_st1_1 _ 2#5 _ 3#5 (by decide) (by simp (disch := decide) only [upd_ne, upd_same]; rw [ea2]; rw [← ea2]; exact w3'),
    pc4] at hCL3 ⊢
  simp (disch := decide) only [mkS_mem, upd_ne, upd_same] at hCL3 ⊢
  rw [ea2] at hCL3 ⊢
  refine Reach.mk hrun (f268 hP hCL3) ?_
  rw [ex_add_imm 2#5 2#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f272 hP hCL3) ?_
  rw [ex_movz32 12#5 (by decide), pc4]
  refine Reach.mk hrun (f276 hP hCL3) ?_
  rw [ex_b]
  have hpc : c.pl.base + BitVec.ofNat 64 (276) + 240#64 = c.pl.base + BitVec.ofNat 64 516 := by
    rw [show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl, add_add_ofNat]
  show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 276 + 240#64) _ _ _ _ _) _
  rw [hpc]
  have eK : c.K + BitVec.ofNat 64 160 + BitVec.zeroExtend 64 80#12 = c.K + BitVec.ofNat 64 240 := by
    rw [show BitVec.zeroExtend 64 80#12 = BitVec.ofNat 64 80 from rfl, add_add_ofNat]
  refine cont _ _ _ _ ⟨?_, ?_, hCL3, kb3, m3', l3, ?_⟩ ⟨?_, ?_⟩
  · simp (disch := decide) only [upd_ne, upd_same]; exact eK
  · simp (disch := decide) only [upd_ne, upd_same]
    simp [rounds, hk]
  · simpa [rounds, hk] using t3
  · intro i h1' h2' h3' h12'
    simp only [upd_ne _ _ h2', upd_ne _ _ h12']
  · intro i hi
    have n : ∀ k : BitVec 5, k.toNat < 7 → i ≠ k := fun k hk e => by subst e; omega
    simp only [upd_ne _ _ (n 6#5 (by decide)), upd_ne _ _ (n 5#5 (by decide)),
      upd_ne _ _ (n 3#5 (by decide)), upd_ne _ _ (n 1#5 (by decide))]

end AesGcmCtAes.SetKey
end

section
/-! # `publicOk` of `aes_v8_set_encrypt_key` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Fips197
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

theorem reloc60 : T.relocAt? 60 = some { off := 60, kind := .adrpHi21, sym := dsym } := by
  unfold T opensslDebianAesGcmCtText CodeBlock.relocAt?; decide +kernel
theorem reloc64 : T.relocAt? (60 + 4) = some { off := 64, kind := .addLo12, sym := dsym } := by
  unfold T opensslDebianAesGcmCtText CodeBlock.relocAt?; decide +kernel
theorem relax60 : T.relaxableAt 60 = true := by
  unfold T opensslDebianAesGcmCtText CodeBlock.relaxableAt CodeBlock.relocAt?; decide +kernel
theorem word60 : T.wordAt 60 = 0x90000003#32 :=
  wordAt_of_slice sl 15 (by unfold words; decide)
theorem word64 : T.wordAt (60 + 4) = 0x91000063#32 :=
  wordAt_of_slice sl 16 (by unfold words; decide)

theorem target60 (pl : Placement) :
    T.target pl { off := 60, kind := .adrpHi21, sym := dsym } = pl.ρ dsym := by
  have h : lookup dsym opensslDebianAesGcmCtText.symbols = none := by
    unfold opensslDebianAesGcmCtText; decide +kernel
  unfold T
  simp [CodeBlock.target, CodeBlock.resolve, h, addSignedAddr]

theorem readReg32_x (s : State) (i : BitVec 5) (hi : i ≠ 31#5) :
    s.readReg32 (.gpr i) = (s.regs.regs i).truncate 32 := by
  simp [State.readReg32, State.readReg64, RegFile.read, hi]

/-- Offsets 20 to 56 for valid arguments, then `adrp`/`add`, the key load and the dispatch up to
the first loop instruction at 88. -/
theorem checks (pl : Placement) (ex : String → Option (State → State)) (s0 : State)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hrun : s0.status = .Running)
    (m : Memory) (hCL : (P pl ex).CodeLoaded m) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (v : BitVec 5 → BitVec 128) (Goal : State → Prop)
    (h0 : r 0#5 ≠ 0#64) (h2 : r 2#5 ≠ 0#64)
    (hps : ps = (AddWithCarry64 (r 0#5) (~~~0#64) true).2)
    (k : ∀ ps', Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 36)
      (upd r 3#5 (~~~1#64)) sp ps' m v) Goal) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 20) r sp ps m v) Goal := by
  refine Reach.mk hrun (f20 hP hCL) ?_
  rw [ex_bcond, hps, z64, decide_eq_false h0, if_neg (by decide), pc4]
  refine Reach.mk hrun (f24 hP hCL) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4]
  refine Reach.mk hrun (f28 hP hCL) ?_
  rw [ex_bcond]
  have e : BitVec.zeroExtend 64 0#12 = (0#64 : BitVec 64) := rfl
  rw [e, z64, decide_eq_false h2, if_neg (by decide), pc4]
  refine Reach.mk hrun (f32 hP hCL) ?_
  rw [ex_movn64 3#5 (by decide), pc4]
  exact k _

theorem imm128 : (BitVec.zeroExtend 64 128#12).truncate 32 = (128#32 : BitVec 32) := rfl
theorem imm256 : (BitVec.zeroExtend 64 256#12).truncate 32 = (256#32 : BitVec 32) := rfl
theorem imm192 : (BitVec.zeroExtend 64 192#12).truncate 32 = (192#32 : BitVec 32) := rfl

/-- Offsets 36 to 112, 288 or 400 for a valid bit count. -/
theorem dispatch (c : Ctx) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (kb : List (BitVec 8)) (v : BitVec 5 → BitVec 128) (hCL : (P c.pl c.ex).CodeLoaded m)
    (hm : c.Mem m kb (saved c.s0)) (hk : KeyLenOk c.uk.length)
    (h1 : (r 1#5).truncate 32 = BitVec.ofNat 32 (8 * c.uk.length)) (h0 : r 0#5 = c.U)
    (hD : c.D = c.pl.ρ dsym) (Goal : State → Prop)
    (k : ∀ ps' (off : Nat), (off = 112 ∧ c.uk.length = 16) ∨ (off = 288 ∧ c.uk.length = 24) ∨
        (off = 400 ∧ c.uk.length = 32) →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 off)
        (upd (upd (upd (upd r 3#5 (c.D + BitVec.ofNat 64 32)) 0#5 (c.U + BitVec.ofNat 64 16)) 1#5
          8#64) 3#5 (c.D + BitVec.ofNat 64 32)) c.F ps' m
        (upd (upd (upd (upd v 0#5 0#128) 3#5 (m.read128 c.U)) 1#5 (rep (rcv 1))) 2#5 M1)) Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 36) r c.F ps m v) Goal := by
  have hrun := c.hrun
  have hP := c.hP
  have cs : c.uk.length = 16 ∨ c.uk.length = 24 ∨ c.uk.length = 32 := hk
  have rU := load_uk c hm hk 0 (by rcases cs with h | h | h <;> omega)
  rw [show c.U + BitVec.ofNat 64 (4 * 0) = c.U from BitVec.add_zero _] at rU
  have rd := c.readD hm
  obtain ⟨rd1, rv1⟩ := read_data rd 0 (by omega) _ data0_rc1
  obtain ⟨rd2, rv2⟩ := read_data rd 16 (by omega) _ data0_M1
  rw [show c.D + BitVec.ofNat 64 0 = c.D from BitVec.add_zero _] at rd1 rv1
  have rd12 : m.canRead c.D 32 = true := by
    have := canRead_slice rd 0 32 (by rw [data0_length]; omega)
    rwa [show c.D + BitVec.ofNat 64 0 = c.D from BitVec.add_zero _] at this
  have c1 : ConditionHolds .LT (AddWithCarry32 (BitVec.ofNat 32 (8 * c.uk.length))
      (~~~(128#32)) true).2 = false := by
    rw [lt_cmp32]; rcases cs with h | h | h <;> rw [h] <;> decide
  have c2 : ConditionHolds .GT (AddWithCarry32 (BitVec.ofNat 32 (8 * c.uk.length))
      (~~~(256#32)) true).2 = false := by
    rw [gt_cmp32]; rcases cs with h | h | h <;> rw [h] <;> decide
  refine Reach.mk hrun (f36 hP hCL) ?_
  rw [ex_cmp32 1#5 (by decide), pc4, h1, imm128]
  refine Reach.mk hrun (f40 hP hCL) ?_
  rw [ex_bcond, c1, if_neg (by decide), pc4]
  refine Reach.mk hrun (f44 hP hCL) ?_
  rw [ex_cmp32 1#5 (by decide), pc4, h1, imm256]
  refine Reach.mk hrun (f48 hP hCL) ?_
  rw [ex_bcond, c2, if_neg (by decide), pc4]
  refine Reach.mk hrun (f52 hP hCL) ?_
  rw [ex_tst32 1#5 (by decide), pc4, h1]
  refine Reach.mk hrun (f56 hP hCL) ?_
  rw [ex_bcond]
  have c3 : (((BitVec.ofNat 32 (8 * c.uk.length)).zeroExtend 64 &&& 0x0000003f0000003f#64).truncate 32
      == 0#32) = true := by
    rcases cs with h | h | h <;> rw [h] <;> decide
  have c3' : ∀ n g, ConditionHolds .NE { n := n, z := true, c := false, v := g } = false := by
    intro _ _; rfl
  rw [c3, c3', if_neg (by decide), pc4]
  refine adrp_add hP reloc60 reloc64 relax60 word60 word64 (n := 3#5) (by decide) hrun hCL ?_
  rw [target60, ← hD]
  refine Reach.mk hrun (f68 hP hCL) ?_
  rw [ex_cmp32 1#5 (by decide), pc4]
  have h1' : (upd r 3#5 c.D 1#5).truncate 32 = BitVec.ofNat 32 (8 * c.uk.length) := by
    rw [upd_ne _ _ (by decide)]; exact h1
  rw [h1', imm192]
  refine Reach.mk hrun (f72 hP hCL) ?_
  rw [ex_veor, pc4, BitVec.xor_self]
  have a0 : upd r 3#5 c.D 0#5 = c.U := by rw [upd_ne _ _ (by decide)]; exact h0
  refine Reach.mk hrun (f76 hP hCL) ?_
  rw [ex_ld1_1_post _ 0#5 3#5 (by decide) (by rw [a0]; exact rU.1), pc4, a0]
  refine Reach.mk hrun (f80 hP hCL) ?_
  rw [ex_movz32 1#5 (by decide), pc4]
  have a3 : upd (upd (upd r 3#5 c.D) 0#5 (c.U + 16#64)) 1#5
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 8#16))) 3#5 = c.D := by
    simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (f84 hP hCL) ?_
  rw [ex_ld1_2_post _ 3#5 1#5 (by decide) (by rw [a3]; exact rd12), pc4, a3]
  have rv2' : m.read128 (c.D + 16#64) = M1 := rv2
  have t1 : (1#5 + 1#5 : BitVec 5) = 2#5 := rfl
  have e8 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 8#16)) = (8#64 : BitVec 64) :=
    rfl
  rw [rv1, rv2', t1, e8]
  have er : upd (upd (upd (upd r 3#5 c.D) 0#5 (c.U + 16#64)) 1#5 8#64) 3#5 (c.D + 32#64) =
      upd (upd (upd (upd r 3#5 (c.D + BitVec.ofNat 64 32)) 0#5 (c.U + BitVec.ofNat 64 16)) 1#5
          8#64) 3#5 (c.D + BitVec.ofNat 64 32) := by
    funext i; simp only [upd]
    by_cases h3 : i = 3#5
    · simp [h3]
    · by_cases h1 : i = 1#5
      · simp [h1]
      · by_cases h0 : i = 0#5
        · simp [h0]
        · simp [h3, h1, h0]
  rw [er]
  have c4 : ∀ l, l = 16 ∨ l = 24 ∨ l = 32 →
      ConditionHolds .LT (AddWithCarry32 (BitVec.ofNat 32 (8 * l)) (~~~(192#32)) true).2 =
        decide (l = 16) := by
    intro l hl; rw [lt_cmp32]; rcases hl with h | h | h <;> subst h <;> decide
  have c5 : ∀ l, l = 16 ∨ l = 24 ∨ l = 32 →
      ConditionHolds .EQ (AddWithCarry32 (BitVec.ofNat 32 (8 * l)) (~~~(192#32)) true).2 =
        decide (l = 24) := by
    intro l hl; rcases hl with h | h | h <;> subst h <;> decide
  refine Reach.mk hrun (f88 hP hCL) ?_
  rw [ex_bcond, c4 _ cs]
  by_cases l16 : c.uk.length = 16
  · rw [decide_eq_true l16, if_pos rfl]
    have : c.pl.base + BitVec.ofNat 64 (88) + 24#64 = c.pl.base + BitVec.ofNat 64 112 := by
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_add_ofNat]
    show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 88 + 24#64) _ _ _ _ _) _
    rw [this]
    exact k _ 112 (Or.inl ⟨rfl, l16⟩)
  rw [decide_eq_false l16, if_neg (by decide)]
  show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 88 + 4#64) _ _ _ _ _) _
  rw [pc4]
  refine Reach.mk hrun (f92 hP hCL) ?_
  rw [ex_bcond, c5 _ cs]
  by_cases l24 : c.uk.length = 24
  · rw [decide_eq_true l24, if_pos rfl]
    have : c.pl.base + BitVec.ofNat 64 (92) + 196#64 = c.pl.base + BitVec.ofNat 64 288 := by
      rw [show (196#64 : BitVec 64) = BitVec.ofNat 64 196 from rfl, add_add_ofNat]
    show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 92 + 196#64) _ _ _ _ _) _
    rw [this]
    exact k _ 288 (Or.inr (Or.inl ⟨rfl, l24⟩))
  rw [decide_eq_false l24, if_neg (by decide)]
  show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 92 + 4#64) _ _ _ _ _) _
  rw [pc4]
  refine Reach.mk hrun (f96 hP hCL) ?_
  rw [ex_b]
  have : c.pl.base + BitVec.ofNat 64 (96) + 304#64 = c.pl.base + BitVec.ofNat 64 400 := by
    rw [show (304#64 : BitVec 64) = BitVec.ofNat 64 304 from rfl, add_add_ofNat]
  show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 96 + 304#64) _ _ _ _ _) _
  rw [this]
  exact k _ 400 (Or.inr (Or.inr ⟨rfl, by omega⟩))

/-- Offsets 112, 288 or 400 to the stores' end at 516. -/
theorem body (c : Ctx) (off : Nat)
    (ho : (off = 112 ∧ c.uk.length = 16) ∨ (off = 288 ∧ c.uk.length = 24) ∨
      (off = 400 ∧ c.uk.length = 32))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (kb : List (BitVec 8)) (hCL : (P c.pl c.ex).CodeLoaded m) (hm : c.Mem m kb (saved c.s0))
    (hkb : kb.length = 244)
    (r0 : r 0#5 = c.U + BitVec.ofNat 64 16) (r1 : r 1#5 = 8#64) (r2 : r 2#5 = c.K)
    (r3 : r 3#5 = c.D + BitVec.ofNat 64 32) (v0 : v 0#5 = 0#128) (v1 : v 1#5 = rep (rcv 1))
    (v2 : v 2#5 = M1) (v3 : v 3#5 = m.read128 c.U) (Goal : State → Prop)
    (k : ∀ r' ps' m' v', Done c r' m' → (∀ i : BitVec 5, 19 ≤ i.toNat → r' i = r i) →
      (∀ i : BitVec 5, 7 ≤ i.toNat → v' i = v i) →
      Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 516) r' c.F ps' m' v') Goal) :
    Reach (P c.pl c.ex) (mkS c.s0 (c.pl.base + BitVec.ofNat 64 off) r c.F ps m v) Goal := by
  have hrun := c.hrun
  have hP := c.hP
  rcases ho with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · -- AES-128
    have hk' : KeyLenOk c.uk.length := Or.inl hk
    have rU := load_uk c hm hk' 0 (by omega)
    rw [show c.U + BitVec.ofNat 64 (4 * 0) = c.U from BitVec.add_zero _] at rU
    have I : Inv128 c (saved c.s0) 0 r v m := by
      refine ⟨r1, by rw [r2]; exact (BitVec.add_zero _).symm, r3, v0, fun _ => v1, v2,
        by rw [v3]; exact rU.2, hCL, kb, hm, hkb, by simp⟩
    refine loop128 c (saved c.s0) hk c.F Goal 7 0 r ps m v rfl I fun r' ps' m' v' I' K => ?_
    refine tail128 c hk r' ps' m' v' I' Goal fun r'' ps'' m'' v'' d K' => ?_
    have K2 := K.trans K'
    have n : ∀ i : BitVec 5, 19 ≤ i.toNat → ∀ k : BitVec 5, k.toNat < 19 → i ≠ k :=
      fun i hi k hk e => by subst e; omega
    exact k _ _ _ _ d (fun i hi => K2.1 i (n i hi _ (by decide)) (n i hi _ (by decide))
      (n i hi _ (by decide)) (n i hi _ (by decide))) K2.2
  · -- AES-192
    have hk' : KeyLenOk c.uk.length := Or.inr (Or.inl hk)
    have rU := load_uk c hm hk' 0 (by omega)
    rw [show c.U + BitVec.ofNat 64 (4 * 0) = c.U from BitVec.add_zero _] at rU
    have rd := c.readU hm
    have c8 : m.canRead (c.U + BitVec.ofNat 64 16) 8 = true := canRead_slice rd 16 8 (by omega)
    have hv4 : L16 (zx (m.read64 (c.U + BitVec.ofNat 64 16))) =
        W c.uk 4 ++ W c.uk 5 ++ List.replicate 8 0#8 := by
      have lo : (L16 (zx (m.read64 (c.U + BitVec.ofNat 64 16)))) =
          (c.uk.drop 16).take 8 ++ List.replicate 8 0#8 := by
        apply List.ext_getElem (by simp [L16]; omega)
        intro j h1 h2
        have hj : j < 16 := by simpa [L16] using h1
        simp only [L16, List.getElem_map, List.getElem_range]
        by_cases h : j < 8
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_take, List.getElem_drop]
          rw [← read64_of rd 16 (by omega) j h]
          unfold zx
          apply BitVec.eq_of_getLsbD_eq; intro q hq
          simp only [BitVec.getLsbD_extractLsb', hq, decide_true, Bool.true_and,
            BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show 8 * j + q < 128 by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_replicate]
          unfold zx
          apply BitVec.eq_of_getLsbD_eq; intro q hq
          simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
          rw [BitVec.getLsbD_of_ge (m.read64 (c.U + BitVec.ofNat 64 16)) (8 * j + q) (by omega)]
          simp
      have t8 : ∀ l : List (BitVec 8), l.take 8 = l.take 4 ++ (l.drop 4).take 4 :=
        fun l => List.take_add (i := 4) (j := 4) (l := l)
      rw [lo, W_init c.uk 4 (by omega), W_init c.uk 5 (by omega), t8, List.drop_drop]
    obtain ⟨w0, kb0, m0, l0, t0⟩ := Ctx.store16 hm (expandedKey c.uk) 0 (v 3#5) hkb (by omega)
      (by simp) (by rw [v3, rU.2, blk_slice c.uk hk' _ (by omega)])
    rw [show c.K + BitVec.ofNat 64 0 = c.K from BitVec.add_zero _] at w0 m0
    refine Reach.mk hrun (f288 hP hCL) ?_
    rw [ex_ld1_8_post _ 0#5 4#5 (by decide) (by rw [r0]; exact c8), pc4, r0]
    refine Reach.mk hrun (f292 hP hCL) ?_
    rw [ex_movi8, pc4]
    have a2 : upd r 0#5 (c.U + BitVec.ofNat 64 16 + 8#64) 2#5 = c.K := by
      rw [upd_ne _ _ (by decide)]; exact r2
    refine Reach.mkC hrun hCL (f296 hP hCL) fun hCL1 => ?_
    rw [ex_st1_1_post _ 2#5 3#5 (by decide) (by rw [a2]; exact w0), pc4, a2] at hCL1 ⊢
    simp (disch := decide) only [mkS_mem, upd_ne, upd_same] at hCL1 ⊢
    refine Reach.mk hrun (f300 hP hCL1) ?_
    rw [ex_sub16 (by simp (disch := decide) only [upd_ne, upd_same]; rw [v2])
      (by simp (disch := decide) only [upd_ne, upd_same]), pc4]
    have I : Inv192 c (saved c.s0) 0 (upd (upd r 0#5 (c.U + BitVec.ofNat 64 16 + 8#64)) 2#5
        (c.K + 16#64)) (upd (upd (upd v 4#5 (zx (m.read64 (c.U + BitVec.ofNat 64 16)))) 6#5
          (rep 0x08080808#32)) 2#5 (rep 0x04070605#32)) (m.write128 c.K (v 3#5)) := by
      refine ⟨?_, ?_, ?_, fun _ => ?_, ?_, ?_, fun _ => ⟨List.replicate 8 0#8, by simp, ?_⟩, hCL1,
        kb0, m0, l0, by simpa using t0⟩
      · simp (disch := decide) only [upd_ne, upd_same]; exact r1
      · simp (disch := decide) only [upd_ne, upd_same]
      · simp (disch := decide) only [upd_ne, upd_same]; exact v0
      · simp (disch := decide) only [upd_ne, upd_same]; exact v1
      · simp (disch := decide) only [upd_ne, upd_same]
      · simp (disch := decide) only [upd_ne, upd_same]; rw [v3]; exact rU.2
      · simp (disch := decide) only [upd_ne, upd_same]; exact hv4
    refine loop192 c (saved c.s0) hk c.F Goal 7 0 _ _ _ _ rfl I fun r' ps' m' v' I' K => ?_
    obtain ⟨_, h2', _, _, _, _, _, hCL2, kb', hm', hkb', htk'⟩ := I'
    refine Reach.mk hrun (f384 hP hCL2) ?_
    rw [ex_movz32 12#5 (by decide), pc4]
    refine Reach.mk hrun (f388 hP hCL2) ?_
    rw [ex_add_imm 2#5 2#5 (by decide) (by decide), pc4]
    refine Reach.mk hrun (f392 hP hCL2) ?_
    rw [ex_b]
    have : c.pl.base + BitVec.ofNat 64 (392) + 124#64 = c.pl.base + BitVec.ofNat 64 516 := by
      rw [show (124#64 : BitVec 64) = BitVec.ofNat 64 124 from rfl, add_add_ofNat]
    show Reach _ (mkS _ (c.pl.base + BitVec.ofNat 64 392 + 124#64) _ _ _ _ _) _
    rw [this]
    refine k _ _ _ _ ⟨?_, ?_, hCL2, kb', hm', hkb', ?_⟩ ?_ ?_
    · simp (disch := decide) only [upd_ne, upd_same]; rw [h2']
      rw [show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl, add_add_ofNat]
    · simp (disch := decide) only [upd_ne, upd_same]
      simp [rounds, hk]
    · simpa [rounds, hk] using htk'
    · intro i hi
      have n : ∀ k : BitVec 5, k.toNat < 19 → i ≠ k := fun k hk e => by subst e; omega
      simp only [upd_ne _ _ (n 2#5 (by decide)), upd_ne _ _ (n 12#5 (by decide))]
      rw [K.1 i (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide))]
      simp only [upd_ne _ _ (n 2#5 (by decide)), upd_ne _ _ (n 0#5 (by decide))]
    · intro i hi
      have n : ∀ k : BitVec 5, k.toNat < 7 → i ≠ k := fun k hk e => by subst e; omega
      rw [K.2 i hi]
      simp only [upd_ne _ _ (n 6#5 (by decide)), upd_ne _ _ (n 4#5 (by decide)),
        upd_ne _ _ (n 2#5 (by decide))]
  · -- AES-256
    have hk' : KeyLenOk c.uk.length := Or.inr (Or.inr hk)
    have rU := load_uk c hm hk' 0 (by omega)
    rw [show c.U + BitVec.ofNat 64 (4 * 0) = c.U from BitVec.add_zero _] at rU
    have rU4 := load_uk c hm hk' 4 (by omega)
    obtain ⟨w0, kb0, m0, l0, t0⟩ := Ctx.store16 hm (expandedKey c.uk) 0 (v 3#5) hkb (by omega)
      (by simp) (by rw [v3, rU.2, blk_slice c.uk hk' _ (by omega)])
    rw [show c.K + BitVec.ofNat 64 0 = c.K from BitVec.add_zero _] at w0 m0
    refine Reach.mk hrun (f400 hP hCL) ?_
    rw [ex_ld1_1 _ 0#5 _ 4#5 (by decide) (by rw [r0]; exact rU4.1), pc4, r0]
    refine Reach.mk hrun (f404 hP hCL) ?_
    rw [ex_movz32 1#5 (by decide), pc4]
    refine Reach.mk hrun (f408 hP hCL) ?_
    rw [ex_movz32 12#5 (by decide), pc4]
    have a2 : upd (upd r 1#5 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 7#16))))
        12#5 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 14#16))) 2#5 = c.K := by
      simp (disch := decide) only [upd_ne]; exact r2
    refine Reach.mkC hrun hCL (f412 hP hCL) fun hCL1 => ?_
    rw [ex_st1_1_post _ 2#5 3#5 (by decide) (by rw [a2]; exact w0), pc4, a2] at hCL1 ⊢
    simp (disch := decide) only [mkS_mem, upd_ne, upd_same] at hCL1 ⊢
    have I : Inv256 c (saved c.s0) 0 (upd (upd (upd r 1#5
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 7#16)))) 12#5
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 14#16)))) 2#5 (c.K + 16#64))
        (upd v 4#5 (m.read128 (c.U + BitVec.ofNat 64 16))) (m.write128 c.K (v 3#5)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCL1, kb0, m0, l0, by simpa using t0⟩
      · simp (disch := decide) only [upd_ne, upd_same]; rfl
      · simp (disch := decide) only [upd_ne, upd_same]; try rfl
      · simp (disch := decide) only [upd_ne, upd_same]; rfl
      · simp (disch := decide) only [upd_ne]; exact v0
      · simp (disch := decide) only [upd_ne]; exact v1
      · simp (disch := decide) only [upd_ne]; exact v2
      · simp (disch := decide) only [upd_ne]; rw [v3]; exact rU.2
      · simp (disch := decide) only [upd_same]; exact rU4.2
    refine loop256 c (saved c.s0) hk c.F Goal 6 0 _ _ _ _ rfl I fun r' ps' m' v' hCL2 hm2 h2' h12' K => ?_
    obtain ⟨kb', hm', hkb', htk'⟩ := hm2
    refine k _ _ _ _ ⟨h2', ?_, hCL2, kb', hm', hkb', ?_⟩ ?_ ?_
    · rw [h12']; simp [rounds, hk]
    · simpa [rounds, hk] using htk'
    · intro i hi
      have n : ∀ k : BitVec 5, k.toNat < 19 → i ≠ k := fun k hk e => by subst e; omega
      rw [K.1 i (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide))]
      simp only [upd_ne _ _ (n 1#5 (by decide)), upd_ne _ _ (n 12#5 (by decide)),
        upd_ne _ _ (n 2#5 (by decide))]
    · intro i hi
      have n : ∀ k : BitVec 5, k.toNat < 7 → i ≠ k := fun k hk e => by subst e; omega
      rw [K.2 i hi]
      simp only [upd_ne _ _ (n 4#5 (by decide))]

end AesGcmCtAes.SetKey
end

section
/-! # The theorem -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj  AesGcmDebianCt AesGcmDebian.Fips197
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk KeySchedOk setKeySpec setKeyBadBitsSpec setKeyNullSpec)
open AesGcmDebian.Fips197 (KeyLenOk)

theorem sp_al {s0 : State} (h : s0.spAligned = true) : (s0.sp &&& 0b1111#64) = 0#64 := by
  simpa [State.spAligned] using h

/-- `m ⊨ (spec.pre ∗ dataInit) ∗ R` with the pure part and the frame separated. -/
theorem split_pre {m : Memory} {φ : Prop} {A Fr D R : SepProp}
    (h : m ⊨ ((⌜φ⌝ ∗ A ∗ Fr) ∗ D) ∗ R) : φ ∧ m ⊨ Fr ∗ A ∗ D ∗ R := by
  have h' : m ⊨ ⌜φ⌝ ∗ (Fr ∗ A ∗ D ∗ R) := Satisfies.of_eq h (by ac_rfl)
  exact sat_pure_sep.mp h'

theorem split_pre2 {m : Memory} {φ : Prop} {Fr D R : SepProp}
    (h : m ⊨ ((⌜φ⌝ ∗ Fr) ∗ D) ∗ R) : φ ∧ m ⊨ Fr ∗ D ∗ R := by
  have h' : m ⊨ ⌜φ⌝ ∗ (Fr ∗ D ∗ R) := Satisfies.of_eq h (by ac_rfl)
  exact sat_pure_sep.mp h'

theorem frame_close {m : Memory} {F : BitVec 64} {bs : List (BitVec 8)} {H : SepProp}
    (hl : bs.length = 16) (h : m ⊨ (F ↦ₛ bs) ∗ H) : m ⊨ memRegion F 16 ∗ H := by
  have := sat_sep_mono h (bytes_entails_memRegion F bs)
  rwa [hl] at this

theorem valid (pl : Placement) (ex : String → Option (State → State)) (env : EnvOk pl ex) :
    WalkOk (withDataCt pl setKeySpec) "aes_v8_set_encrypt_key" pl ex := by
  intro g R s0 hpc hrun hpre hal hCL
  obtain ⟨ro, uk, ks⟩ := g
  have hfa : opensslDebianAesGcmCtLib.fnAddr pl "aes_v8_set_encrypt_key" = pl.base + BitVec.ofNat 64 0 :=
    fnAddr_of (by unfold opensslDebianAesGcmCtText; decide +kernel)
  have p : Pre pl ex s0 := ⟨env, hpc.trans hfa, hrun, sp_al hal⟩
  have hP := placeable env
  simp only [withDataCt, setKeySpec] at hpre
  rw [dataInit_eq] at hpre
  have hpre' : s0.mem ⊨ ((⌜KeyLenOk uk.length ∧ (s0.readReg32 .x1).toNat = 8 * uk.length ∧
      ks.length = 244 ∧ s0.readReg64 .x0 ≠ 0 ∧ s0.readReg64 .x2 ≠ 0⌝ ∗
      (bytesIn ro (s0.readReg64 .x0) uk ∗ (s0.readReg64 .x2 ↦ₛ ks)) ∗
      memRegion (s0.sp - 16#64) 16) ∗ ((pl.ρ dsym ↦ᵣ data0) ∗ dataRest pl)) ∗ R :=
    Satisfies.of_eq hpre (by simp only [sepConj_assoc]; try rfl)
  obtain ⟨⟨hk, hx1, hks, hx0, hx2⟩, hm⟩ := split_pre hpre'
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := readGpr_eq s0 0#5 (by decide)
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := readGpr_eq s0 2#5 (by decide)
  have e1 : (s0.regs.regs 1#5).truncate 32 = BitVec.ofNat 32 (8 * uk.length) := by
    have : s0.readReg32 .x1 = (s0.regs.regs 1#5).truncate 32 := readReg32_x s0 1#5 (by decide)
    rw [this] at hx1
    apply BitVec.eq_of_toNat_eq
    rw [hx1, BitVec.toNat_ofNat]
    have : 8 * uk.length < 2 ^ 32 := by rcases hk with h | h | h <;> omega
    omega
  rw [e0] at hx0 hm
  rw [e2] at hx2 hm
  refine prologue p hCL _ hm _ fun m1 hCL1 hm1 => ?_
  let c : Ctx := {
    pl := pl, ex := ex, s0 := s0, hP := hP, hrun := hrun, U := s0.regs.regs 0#5,
    K := s0.regs.regs 2#5, F := s0.sp - 16#64, D := pl.ρ dsym, ro := ro, uk := uk,
    Q := dataRest pl ∗ R }
  have cm : c.Mem m1 ks (saved s0) := by
    unfold Ctx.Mem Ctx.Rest
    exact Satisfies.of_eq hm1 (by simp only [c, sepConj_assoc]; ac_rfl)
  have a0 : upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64) 0#5 = s0.regs.regs 0#5 := by
    simp (disch := decide) only [upd_ne]
  have a2 : upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64) 2#5 = s0.regs.regs 2#5 := by
    simp (disch := decide) only [upd_ne]
  refine checks pl ex s0 hP hrun m1 hCL1 _ _ _ _ _ (by rw [a0]; exact hx0) (by rw [a2]; exact hx2)
    (by rw [a0]) fun ps' => ?_
  refine dispatch c _ _ m1 ks _ hCL1 cm hk (by simp (disch := decide) only [upd_ne]; exact e1)
    (by simp (disch := decide) only [upd_ne]; rfl) rfl _ fun ps'' off ho => ?_
  refine body c off ho _ _ _ _ ks hCL1 cm hks (by simp (disch := decide) only [upd_ne, upd_same]; try rfl)
    (by simp (disch := decide) only [upd_ne, upd_same])
    (by simp (disch := decide) only [upd_ne]; rfl)
    (by simp (disch := decide) only [upd_ne, upd_same]; try rfl)
    (by simp (disch := decide) only [upd_ne, upd_same])
    (by simp (disch := decide) only [upd_ne, upd_same])
    (by simp (disch := decide) only [upd_same])
    (by simp (disch := decide) only [upd_ne, upd_same]) _ fun r' ps3 m' v' d hr hv => ?_
  have hs : Saved s0 r' v' := by
    refine ⟨fun i hi h29 => ?_, fun i hi => ?_⟩
    · have n : ∀ k : BitVec 5, k.toNat < 19 → i ≠ k := fun k hk e => by subst e; omega
      rw [hr i hi]
      simp only [upd_ne _ _ (n 3#5 (by decide)), upd_ne _ _ (n 1#5 (by decide)),
        upd_ne _ _ (n 0#5 (by decide)), upd_ne _ _ h29]
    · have n : ∀ k : BitVec 5, k.toNat < 8 → i ≠ k := fun k hk e => by subst e; omega
      rw [hv i (by omega)]
      simp only [upd_ne _ _ (n 2#5 (by decide)), upd_ne _ _ (n 1#5 (by decide)),
        upd_ne _ _ (n 3#5 (by decide)), upd_ne _ _ (n 0#5 (by decide))]
  have h30 : r' 30#5 = s0.regs.regs 30#5 := hs.1 30#5 (by decide) (by decide)
  refine epilogue c r' ps3 m' v' d hs h30 rfl (sp_al hal) hk _ fun m'' kb r'' cm' ok hs' ps4 => ?_
  refine outcome_of _ _ _ s0 hrun r'' ps4 m'' v' 0#64 hs' ?_
  have w0 : (mkS s0 (s0.regs.regs 30#5) (upd (upd r'' 0#5 0#64) 29#5 (s0.regs.regs 29#5)) s0.sp ps4
      m'' v').readReg32 .x0 = 0#32 := by
    have : (mkS s0 (s0.regs.regs 30#5) (upd (upd r'' 0#5 0#64) 29#5 (s0.regs.regs 29#5)) s0.sp ps4
        m'' v').readReg32 .x0 = ((upd (upd r'' 0#5 0#64) 29#5 (s0.regs.regs 29#5)) 0#5).truncate 32 :=
      readReg32_x _ 0#5 (by decide)
    rw [this, upd_ne _ _ (by decide), upd_same]; rfl
  unfold Ctx.Mem Ctx.Rest at cm'
  have f := frame_close (saved_length s0) (Satisfies.of_eq cm' (show _ =
    (c.F ↦ₛ saved c.s0) ∗ (c.K ↦ₛ kb) ∗ bytesIn c.ro c.U c.uk ∗ (c.D ↦ᵣ data0) ∗ c.Q by ac_rfl))
  have f2 : m'' ⊨ (c.K ↦ₛ kb) ∗ (memRegion c.F 16 ∗ bytesIn c.ro c.U c.uk ∗ (c.D ↦ᵣ data0) ∗ c.Q) :=
    Satisfies.of_eq f (by ac_rfl)
  have ent : (c.K ↦ₛ kb) ⊢ (∃∗ ks' : List (BitVec 8), ⌜KeySchedOk uk ks'⌝ ∗ (c.K ↦ₛ ks')) := by
    intro h hh
    exact ⟨kb, pure_sepConj_holds.mpr ⟨ok, hh⟩⟩
  have f3 := sat_sep_mono f2 ent
  simp only [withDataCt, setKeySpec]
  rw [dataInit_eq]
  have ex0 : s0.readReg64 .x0 = c.U := e0
  have ex2 : s0.readReg64 .x2 = c.K := e2
  rw [ex0, ex2]
  have goal : m'' ⊨ ⌜(mkS s0 (s0.regs.regs 30#5) (upd (upd r'' 0#5 0#64) 29#5 (s0.regs.regs 29#5))
        s0.sp ps4 m'' v').readReg32 .x0 = 0#32⌝ ∗ (bytesIn ro c.U uk ∗
        (∃∗ ks' : List (BitVec 8), ⌜KeySchedOk uk ks'⌝ ∗ (c.K ↦ₛ ks')) ∗ memRegion c.F 16 ∗
        (pl.ρ dsym ↦ᵣ data0) ∗ dataRest pl ∗ R) :=
    sat_pure_sep.mpr ⟨w0, Satisfies.of_eq f3 (by simp only [c]; ac_rfl)⟩
  exact Satisfies.of_eq goal (by simp only [sepConj_assoc]; rfl)

/-- The error returns: from offset 524 with `x3` the code. -/
theorem error_out {α : Type} (spec : Spec α) (g : α) (R : SepProp) (s0 : State)
    (pl : Placement) (ex : String → Option (State → State)) (env : EnvOk pl ex)
    (hrun : s0.status = .Running) (hal : (s0.sp &&& 0b1111#64) = 0#64)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (H : SepProp)
    (hCL : (P pl ex).CodeLoaded m) (hm : m ⊨ ((s0.sp - 16#64) ↦ₛ saved s0) ∗ H)
    (hr : ∀ i : BitVec 5, i ≠ 3#5 → i ≠ 29#5 → r i = s0.regs.regs i)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = (r 3#5).truncate 32 →
      sf.mem = m → sf.sp = s0.sp → m ⊨ spec.post g s0 sf ∗ R) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 524) r (s0.sp - 16#64) ps m s0.vregs.regs)
      (fun sf => SubroutineOutcome spec g R s0 sf) := by
  let c : Ctx := {
    pl := pl, ex := ex, s0 := s0, hP := placeable env, hrun := hrun, U := 0, K := 0,
    F := s0.sp - 16#64, D := 0, ro := true, uk := [], Q := emp }
  refine exit524 c r ps m s0.vregs.regs hCL H hm rfl hal (hr _ (by decide) (by decide)) _ ?_
  have hs : Saved s0 r s0.vregs.regs := by
    refine ⟨fun i hi h29 => hr i (fun e => by subst e; simp at hi) h29, fun _ _ => rfl⟩
  refine outcome_of spec g R s0 hrun r ps m s0.vregs.regs (r 3#5) hs (hpost _ ?_ rfl rfl)
  have : (mkS s0 (s0.regs.regs 30#5) (upd (upd r 0#5 (r 3#5)) 29#5 (s0.regs.regs 29#5)) s0.sp ps m
      s0.vregs.regs).readReg32 .x0 =
      ((upd (upd r 0#5 (r 3#5)) 29#5 (s0.regs.regs 29#5)) 0#5).truncate 32 :=
    readReg32_x _ 0#5 (by decide)
  rw [this, upd_ne _ _ (by decide), upd_same]

theorem null (pl : Placement) (ex : String → Option (State → State)) (env : EnvOk pl ex) :
    WalkOk (withDataCt pl setKeyNullSpec) "aes_v8_set_encrypt_key" pl ex := by
  intro g R s0 hpc hrun hpre hal hCL
  have hfa : opensslDebianAesGcmCtLib.fnAddr pl "aes_v8_set_encrypt_key" = pl.base + BitVec.ofNat 64 0 :=
    fnAddr_of (by unfold opensslDebianAesGcmCtText; decide +kernel)
  have p : Pre pl ex s0 := ⟨env, hpc.trans hfa, hrun, sp_al hal⟩
  have hP := placeable env
  simp only [withDataCt, setKeyNullSpec] at hpre
  have hpre' : s0.mem ⊨ ((⌜s0.readReg64 .x0 = 0 ∨ s0.readReg64 .x2 = 0⌝ ∗
      memRegion (s0.sp - 16#64) 16) ∗ opensslDebianAesGcmCtLib.dataInit pl) ∗ R := hpre
  obtain ⟨hz, hm⟩ := split_pre2 hpre'
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := readGpr_eq s0 0#5 (by decide)
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := readGpr_eq s0 2#5 (by decide)
  rw [e0, e2] at hz
  refine prologue p hCL _ hm _ fun m1 hCL1 hm1 => ?_
  have a0 : upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64) 0#5 = s0.regs.regs 0#5 := by
    simp (disch := decide) only [upd_ne]
  have a2 : upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64) 2#5 = s0.regs.regs 2#5 := by
    simp (disch := decide) only [upd_ne]
  have fin : ∀ (r : BitVec 5 → BitVec 64) (ps : PState), r 3#5 = ~~~0#64 →
      (∀ i : BitVec 5, i ≠ 3#5 → i ≠ 29#5 → r i = s0.regs.regs i) →
      Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 524) r (s0.sp - 16#64) ps m1 s0.vregs.regs)
        (fun sf => SubroutineOutcome (withDataCt pl setKeyNullSpec) g R s0 sf) := by
    intro r ps h3 hr
    refine error_out _ g R s0 pl ex env hrun (sp_al hal) r ps m1 _ hCL1 hm1 hr ?_
    intro sf hw hmem hsp
    simp only [withDataCt, setKeyNullSpec]
    have f := frame_close (saved_length s0) hm1
    have w : sf.readReg32 .x0 = 0xffffffff#32 := by rw [hw, h3]; rfl
    have g2 : m1 ⊨ ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗ (memRegion (s0.sp - 16#64) 16 ∗
        opensslDebianAesGcmCtLib.dataInit pl ∗ R) := sat_pure_sep.mpr ⟨w, f⟩
    exact Satisfies.of_eq g2 (by simp only [sepConj_assoc]; try rfl)
  have r3 : upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64) 3#5 = ~~~0#64 := upd_same _ _ _
  have rr : ∀ i : BitVec 5, i ≠ 3#5 → i ≠ 29#5 →
      upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64) i = s0.regs.regs i :=
    fun i h3 h29 => by rw [upd_ne _ _ h3, upd_ne _ _ h29]
  refine Reach.mk hrun (f20 hP hCL1) ?_
  rw [ex_bcond, z64]
  by_cases h0 : s0.regs.regs 0#5 = 0#64
  · rw [decide_eq_true h0, if_pos rfl,
      show (504#64 : BitVec 64) = BitVec.ofNat 64 504 from rfl, add_add_ofNat]
    exact fin _ _ r3 rr
  rw [decide_eq_false h0, if_neg (by decide), pc4]
  have h2 : s0.regs.regs 2#5 = 0#64 := by
    rcases hz with h | h
    · exact absurd h h0
    · exact h
  refine Reach.mk hrun (f24 hP hCL1) ?_
  rw [ex_cmp_imm 2#5 (by decide), pc4]
  refine Reach.mk hrun (f28 hP hCL1) ?_
  have e : BitVec.zeroExtend 64 0#12 = (0#64 : BitVec 64) := rfl
  rw [ex_bcond, e, a2, z64, decide_eq_true h2, if_pos rfl,
    show (496#64 : BitVec 64) = BitVec.ofNat 64 496 from rfl, add_add_ofNat]
  exact fin _ _ r3 rr

theorem badbits (pl : Placement) (ex : String → Option (State → State)) (env : EnvOk pl ex) :
    WalkOk (withDataCt pl setKeyBadBitsSpec) "aes_v8_set_encrypt_key" pl ex := by
  intro g R s0 hpc hrun hpre hal hCL
  have hfa : opensslDebianAesGcmCtLib.fnAddr pl "aes_v8_set_encrypt_key" = pl.base + BitVec.ofNat 64 0 :=
    fnAddr_of (by unfold opensslDebianAesGcmCtText; decide +kernel)
  have p : Pre pl ex s0 := ⟨env, hpc.trans hfa, hrun, sp_al hal⟩
  have hP := placeable env
  simp only [withDataCt, setKeyBadBitsSpec] at hpre
  have hpre' : s0.mem ⊨ ((⌜s0.readReg64 .x0 ≠ 0 ∧ s0.readReg64 .x2 ≠ 0 ∧
      s0.readReg32 .x1 ≠ 128#32 ∧ s0.readReg32 .x1 ≠ 192#32 ∧ s0.readReg32 .x1 ≠ 256#32⌝ ∗
      memRegion (s0.sp - 16#64) 16) ∗ opensslDebianAesGcmCtLib.dataInit pl) ∗ R := hpre
  obtain ⟨⟨hx0, hx2, n1, n2, n3⟩, hm⟩ := split_pre2 hpre'
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := readGpr_eq s0 0#5 (by decide)
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := readGpr_eq s0 2#5 (by decide)
  have e1 : s0.readReg32 .x1 = (s0.regs.regs 1#5).truncate 32 := readReg32_x s0 1#5 (by decide)
  rw [e0] at hx0
  rw [e2] at hx2
  rw [e1] at n1 n2 n3
  refine prologue p hCL _ hm _ fun m1 hCL1 hm1 => ?_
  have a0 : upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64) 0#5 = s0.regs.regs 0#5 := by
    simp (disch := decide) only [upd_ne]
  have a2 : upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64) 2#5 = s0.regs.regs 2#5 := by
    simp (disch := decide) only [upd_ne]
  refine checks pl ex s0 hP hrun m1 hCL1 _ _ _ _ _ (by rw [a0]; exact hx0) (by rw [a2]; exact hx2)
    (by rw [a0]) fun ps' => ?_
  generalize hr : upd (upd (upd s0.regs.regs 29#5 (s0.sp - 16#64)) 3#5 (~~~0#64)) 3#5 (~~~1#64) = r
  have r3 : r 3#5 = ~~~1#64 := by rw [← hr, upd_same]
  have r1 : r 1#5 = s0.regs.regs 1#5 := by rw [← hr]; simp (disch := decide) only [upd_ne]
  have rr : ∀ i : BitVec 5, i ≠ 3#5 → i ≠ 29#5 → r i = s0.regs.regs i := fun i h3 h29 => by
    rw [← hr, upd_ne _ _ h3, upd_ne _ _ h3, upd_ne _ _ h29]
  have fin : ∀ ps : PState,
      Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 524) r (s0.sp - 16#64) ps m1 s0.vregs.regs)
        (fun sf => SubroutineOutcome (withDataCt pl setKeyBadBitsSpec) g R s0 sf) := by
    intro ps
    refine error_out _ g R s0 pl ex env hrun (sp_al hal) r ps m1 _ hCL1 hm1 rr ?_
    intro sf hw hmem hsp
    simp only [withDataCt, setKeyBadBitsSpec]
    have f := frame_close (saved_length s0) hm1
    have w : sf.readReg32 .x0 = 0xfffffffe#32 := by rw [hw, r3]; rfl
    have g2 : m1 ⊨ ⌜sf.readReg32 .x0 = 0xfffffffe#32⌝ ∗ (memRegion (s0.sp - 16#64) 16 ∗
        opensslDebianAesGcmCtLib.dataInit pl ∗ R) := sat_pure_sep.mpr ⟨w, f⟩
    exact Satisfies.of_eq g2 (by simp only [sepConj_assoc]; try rfl)
  generalize hx : (s0.regs.regs 1#5).truncate 32 = x at n1 n2 n3
  have h1 : (r 1#5).truncate 32 = x := by rw [r1, hx]
  refine Reach.mk hrun (f36 hP hCL1) ?_
  rw [ex_cmp32 1#5 (by decide), pc4, h1, imm128]
  refine Reach.mk hrun (f40 hP hCL1) ?_
  rw [ex_bcond, lt_cmp32]
  by_cases c1 : x.toInt < (128#32).toInt
  · rw [decide_eq_true c1, if_pos rfl,
      show (484#64 : BitVec 64) = BitVec.ofNat 64 484 from rfl, add_add_ofNat]
    exact fin _
  rw [decide_eq_false c1, if_neg (by decide), pc4]
  refine Reach.mk hrun (f44 hP hCL1) ?_
  rw [ex_cmp32 1#5 (by decide), pc4, h1, imm256]
  refine Reach.mk hrun (f48 hP hCL1) ?_
  rw [ex_bcond, gt_cmp32]
  by_cases c2 : (256#32).toInt < x.toInt
  · rw [decide_eq_true c2, if_pos rfl,
      show (476#64 : BitVec 64) = BitVec.ofNat 64 476 from rfl, add_add_ofNat]
    exact fin _
  rw [decide_eq_false c2, if_neg (by decide), pc4]
  refine Reach.mk hrun (f52 hP hCL1) ?_
  rw [ex_tst32 1#5 (by decide), pc4, h1]
  refine Reach.mk hrun (f56 hP hCL1) ?_
  have low : ((x.zeroExtend 64 &&& 0x0000003f0000003f#64).truncate 32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro hz
    have t : x.toNat % 64 = 0 := by
      have h := congrArg BitVec.toNat hz
      have e : (x.zeroExtend 64 &&& 0x0000003f0000003f#64).truncate 32 = x &&& 63#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
          show i < 64 by omega]
        congr 1
        interval_cases i <;> rfl
      rw [e, BitVec.toNat_and] at h
      rwa [show (63#32).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
    have l1 : (128#32).toInt = 128 := by decide
    have l2 : (256#32).toInt = 256 := by decide
    rw [l1] at c1
    rw [l2] at c2
    have tc := BitVec.toInt_eq_toNat_cond x
    have xn : x.toNat = 128 ∨ x.toNat = 192 ∨ x.toNat = 256 := by
      have := x.isLt
      split at tc <;> omega
    rcases xn with h | h | h
    · exact n1 (BitVec.eq_of_toNat_eq h)
    · exact n2 (BitVec.eq_of_toNat_eq h)
    · exact n3 (BitVec.eq_of_toNat_eq h)
  have c3 : ∀ n g, ConditionHolds .NE { n := n, z := false, c := false, v := g } = true := by
    intro _ _; rfl
  rw [ex_bcond, low, c3, if_pos rfl,
    show (468#64 : BitVec 64) = BitVec.ofNat 64 468 from rfl, add_add_ofNat]
  exact fin _

end AesGcmCtAes.SetKey
end

section
/-! The register annotation of `aes_v8_set_encrypt_key` (generated by `Gen.analyze`). -/

set_option autoImplicit false

namespace AesGcmCtAes.SetKey.Reg

def tbl0 : List (Option Pt) := [some ⟨7, false⟩,
  some ⟨7, false⟩,
  some ⟨7, false⟩,
  some ⟨536870919, false⟩,
  some ⟨536870927, false⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  none,
  none,
  none,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩]

def tbl1 : List (Option Pt) := [some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536875023, true⟩,
  none,
  none,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  none,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩]

def tbl2 : List (Option Pt) := [some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536875023, true⟩,
  some ⟨536870927, true⟩,
  some ⟨536870927, true⟩,
  some ⟨15, true⟩,
  none,
  none]

def tbl : List (Option Pt) :=
  tbl0 ++ tbl1 ++ tbl2

end AesGcmCtAes.SetKey.Reg
end

section
/-! `aes_v8_set_encrypt_key`: text offsets `0x0`–`0x220`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_aes_v8_set_encrypt_key : List (BitVec 32) := [0xd503245f#32, 0xa9bf7bfd#32, 0x910003fd#32, 0x92800003#32, 0xf100001f#32, 0x54000fc0#32,
  0xf100005f#32, 0x54000f80#32, 0x92800023#32, 0x7102003f#32, 0x54000f2b#32, 0x7104003f#32,
  0x54000eec#32, 0x7200143f#32, 0x54000ea1#32, 0x90000003#32, 0x91000063#32, 0x7103003f#32,
  0x6e201c00#32, 0x4cdf7003#32, 0x52800101#32, 0x4cdfa861#32, 0x540000cb#32, 0x54000620#32,
  0x1400004c#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0x4e020066#32, 0x6e036005#32,
  0x4c9f7843#32, 0x4e284806#32, 0x71000421#32, 0x6e251c63#32, 0x6e056005#32, 0x6e251c63#32,
  0x6e056005#32, 0x6e211cc6#32, 0x6e251c63#32, 0x4f095421#32, 0x6e261c63#32, 0x54fffe61#32,
  0x4c407861#32, 0x4e020066#32, 0x6e036005#32, 0x4c9f7843#32, 0x4e284806#32, 0x6e251c63#32,
  0x6e056005#32, 0x6e251c63#32, 0x6e056005#32, 0x6e211cc6#32, 0x6e251c63#32, 0x4f095421#32,
  0x6e261c63#32, 0x4e020066#32, 0x6e036005#32, 0x4c9f7843#32, 0x4e284806#32, 0x6e251c63#32,
  0x6e056005#32, 0x6e251c63#32, 0x6e056005#32, 0x6e211cc6#32, 0x6e251c63#32, 0x6e261c63#32,
  0x4c007843#32, 0x91014042#32, 0x5280014c#32, 0x1400003c#32, 0xd503201f#32, 0xd503201f#32,
  0x0cdf7004#32, 0x4f00e506#32, 0x4c9f7843#32, 0x6e268442#32, 0x4e020086#32, 0x6e036005#32,
  0x0c9f7044#32, 0x4e284806#32, 0x71000421#32, 0x6e251c63#32, 0x6e056005#32, 0x6e251c63#32,
  0x6e056005#32, 0x6e251c63#32, 0x4e1c0465#32, 0x6e241ca5#32, 0x6e211cc6#32, 0x6e046004#32,
  0x4f095421#32, 0x6e251c84#32, 0x6e261c63#32, 0x6e261c84#32, 0x4c9f7843#32, 0x54fffda1#32,
  0x5280018c#32, 0x91008042#32, 0x1400001f#32, 0xd503201f#32, 0x4c407004#32, 0x528000e1#32,
  0x528001cc#32, 0x4c9f7843#32, 0x4e020086#32, 0x6e036005#32, 0x4c9f7844#32, 0x4e284806#32,
  0x71000421#32, 0x6e251c63#32, 0x6e056005#32, 0x6e251c63#32, 0x6e056005#32, 0x6e211cc6#32,
  0x6e251c63#32, 0x4f095421#32, 0x6e261c63#32, 0x4c9f7843#32, 0x54000160#32, 0x4e1c0466#32,
  0x6e046005#32, 0x4e284806#32, 0x6e251c84#32, 0x6e056005#32, 0x6e251c84#32, 0x6e056005#32,
  0x6e251c84#32, 0x6e261c84#32, 0x17ffffe8#32, 0xb900004c#32, 0xd2800003#32, 0xaa0303e0#32,
  0xf84107fd#32, 0xd65f03c0#32, 0xd503201f#32, 0xd503201f#32]

theorem s_aes_v8_set_encrypt_key : Slice 0x0 w_aes_v8_set_encrypt_key := by unfold Slice w_aes_v8_set_encrypt_key; decide +kernel

end AesGcmCtFw
end

section
/-! # `aes_v8_set_encrypt_key` is constant-time at a call -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.SetKey

open AesGcmCtFw
open Arm64 Arm64.Obj AesGcmDebianCt Leakage
open AesGcmDebian (leBytes uAt bytesIn setKeySpec setKeyNullSpec setKeyBadBitsSpec KeySchedOk)
open AesGcmDebian.Fips197 (KeyLenOk rounds)

theorem checks_ok : checkRange 0 w_aes_v8_set_encrypt_key Reg.tbl [15, 16] 0 136 = true := by
  decide +kernel

theorem relocs_ok : (opensslDebianAesGcmCtText.relocs.all fun r =>
    decide (r.off < 0 ∨ 0 + 4 * w_aes_v8_set_encrypt_key.length ≤ r.off ∨
      (r.off - 0) / 4 ∈ [15, 16])) = true := by
  decide +kernel

theorem node_all {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    ∀ off q, tblT 0 Reg.tbl off = some q → Node pl ex (tblT 0 Reg.tbl) off q := by
  have len : Reg.tbl.length = 136 := by decide +kernel
  have wl : w_aes_v8_set_encrypt_key.length = 136 := by decide +kernel
  refine nodes hP s_aes_v8_set_encrypt_key (by rw [wl]; decide) Reg.tbl [15, 16] (by omega) relocs_ok
    (fun k hk => range_check checks_ok (Nat.zero_le _) (by omega)) (fun k hk q hq => ?_)
  obtain ⟨i1, i2, hf, h1, h2⟩ := adrp_nodes (pl := pl) (ex := ex) hP reloc60 reloc64 relax60
    (n := 3#5) word60 word64 (by decide)
  have t15 : tblT 0 Reg.tbl 60 = some ⟨536870927, true⟩ := by decide +kernel
  have t16 : tblT 0 Reg.tbl 64 = some ⟨536870927, true⟩ := by decide +kernel
  rcases List.mem_cons.mp hk with rfl | hk
  · have e : q = ⟨536870927, true⟩ := Option.some.inj (hq.symm.trans t15)
    subst e
    refine ⟨i1, fun m hm => (hf m hm).1, ?_⟩
    rcases h1 with rfl | ⟨imm, rfl⟩
    · decide +kernel
    · change okAt (tblT 0 Reg.tbl) 60 (.adr true (.gpr 3#5) 0) ⟨536870927, true⟩ = true
      decide +kernel
  · obtain rfl := List.mem_singleton.mp hk
    have e : q = ⟨536870927, true⟩ := Option.some.inj (hq.symm.trans t16)
    subst e
    refine ⟨i2, fun m hm => (hf m hm).2, ?_⟩
    rcases h2 with ⟨imm, rfl⟩ | ⟨imm, rfl⟩
    · change okAt (tblT 0 Reg.tbl) 64 (.adr false (.gpr 3#5) 0) ⟨536870927, true⟩ = true
      decide +kernel
    · change okAt (tblT 0 Reg.tbl) 64 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0 false)
        ⟨536870927, true⟩ = true
      decide +kernel

/-- What one run gives back at its return. -/
def Out1 (pl : Placement) (x : Bool × List (BitVec 8) × List (BitVec 8)) (c : State) (F : SepProp)
    (f : State) : Prop :=
  Returned c f ∧ CallingConventionPreserved c f ∧
    (SetKeyArgsOk c → ∃ ks : List (BitVec 8), KsOk ks ∧
      roundsOf ks = rounds ((c.readReg32 .x1).toNat / 8) ∧
      Returns pl (bytesIn x.1 (c.readReg64 .x0) x.2.1 ∗ (c.readReg64 .x2 ↦ₛ ks) ∗
        stackFrame c 16) F f)

theorem ks_of {uk ks : List (BitVec 8)} (h : KeySchedOk uk ks) :
    KsOk ks ∧ roundsOf ks = rounds uk.length := by
  obtain ⟨hk, hl, -, hd⟩ := h
  have r : roundsOf ks = rounds uk.length := by
    have e : ∀ i < 4, ks.getD (240 + i) 0 =
        (leBytes 4 (BitVec.ofNat 32 (rounds uk.length))).getD i 0 := by
      intro i _
      rw [← hd]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    unfold roundsOf uAt
    simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldr_cons, List.foldr_nil,
      e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
    rcases hk with h | h | h <;> rw [h] <;> decide +kernel
  refine ⟨⟨hl, ?_⟩, r⟩
  rw [r]
  rcases hk with h | h | h <;> rw [h]
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

theorem one {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    (c : State) (x : Bool × List (BitVec 8) × List (BitVec 8)) (F : SepProp)
    (hpc : c.pc = opensslDebianAesGcmCtLib.fnAddr pl "aes_v8_set_encrypt_key")
    (hrun : c.status = .Running) (hal : c.spAligned = true)
    (hc : (P pl ex).CodeLoaded c.mem)
    (hm : c.mem ⊨ setKeyPre pl x c ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F) :
    Run (P pl ex) (Out1 pl x c F) c := by
  obtain ⟨ro, uk, ks⟩ := x
  unfold setKeyPre at hm
  by_cases ok : SetKeyArgsOk c
  · simp only [if_pos ok] at hm
    have hm' : c.mem ⊨ ⌜8 * uk.length = (c.readReg32 .x1).toNat ∧ ks.length = 244⌝ ∗
        (bytesIn ro (c.readReg64 .x0) uk ∗ (c.readReg64 .x2 ↦ₛ ks) ∗ stackFrame c 16 ∗
          opensslDebianAesGcmCtLib.dataInit pl ∗ F) :=
      Satisfies.of_eq hm (by simp only [sepConj_assoc])
    obtain ⟨⟨hl, hks⟩, hm''⟩ := sat_pure_sep.mp hm'
    have hk : KeyLenOk uk.length := by
      unfold KeyLenOk
      rcases ok.2.2 with h | h | h <;> rw [h] at hl <;> simp at hl <;> omega
    have pre : c.mem ⊨ (withDataCt pl setKeySpec).pre (ro, uk, ks) c ∗ F := by
      have g : c.mem ⊨ ⌜KeyLenOk uk.length ∧ (c.readReg32 .x1).toNat = 8 * uk.length ∧
            ks.length = 244 ∧ c.readReg64 .x0 ≠ 0 ∧ c.readReg64 .x2 ≠ 0⌝ ∗
          (bytesIn ro (c.readReg64 .x0) uk ∗ (c.readReg64 .x2 ↦ₛ ks) ∗ stackFrame c 16 ∗
            opensslDebianAesGcmCtLib.dataInit pl ∗ F) :=
        sat_pure_sep.mpr ⟨⟨hk, hl.symm, hks, ok.1, ok.2.1⟩, hm''⟩
      exact Satisfies.of_eq g (by simp only [withDataCt, setKeySpec, sepConj_assoc])
    refine Run.mono_running (walk_returned (valid pl ex hE) (ro, uk, ks) F c hpc hrun pre hal hc)
      (fun f h _ => ⟨h.1, h.2.1, fun _ => ?_⟩)
    have p := h.2.2
    have p' : f.mem ⊨ ⌜f.readReg32 .x0 = 0#32⌝ ∗ (bytesIn ro (c.readReg64 .x0) uk ∗
        (∃∗ ks' : List (BitVec 8), ⌜KeySchedOk uk ks'⌝ ∗ (c.readReg64 .x2 ↦ₛ ks')) ∗
        stackFrame c 16 ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F) :=
      Satisfies.of_eq p (by simp only [withDataCt, setKeySpec, sepConj_assoc])
    obtain ⟨-, q⟩ := sat_pure_sep.mp p'
    have q' : f.mem ⊨ (∃∗ ks' : List (BitVec 8), ⌜KeySchedOk uk ks'⌝ ∗ (c.readReg64 .x2 ↦ₛ ks')) ∗
        (bytesIn ro (c.readReg64 .x0) uk ∗ stackFrame c 16 ∗
          opensslDebianAesGcmCtLib.dataInit pl ∗ F) := Satisfies.of_eq q (by ac_rfl)
    rw [sepExists_sepConj] at q'
    obtain ⟨ks', q''⟩ := sat_sepExists.mp q'
    rw [sepConj_assoc] at q''
    obtain ⟨sk, q3⟩ := sat_pure_sep.mp q''
    obtain ⟨k1, k2⟩ := ks_of sk
    refine ⟨ks', k1, ?_, ?_⟩
    · rw [k2, show (c.readReg32 .x1).toNat / 8 = uk.length by omega]
    · exact Satisfies.of_eq q3 (by simp only [sepConj_assoc]; ac_rfl)
  · simp only [if_neg ok] at hm
    have hm' : c.mem ⊨ stackFrame c 16 ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F :=
      Satisfies.of_eq hm (by simp only [emp_sepConj, sepConj_assoc])
    have fin : ∀ {α : Type} (spec : Spec α) (g : α),
        WalkOk (withDataCt pl spec) "aes_v8_set_encrypt_key" pl ex →
        (c.mem ⊨ (withDataCt pl spec).pre g c ∗ F) → Run (P pl ex) (Out1 pl (ro, uk, ks) c F) c :=
      fun spec g w pre => Run.mono_running (walk_returned w g F c hpc hrun pre hal hc)
        (fun f h _ => ⟨h.1, h.2.1, fun k => absurd k ok⟩)
    by_cases hz : c.readReg64 .x0 = 0 ∨ c.readReg64 .x2 = 0
    · refine fin setKeyNullSpec () (null pl ex hE) ?_
      have g : c.mem ⊨ ⌜c.readReg64 .x0 = 0 ∨ c.readReg64 .x2 = 0⌝ ∗
          (stackFrame c 16 ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F) :=
        sat_pure_sep.mpr ⟨hz, hm'⟩
      exact Satisfies.of_eq g (by simp only [withDataCt, setKeyNullSpec, sepConj_assoc])
    · refine fin setKeyBadBitsSpec () (badbits pl ex hE) ?_
      rw [not_or] at hz
      have bad : c.readReg32 .x1 ≠ 128#32 ∧ c.readReg32 .x1 ≠ 192#32 ∧
          c.readReg32 .x1 ≠ 256#32 :=
        ⟨fun h => ok ⟨hz.1, hz.2, Or.inl h⟩, fun h => ok ⟨hz.1, hz.2, Or.inr (Or.inl h)⟩,
          fun h => ok ⟨hz.1, hz.2, Or.inr (Or.inr h)⟩⟩
      have g : c.mem ⊨ ⌜c.readReg64 .x0 ≠ 0 ∧ c.readReg64 .x2 ≠ 0 ∧ c.readReg32 .x1 ≠ 128#32 ∧
            c.readReg32 .x1 ≠ 192#32 ∧ c.readReg32 .x1 ≠ 256#32⌝ ∗
          (stackFrame c 16 ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F) :=
        sat_pure_sep.mpr ⟨⟨hz.1, hz.2, bad⟩, hm'⟩
      exact Satisfies.of_eq g (by simp only [withDataCt, setKeyBadBitsSpec, sepConj_assoc])

theorem ct : ctPublicCallOk "aes_v8_set_encrypt_key" 3 setKeyPre setKeyPub setKeyPost := by
  refine publicCallOk_intro 0 (by unfold AesGcmDebianCt.lib opensslDebianAesGcmCtLib; decide +kernel)
    (by unfold opensslDebianAesGcmCtText; decide +kernel) (fun pl ex hE => ?_)
  intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha _ hp₁ hp₂ hk
  have hP : opensslDebianAesGcmCtLib.Placeable pl := hE.1
  have fa : opensslDebianAesGcmCtLib.fnAddr pl "aes_v8_set_encrypt_key" =
      pl.base + BitVec.ofNat 64 0 :=
    fnAddr_of (by unfold opensslDebianAesGcmCtText; decide +kernel)
  have al : ∀ c : State, c.sp = c₁.sp → c.spAligned = true := fun c e => by
    simp [State.spAligned, e, he.al]
  have r1 := one hE c₁ x₁ F₁ (he.pc₁.trans fa.symm) he.run₁ (al _ rfl) he.code₁ hp₁
  have r2 := one hE c₂ x₂ F₂ (he.pc₂.trans fa.symm) he.run₂ (al _ he.sp.symm) he.code₂ hp₂
  have t0 : tblT 0 Reg.tbl 0 = some ⟨7, false⟩ := by decide +kernel
  have ag : AgP ⟨7, false⟩ c₁ c₂ := agP_args (n := 3) (by decide) he.sp ha
  refine lock hc (node_all hP) (fun f₁ f₂ q1 q2 l1 l2 => ?_) c₁ r1 c₂ r2 0 _ t0 he.pc₁ he.pc₂ ag
    he.code₁ he.code₂
  refine hk f₁ f₂ (ret_of_walk q1.1 q1.2.1 l1) (ret_of_walk q2.1 q2.2.1 l2) (fun o1 o2 => ?_)
  obtain ⟨ks1, a1, b1, m1⟩ := q1.2.2 o1
  obtain ⟨ks2, a2, b2, m2⟩ := q2.2.2 o2
  refine ⟨ks1, ks2, a1, a2, ?_, m1, m2⟩
  have e : c₁.readReg32 .x1 = c₂.readReg32 .x1 := by
    unfold State.readReg32 State.readReg64
    have k : c₁.regs.read 1#5 = c₂.regs.read 1#5 := ha 1#5 (by decide)
    show BitVec.truncate 32 (c₁.regs.read 1#5) = BitVec.truncate 32 (c₂.regs.read 1#5)
    rw [k]
  rw [b1, b2, e]

end AesGcmCtAes.SetKey
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "aes_v8_set_encrypt_key" 3 setKeyPre setKeyPub setKeyPost :=
  AesGcmCtAes.SetKey.ct
