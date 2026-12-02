-- Prove2me | solution 1 for AesGcmDebianAll.gcm_setiv_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:43:45.792145+00:00
-- url     : https://prove2.me/submissions/78764397-1bd3-47ad-96ad-6fb79fdf557a

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Theorems.hex_58.hex_c1.Thm_AesGcmDebianAll_publicOk_aes_v8_encrypt
import Theorems.hex_84.hex_c2.Thm_AesGcmDebianAll_publicOk_AES_encrypt
import Theorems.hex_d0.hex_a5.Thm_AesGcmDebianAll_publicOk_gcm_gmult_v8
import Theorems.hex_ac.hex_95.Thm_AesGcmDebianAll_internalOk_gcm_gmult_4bit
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
/-! The capabilities group B's walks assume of the CPU (FP and Advanced SIMD), as an instance, so that
the gate of every executed instruction is discharged from `CpuHas`. -/

set_option autoImplicit false

namespace AesGcmAll128.B

open Arm64 AesGcmAllFw AesGcmDebianAll

class HasBits (cpu : Arm64.V2.Cpu) : Prop where
  h : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu

theorem hasBits_of {cpu : Arm64.V2.Cpu} {cfg : GcmCfg} (h : CfgCpu cpu cfg) : HasBits cpu := by
  refine ⟨fun b hb => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h.1.1
  · exact h.1.2

end AesGcmAll128.B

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

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + r k) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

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

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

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

theorem ex_ldrb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + r k)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_str64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg]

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

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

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
/-! Byte-string GHASH facts used by the representation `gcmRep`. -/

namespace AesGcmAll128

open AesGcmDebian AesGcmDebianAll Sp80038D Fips197

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

theorem blockOfBytes_bytesOfBlock (y : BitVec 128) : blockOfBytes (bytesOfBlock y) = y := by
  have h : bytesOfBlock y = [y.extractLsb' 120 8, y.extractLsb' 112 8, y.extractLsb' 104 8,
      y.extractLsb' 96 8, y.extractLsb' 88 8, y.extractLsb' 80 8, y.extractLsb' 72 8,
      y.extractLsb' 64 8, y.extractLsb' 56 8, y.extractLsb' 48 8, y.extractLsb' 40 8,
      y.extractLsb' 32 8, y.extractLsb' 24 8, y.extractLsb' 16 8, y.extractLsb' 8 8,
      y.extractLsb' 0 8] := rfl
  rw [h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem zeroPad16_length_mod (A : List (BitVec 8)) : (zeroPad16 A).length % 16 = 0 := by
  simp only [zeroPad16, List.length_append, List.length_replicate]; omega

end AesGcmAll128

end
end

section
section
/-! # Shared helpers: extra instruction lemmas, stack words, context fields, returning -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## Instruction lemmas -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_movi0 :
    execInstWithSvc svc (.simdImmShift true false 0x0#4 0x0#3 0x00#5 0x00#5 0x1f#5)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v 31#5 0#128) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 ^^^ (r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn, hk]

theorem ex_eor64 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ^^^ r k)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry32, BitVec.toNat_setWidth]
  omega

theorem ex_add32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + imm.zeroExtend 32).zeroExtend 64)) sp ps m v := by
  have e : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; have := imm.isLt; simp <;> omega
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, awc32_add, e,
    hd, hn]

theorem ex_movz32_hw (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (hw : Nat) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm hw) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((imm.zeroExtend 64 <<< hw).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_ubfm_lsl3 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n <<< 3)) sp ps m v := by
  rw [ex_bitfield _ _ _ hd hn]
  have key : (r n &&& 2305843009213693951#64) <<< 3 = r n <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    interval_cases i <;> simp
  have : evalBitfield .W64 .UBFM (r d) (r n) 61 60 = r n <<< 3 := by
    simp [evalBitfield, key]
  rw [this]

theorem ex_rev (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W64 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (Arm64.rev64 (r n))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_rev_w (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((rev32_64 (((r n).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, hn]

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stpw (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 4 = true)
    (hw2 : m.canWrite (r n + off + 4#64) 4 = true) :
    execInstWithSvc svc (.stp .W32 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write32 (r n + off) ((r a).truncate 32)).write32 (r n + off + 4#64)
          ((r b).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp_xzr (n : BitVec 5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Words in owned memory (stack saves) -/

/-- The bytes of a list of 64-bit words. -/
def words (ws : List (BitVec 64)) : List (BitVec 8) := ws.flatMap unpack64

theorem words_cons (w : BitVec 64) (ws : List (BitVec 64)) :
    words (w :: ws) = unpack64 w ++ words ws := rfl

theorem words_length : ∀ ws : List (BitVec 64), (words ws).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by
    rw [words_cons, List.length_append, unpack64_length, words_length ws, List.length_cons]; omega

theorem words_split : ∀ (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length),
    words ws = words (ws.take i) ++ (unpack64 ws[i] ++ words (ws.drop (i + 1))) := by
  intro ws i hi
  have e : ws = ws.take i ++ (ws[i] :: ws.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv => lhs; rw [e]
  simp only [words, List.flatMap_append, List.flatMap_cons]

theorem words_cell (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    (a ↦ₛ words ws) = ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ ws[i]) ∗
      ((a ↦ₛ words (ws.take i)) ∗
        ((a + BitVec.ofNat 64 (8 * i + 8)) ↦ₛ words (ws.drop (i + 1)))) := by
  have l : (words (ws.take i)).length = 8 * i := by
    rw [words_length, List.length_take]; omega
  conv => lhs; rw [words_split ws i hi]
  rw [pointsToBytes_append, pointsToBytes_append, l, unpack64_length, add_add_ofNat,
    pointsTo64_eq_bytes]
  ac_rfl

theorem words_read {m : Memory} {a : BitVec 64} {ws : List (BitVec 64)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ words ws) ∗ F) (i : Nat) (hi : i < ws.length) :
    m.canRead (a + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      m.read64 (a + BitVec.ofNat 64 (8 * i)) = ws[i] := by
  rw [words_cell a ws i hi, sepConj_assoc] at h
  exact ⟨(sat64_read h).2.1, (sat64_read h).1⟩

theorem words_write {m : Memory} {a : BitVec 64} {ws : List (BitVec 64)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ words ws) ∗ F) (i : Nat) (hi : i < ws.length) (w : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      (m.write64 (a + BitVec.ofNat 64 (8 * i)) w ⊨ (a ↦ₛ words (ws.set i w)) ∗ F) := by
  have hi' : i < (ws.set i w).length := by simpa using hi
  rw [words_cell a ws i hi, sepConj_assoc] at h
  refine ⟨(sat64_read h).2.2, ?_⟩
  rw [words_cell a (ws.set i w) i hi', List.getElem_set_self, List.take_set_of_le (Nat.le_refl i),
    List.drop_set_of_lt (by omega), sepConj_assoc]
  exact sat64_write h w

theorem eight_bytes (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem words_of_bytes : ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 8 * n →
    ∃ ws : List (BitVec 64), ws.length = n ∧ words ws = bs
  | 0, bs, h => ⟨[], rfl, by
      have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this]; rfl⟩
  | n + 1, bs, h => by
    obtain ⟨w, hw⟩ := eight_bytes (bs.take 8) (by simp; omega)
    obtain ⟨ws, hl, hws⟩ := words_of_bytes n (bs.drop 8) (by simp; omega)
    exact ⟨w :: ws, by simp [hl], by rw [words_cons, hw, hws, List.take_append_drop]⟩

/-- A region of `8 n` bytes is `n` words. -/
theorem sat_words {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp}
    (h : m ⊨ memRegion a (8 * n) ∗ F) (hn : 8 * n < 2 ^ 64) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (m ⊨ (a ↦ₛ words ws) ∗ F) := by
  have h2 := sat_sep_mono h (memRegion_entails_bytes a (8 * n) hn)
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨bs, h2⟩ := h2
  rw [sepConj_assoc, sat_pure_sep] at h2
  obtain ⟨ws, hl, hw⟩ := words_of_bytes n bs h2.1
  exact ⟨ws, hl, by rw [hw]; exact h2.2⟩

theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) :
    (a ↦ₛ words ws) ⊢ memRegion a (8 * ws.length) := by
  have := bytes_entails_memRegion a (words ws)
  rwa [words_length] at this

/-! ## Fields of the context -/

theorem read64_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat = uAt 8 bs off := by
  have e : ∀ j < 8, (bs.getD (off + j) 0).toNat =
      (m.read64 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read64_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read64 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem read64_fn {m : Memory} {a q : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (hu : uAt 8 bs off = q.toNat) :
    m.read64 (a + BitVec.ofNat 64 off) = q := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_uAt h off hn, hu]

/-! ## Slices of the context -/

/-- The `n` bytes of `bs` at offset `off`. -/
abbrev sl (bs : List (BitVec 8)) (off n : Nat) : List (BitVec 8) := (bs.drop off).take n

theorem sl_length (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (sl bs off n).length = n := by
  simp [sl]; omega

theorem sl_getElem? (bs : List (BitVec 8)) (off n i : Nat) :
    (sl bs off n)[i]? = if i < n then bs[off + i]? else none := by
  simp [sl, List.getElem?_take, List.getElem?_drop]

theorem splice_getElem? (bs new : List (BitVec 8)) (off i : Nat) (h : off ≤ bs.length) :
    (splice bs off new)[i]? =
      if i < off then bs[i]? else if i < off + new.length then new[i - off]? else bs[i]? := by
  have l1 : (bs.take off).length = off := by simp; omega
  unfold splice
  rw [List.getElem?_append, List.getElem?_append, List.length_append, l1]
  by_cases h1 : i < off
  · rw [if_pos (show i < off + new.length by omega), if_pos h1, if_pos h1, List.getElem?_take,
      if_pos h1]
  · by_cases h2 : i < off + new.length
    · rw [if_pos h2, if_neg h1, if_neg h1, if_pos h2]
    · rw [if_neg h2, if_neg h1, if_neg h2, List.getElem?_drop]
      congr 1; omega

/-- A slice disjoint from a store is unchanged. -/
theorem sl_splice_ne (bs new : List (BitVec 8)) (off a n : Nat) (h : off + new.length ≤ bs.length)
    (hd : a + n ≤ off ∨ off + new.length ≤ a) : sl (splice bs off new) a n = sl bs a n := by
  apply List.ext_getElem?
  intro i
  rw [sl_getElem?, sl_getElem?]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, splice_getElem? _ _ _ _ (by omega)]
    rcases hd with hd | hd
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg hi, if_neg hi]

/-- The slice just stored. -/
theorem sl_splice_same (bs new : List (BitVec 8)) (off n : Nat) (h : off + new.length ≤ bs.length)
    (hn : new.length = n) : sl (splice bs off new) off n = new := by
  apply List.ext_getElem?
  intro i
  rw [sl_getElem?]
  by_cases hi : i < n
  · rw [if_pos hi, splice_getElem? _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hi, List.getElem?_eq_none (by omega)]

theorem sl_sl (bs : List (BitVec 8)) (a n b k : Nat) (h : b + k ≤ n) :
    sl (sl bs a n) b k = sl bs (a + b) k := by
  apply List.ext_getElem?
  intro i
  simp only [sl_getElem?]
  by_cases hi : i < k
  · simp only [if_pos hi]
    rw [if_pos (by omega), Nat.add_assoc]
  · simp only [if_neg hi]

theorem sl_append_sl (bs : List (BitVec 8)) (a n k : Nat) :
    sl bs a (n + k) = sl bs a n ++ sl bs (a + n) k := by
  simp only [sl]
  rw [List.take_add, List.drop_drop]

theorem uAt_sl (n : Nat) (bs : List (BitVec 8)) (off k : Nat) (hk : n ≤ k) :
    uAt n (sl bs off k) 0 = uAt n bs off := by
  have : ∀ i, i < n → (sl bs off k).getD (0 + i) 0 = bs.getD (off + i) 0 := by
    intro i hi
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, sl_getElem?,
      if_pos (show i < k by omega)]
  unfold uAt
  suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + ((sl bs off k).getD (0 + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (bs.getD (off + i) 0).toNat) 0 from
    this _ (fun i hi => List.mem_range.mp hi)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), this c (hl c (by simp))]

theorem uAt_of_sl (n : Nat) (a b : List (BitVec 8)) (off k : Nat) (hk : n ≤ k)
    (h : sl a off k = sl b off k) : uAt n a off = uAt n b off := by
  rw [← uAt_sl n a off k hk, h, uAt_sl n b off k hk]

/-! ## Borrowing a slice -/

/-- Owned bytes `bs` at `a` without the `n` bytes at offset `off`. -/
def hole (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) : SepProp :=
  (a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + n)) ↦ₛ bs.drop (off + n))

theorem carve (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (a ↦ₛ bs) = ((a + BitVec.ofNat 64 off) ↦ₛ sl bs off n) ∗ hole a bs off n := by
  unfold hole sl
  rw [pointsToBytes_split a bs off (by omega),
    pointsToBytes_split _ (bs.drop off) n (by simp; omega), List.drop_drop, add_add_ofNat]
  ac_rfl

theorem uncarve (a : BitVec 64) (bs new : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length)
    (hn : new.length = n) :
    ((a + BitVec.ofNat 64 off) ↦ₛ new) ∗ hole a bs off n = (a ↦ₛ splice bs off new) := by
  have l1 : (bs.take off).length = off := by rw [List.length_take]; omega
  unfold splice hole
  rw [hn, List.append_assoc, pointsToBytes_append, pointsToBytes_append, l1, hn, add_add_ofNat]
  ac_rfl

/-- Two disjoint slices of owned bytes, the first before the second. -/
theorem carve2 (a : BitVec 64) (bs : List (BitVec 8)) (o1 n1 o2 n2 : Nat) (h12 : o1 + n1 ≤ o2)
    (h : o2 + n2 ≤ bs.length) :
    ∃ G : SepProp,
      (a ↦ₛ bs) = ((a + BitVec.ofNat 64 o1) ↦ₛ sl bs o1 n1) ∗
        ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗ G ∧
      ∀ new : List (BitVec 8), new.length = n1 →
        (a ↦ₛ splice bs o1 new) = ((a + BitVec.ofNat 64 o1) ↦ₛ new) ∗
          ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗ G := by
  refine ⟨(a ↦ₛ bs.take o1) ∗ ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ sl bs (o1 + n1) (o2 - (o1 + n1))) ∗
    ((a + BitVec.ofNat 64 (o2 + n2)) ↦ₛ bs.drop (o2 + n2)), ?_, ?_⟩
  all_goals
    have tail : ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ bs.drop (o1 + n1)) =
        ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ sl bs (o1 + n1) (o2 - (o1 + n1))) ∗
        ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗
        ((a + BitVec.ofNat 64 (o2 + n2)) ↦ₛ bs.drop (o2 + n2)) := by
      rw [pointsToBytes_split _ (bs.drop (o1 + n1)) (o2 - (o1 + n1)) (by simp; omega),
        List.drop_drop, add_add_ofNat, show o1 + n1 + (o2 - (o1 + n1)) = o2 by omega,
        pointsToBytes_split _ (bs.drop o2) n2 (by simp; omega), List.drop_drop, add_add_ofNat]
  · rw [carve a bs o1 n1 (by omega)]
    unfold hole
    rw [tail]; ac_rfl
  · intro new hn
    rw [← uncarve a bs new o1 n1 (by omega) hn]
    unfold hole
    rw [tail]; ac_rfl

/-! ## Stores to the context -/

theorem sat_write32 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 4 ≤ bs.length) (w : BitVec 32) :
    m.canWrite (a + BitVec.ofNat 64 off) 4 = true ∧
    m.write32 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (leBytes 4 w)) ∗ F := by
  have step : ∀ (m : Memory) (bs : List (BitVec 8)), (m ⊨ (a ↦ₛ bs) ∗ F) → ∀ (j : Nat),
      j < bs.length → ∀ b : BitVec 8,
      m.write8 (a + BitVec.ofNat 64 j) b ⊨ (a ↦ₛ bs.set j b) ∗ F :=
    fun m bs h j hj b => sat_bytes_write h j hj b
  have s0 := step _ _ hs off (by omega) (w.extractLsb' 0 8)
  have s1 := step _ _ s0 (off + 1) (by simp; omega) (w.extractLsb' 8 8)
  have s2 := step _ _ s1 (off + 2) (by simp; omega) (w.extractLsb' 16 8)
  have s3 := step _ _ s2 (off + 3) (by simp; omega) (w.extractLsb' 24 8)
  refine ⟨canWrite_of fun i hi => ?_, ?_⟩
  · rw [add_add_ofNat]; exact (sat_bytes_read hs (off + i) (by omega)).2.1
  have e : splice bs off (leBytes 4 w) =
      (((bs.set off (w.extractLsb' 0 8)).set (off + 1) (w.extractLsb' 8 8)).set (off + 2)
        (w.extractLsb' 16 8)).set (off + 3) (w.extractLsb' 24 8) := by
    apply List.ext_getElem?
    intro i
    rw [splice_getElem? _ _ _ _ (by omega), leBytes_length]
    simp only [List.getElem?_set, List.length_set]
    by_cases h0 : i < off
    · rw [if_pos h0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases h4 : i < off + 4
    · rw [if_neg h0, if_pos h4]
      obtain ⟨j, rfl⟩ : ∃ j, i = off + j := ⟨i - off, by omega⟩
      have hj : j < 4 := by omega
      rw [show off + j - off = j by omega, List.getElem?_eq_getElem (by rw [leBytes_length]; exact hj),
        leBytes_getElem]
      interval_cases j
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
          if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos (by omega)]
      · rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
      · rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg h0, if_neg h4, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
  rw [e]
  simp only [Memory.write32, show ∀ x : BitVec 64, x + 0#64 = x from fun x => BitVec.add_zero x]
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl]
  simp only [add_add_ofNat]
  exact s3

/-! ## Returning -/

end AesGcmAll128.B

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

theorem within_pure {p : Prop} {R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within ⌜p⌝ ∗ R) :
    p ∧ m ⊨ R := by
  have := unwithin h
  rw [sat_pure_sep] at this
  exact this

theorem within_exists {α : Type} {P : α → SepProp} {R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (∃∗ x, P x) ∗ R) : ∃ x, m ⊨ UserSpace.within (P x) ∗ R := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hp
  exact ⟨x, _, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hx, hok⟩, hf⟩, hm⟩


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


/-- `publicOk_of` that keeps `UserSpace.within` in the entry hypothesis. -/
theorem publicOk_ofW {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmAllLib.exports)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    publicOk name spec := by
  refine ⟨hexp, hmem, fun cpu pl ex hE => ?_⟩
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
set_option autoImplicit false
namespace AesGcmAllGcm128Frozen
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

end AesGcmAllGcm128Frozen

end
end

section
section
/-! The capabilities this proof assumes of the CPU, as an instance, so that the gate of every executed
instruction is discharged from `CpuHas`. -/

set_option autoImplicit false

namespace AesGcmDebianAll.V8Key

open Arm64 AesGcmAllFw

end AesGcmDebianAll.V8Key

end
end

section
section
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.V8Key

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

/-! ## Register operations on byte lists -/

end AesGcmDebianAll.V8Key

end
end

section
section
/-! # The calls through the context: GHASH functions and the block function, for every configuration

`call_gmult`, `call_ghash` and `call_block` call the function whose address the context holds
(`ctx->funcs.gmult`, `ctx->funcs.ghash`, `ctx->block`), given as the address `tgt` of the function the
configuration `cfg` selects (`GhashRep`, `gcmRepAll`), and return the effect on the context bytes `cb`.
Each needs the `UserSpace.Range` of the context and `Bnd (roData pl)` (`B_Within`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197

/-- The number of `Htable` bytes at offset 96 of the context for the GHASH implementation. -/
def htLen (pm : Bool) : Nat := if pm then 192 else 256

/-- The `Htable` bytes at offset 96 for the GHASH implementation. -/
def htab (pm : Bool) (H : BitVec 128) : List (BitVec 8) := if pm then htable H else htable4 H

theorem bytesOfBlock_length (y : BitVec 128) : (bytesOfBlock y).length = 16 := by
  simp [bytesOfBlock]

/-- The name of the GHASH multiply for the implementation. -/
def gmultName (pm : Bool) : String :=
  if pm then "gcm_gmult_v8" else "gcm_gmult_4bit [libcrypto_lib_gcm128]"

/-- The name of the GHASH update for the implementation. -/
def ghashName (pm : Bool) : String :=
  if pm then "gcm_ghash_v8" else "gcm_ghash_4bit [libcrypto_lib_gcm128]"

theorem fn_gmult_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_v8" = pl.base + BitVec.ofNat 64 0x37b0 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_gmult_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 0xe340 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_encrypt_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "aes_v8_encrypt" = pl.base + BitVec.ofNat 64 0x2a0 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_encrypt_c (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "AES_encrypt" = pl.base + BitVec.ofNat 64 0x111c0 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)


section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {sb : State}
  {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c : BitVec 64} {cb : List (BitVec 8)}
  {F : SepProp}

theorem steps_cl' {p : Program} {s : State} {sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := AesGcmAllGcm128Frozen.steps_cl h p hL

/-- `gmult(ctx + 64, ctx + 96)` through `ctx->funcs.gmult`: for the GHASH implementation `pm`. -/
theorem call_gmult (hE : EnvOk pl ex) {pm : Bool} (hcpu : pm = true → ReqPmull cpu) {H : BitVec 128}
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (gmultName pm))
    (h0 : r 0#5 = c + 64#64) (h1 : r 1#5 = c + 96#64) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (ht : sl cb 96 (htLen pm) = htab pm H)
    (hrc : UserSpace.Range c 448) (hro : Bnd (roData pl))
    (hm : m ⊨ (c ↦ₛ cb) ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 64 (bytesOfBlock (mul (blockOfBytes (sl cb 64 16)) H))) ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hL : 96 + htLen pm ≤ 448 := by cases pm <;> decide
  obtain ⟨G, e1, e2⟩ := carve2 c cb 64 16 96 (htLen pm) (by omega) (by omega)
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
  have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
  have r64 : UserSpace.Range (c + 64#64) 16 := Range_add_ofNat hrc (o := 64) (by omega)
  have r96 : UserSpace.Range (c + 96#64) (htLen pm) := Range_add_ofNat hrc (o := 96) (by omega)
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  cases pm with
  | true =>
    have hrq := hcpu rfl
    have ht' : sl cb 96 (htLen true) = htable H := by simpa [htab] using ht
    refine call_internal (cpu := cpu) (false, H, sl cb 64 16) publicOk_gcm_gmult_v8.2 hE
      (off := 0x37b0) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_gmult_v8 pl)) (G ∗ F) hrun hal hCL hpc
      ?_ ?_
    · simp only [onCpu, withPure, gmultSpec, e0, e1', bytesIn, Bool.false_eq_true, if_false,
        sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro)))
        · rw [hxl]; exact r64
        · rw [show (htable H).length = 192 from rfl]; exact r96
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hxl, ?_⟩
        rw [e1, ht'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, gmultSpec, e0, e1', bytesIn, Bool.false_eq_true, if_false,
        sepConj_assoc] at hpost
      rw [e2 _ (bytesOfBlock_length _), ht']
      exact Satisfies.of_eq hpost (by ac_rfl)
  | false =>
    have ht' : sl cb 96 (htLen false) = htable4 H := by simpa [htab] using ht
    refine call_internal (cpu := cpu) (false, H, sl cb 64 16) internalOk_gcm_gmult_4bit hE
      (off := 0xe340) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_gmult_4 pl)) (G ∗ F) hrun hal hCL hpc
      ?_ ?_
    · simp only [gmult4Spec, e0, e1', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro))
        · rw [hxl]; exact r64
        · rw [show (htable4 H).length = 256 from rfl]; exact r96
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hxl, ?_⟩
        rw [e1, ht'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [gmult4Spec, e0, e1', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc] at hpost
      rw [e2 _ (bytesOfBlock_length _), ht']
      exact Satisfies.of_eq hpost (by ac_rfl)

theorem encrypt_length_k (key p : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (Fips197.encrypt key p).length = 16 := by
  have el := AesGcmDebianAll.V8Key.expandedKey_length key hk
  unfold Fips197.encrypt cipher xorBytes
  simp only [List.length_zipWith, List.length_take, List.length_drop, el]
  have : (shiftRows (subBytes (List.foldl
      (fun s j => List.zipWith (· ^^^ ·) (mixColumns (shiftRows (subBytes s)))
        (List.take 16 (List.drop (16 * (j + 1)) (expandedKey key))))
      (List.zipWith (· ^^^ ·) p (List.take 16 (List.drop (16 * 0) (expandedKey key))))
      (List.range (rounds key.length - 1))))).length = 16 := by simp [shiftRows]
  rw [this]
  unfold rounds
  unfold KeyLenOk at hk
  omega

theorem keyLenOk_of (impl : AesImpl) {key ks : List (BitVec 8)} (h : KeyOk impl key ks) :
    KeyLenOk key.length := by
  cases impl
  · exact h.1
  · exact h.1

/-- The stack frame the block function of the implementation uses (`AES_encrypt`: 80 bytes). -/
def blockFrame (impl : AesImpl) (sp : BitVec 64) : SepProp :=
  match impl with
  | .v8 => emp
  | .c => memRegion (sp - BitVec.ofNat 64 80) 80

/-- `block(ctx, ctx + 32, key)` through `ctx->block`: `EK0 := E_K(Yi)`. -/
theorem call_block (hE : EnvOk pl ex) {impl : AesImpl} (hcpu : impl = .v8 → ReqAes cpu)
    {key ks : List (BitVec 8)} {roK : Bool} {kp : BitVec 64}
    (hks : KeyOk impl key ks)
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (blockFn impl))
    (h0 : r 0#5 = c) (h1 : r 1#5 = c + 32#64) (h2 : r 2#5 = kp) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (hrc : UserSpace.Range c 448) (hrk : UserSpace.Range kp ks.length) (hro : Bnd (roData pl))
    (hrs : impl = .c → UserSpace.Range (sp - BitVec.ofNat 64 80) 80)
    (hm : m ⊨ (c ↦ₛ cb) ∗ bytesIn roK kp ks ∗ roData pl ∗ blockFrame impl sp ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 32 (Fips197.encrypt key (sl cb 0 16))) ∗ bytesIn roK kp ks ∗
        roData pl ∗ blockFrame impl sp ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hxl : (sl cb 0 16).length = 16 := sl_length _ _ _ (by omega)
  have hol : (sl cb 32 16).length = 16 := sl_length _ _ _ (by omega)
  have ec : c + BitVec.ofNat 64 0 = c := BitVec.add_zero c
  have e32 : (32#64 : BitVec 64) = BitVec.ofNat 64 32 := rfl
  have hel := encrypt_length_k key (sl cb 0 16) (keyLenOk_of impl hks)
  obtain ⟨G, e1, e2⟩ : ∃ G : SepProp,
      (c ↦ₛ cb) = (c ↦ₛ sl cb 0 16) ∗ ((c + BitVec.ofNat 64 32) ↦ₛ sl cb 32 16) ∗ G ∧
      ∀ new : List (BitVec 8), new.length = 16 →
        (c ↦ₛ splice cb 32 new) =
          (c ↦ₛ sl cb 0 16) ∗ ((c + BitVec.ofNat 64 32) ↦ₛ new) ∗ G := by
    refine ⟨((c + BitVec.ofNat 64 16) ↦ₛ sl cb 16 16) ∗ ((c + BitVec.ofNat 64 48) ↦ₛ cb.drop 48),
      ?_, fun new hn => ?_⟩
    all_goals
      have split : ∀ x : List (BitVec 8), x.length = 16 →
          (c ↦ₛ (sl cb 0 16 ++ (sl cb 16 16 ++ (x ++ cb.drop 48)))) =
          (c ↦ₛ sl cb 0 16) ∗ ((c + BitVec.ofNat 64 32) ↦ₛ x) ∗
          ((c + BitVec.ofNat 64 16) ↦ₛ sl cb 16 16) ∗
          ((c + BitVec.ofNat 64 48) ↦ₛ cb.drop 48) := by
        intro x hx
        rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append, hxl,
          sl_length _ _ _ (by omega), hx, add_add_ofNat, add_add_ofNat]
        ac_rfl
      have parts : ∀ k, cb.drop k = sl cb k 16 ++ cb.drop (k + 16) := by
        intro k; simp only [sl]; rw [← List.drop_drop, List.take_append_drop]
      have whole : cb = sl cb 0 16 ++ (sl cb 16 16 ++ (sl cb 32 16 ++ cb.drop 48)) := by
        conv => lhs; rw [← List.drop_zero (l := cb), parts 0, parts (0 + 16), parts (0 + 16 + 16)]
    · conv => lhs; rw [whole]
      exact split _ hol
    · have : splice cb 32 new = sl cb 0 16 ++ (sl cb 16 16 ++ (new ++ cb.drop 48)) := by
        unfold splice
        rw [hn, ← List.append_assoc (sl cb 0 16), ← List.append_assoc]
        congr 2
        have := sl_append_sl cb 0 16 16
        simpa [sl] using this
      rw [this]
      exact split _ hn
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c := h0
  have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 32#64 := h1
  have e2' : (mkS sb tgt r sp ps m v).readReg64 .x2 = kp := h2
  have r0 : UserSpace.Range c 16 := Range_mono hrc (by omega)
  have r32 : UserSpace.Range (c + 32#64) 16 := Range_add_ofNat hrc (o := 32) (by omega)
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  cases impl with
  | v8 =>
    have hrq := hcpu rfl
    refine call_internal (cpu := cpu) (some false, roK, key, ks, sl cb 0 16, sl cb 32 16)
      publicOk_aes_v8_encrypt.2 hE (off := 0x2a0)
      (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_encrypt_v8 pl)) (G ∗ F) hrun hal hCL
      hpc ?_ ?_
    · simp only [onCpu, withPure, encryptSpec, e0, e1', e2', ioPre, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_) hro))))
        · rw [hxl]; exact r0
        · rw [hol]; exact r32
        · exact hrk
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hks, hxl, hol⟩, ?_⟩
        rw [e1] at hm
        exact Satisfies.of_eq hm (by
          simp only [blockFrame, bytesIn, Bool.false_eq_true, if_false, e32, emp_sepConj]; ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, encryptSpec, e0, e1', e2', ioPost, sepConj_assoc] at hpost
      rw [e2 _ hel]
      exact Satisfies.of_eq hpost (by
        simp only [blockFrame, bytesIn, Bool.false_eq_true, if_false, e32, emp_sepConj]; ac_rfl)
  | c =>
    have hs80 := hrs rfl
    refine call_internal (cpu := cpu) (some false, roK, key, ks, sl cb 0 16, sl cb 32 16)
      publicOk_AES_encrypt.2 hE (off := 0x111c0)
      (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_encrypt_c pl)) (G ∗ F) hrun hal hCL
      hpc ?_ ?_
    · simp only [encryptCSpec, e0, e1', e2', ioPre, sepConj_assoc, stackFrame, mkS_sp]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_)
            (Bnd_sep (Bnd_memRegion' _ _ fun _ => hs80) hro))))
        · rw [hxl]; exact r0
        · rw [hol]; exact r32
        · exact hrk
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hks, hxl, hol⟩, ?_⟩
        rw [e1] at hm
        exact Satisfies.of_eq hm (by
          simp only [blockFrame, bytesIn, Bool.false_eq_true, if_false, e32]; ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [encryptCSpec, e0, e1', e2', ioPost, sepConj_assoc, stackFrame, mkS_sp] at hpost
      rw [e2 _ hel]
      exact Satisfies.of_eq hpost (by
        simp only [blockFrame, bytesIn, Bool.false_eq_true, if_false, e32]; ac_rfl)

theorem reqPmull_of {cfg : GcmCfg} (h : CfgCpu cpu cfg) : cfg.pmull = true → ReqPmull cpu :=
  fun hp => ⟨h.1, h.2.2 hp⟩

theorem reqAes_of {cfg : GcmCfg} (h : CfgCpu cpu cfg) : cfg.impl = .v8 → ReqAes cpu :=
  fun hp => ⟨h.1, h.2.1 hp⟩

end

theorem ghashRep_ht {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h : GhashRep pl pm H cb) : sl cb 96 (htLen pm) = htab pm H := by
  cases pm
  · exact h.1
  · exact h.1

theorem ghashRep_360 {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h : GhashRep pl pm H cb) :
    uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl (ghashName pm)).toNat := by
  cases pm
  · exact h.2.1
  · exact h.2.1

theorem ghashRep_368 {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h : GhashRep pl pm H cb) :
    uAt 8 cb 368 = (opensslDebianAesGcmAllLib.fnAddr pl (gmultName pm)).toNat := by
  cases pm
  · exact h.2.2
  · exact h.2.2

theorem ghashRep_mk {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h1 : sl cb 96 (htLen pm) = htab pm H)
    (h2 : uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl (ghashName pm)).toNat)
    (h3 : uAt 8 cb 368 = (opensslDebianAesGcmAllLib.fnAddr pl (gmultName pm)).toNat) :
    GhashRep pl pm H cb := by
  cases pm
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h1, h2, h3⟩

end AesGcmAll128.B

end
end

section
section
/-! # Byte-string facts used by `finish` and `setiv` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem blockFold_xor : ∀ (a b : List (BitVec 8)) (x y : BitVec 128), a.length = b.length →
    (xorBytes a b).foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) (x ^^^ y) =
      a.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) x ^^^
      b.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) y
  | [], [], _, _, _ => rfl
  | p :: a, q :: b, x, y, h => by
    have e : ((x ^^^ y) <<< 8) ||| (p ^^^ q).setWidth 128 =
        ((x <<< 8) ||| p.setWidth 128) ^^^ ((y <<< 8) ||| q.setWidth 128) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth]
      by_cases h8 : i < 8
      · simp [h8, hi]
      · rw [BitVec.getLsbD_of_ge p i (by omega), BitVec.getLsbD_of_ge q i (by omega)]
        simp [h8, hi]
    show (xorBytes a b).foldl _ (((x ^^^ y) <<< 8) ||| (p ^^^ q).setWidth 128) = _
    rw [e]
    exact blockFold_xor a b _ _ (by simpa using h)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem blockOfBytes_xor (a b : List (BitVec 8)) (h : a.length = b.length) :
    blockOfBytes (xorBytes a b) = blockOfBytes a ^^^ blockOfBytes b := by
  have := blockFold_xor a b 0#128 0#128 h
  simpa [blockOfBytes] using this

theorem xorBytes_zeros (a : List (BitVec 8)) (n : Nat) (h : a.length = n) :
    xorBytes a (List.replicate n 0) = a := by
  subst h
  induction a with
  | nil => rfl
  | cons x a ih =>
    show (x ^^^ 0) :: xorBytes a (List.replicate a.length 0) = x :: a
    rw [ih]; simp

theorem chunks16_one (t : List (BitVec 8)) (h : t.length = 16) : chunks16 t = [t] := by
  unfold chunks16
  rw [h]
  simp [List.range_succ, List.take_of_length_le (show t.length ≤ 16 by omega)]

theorem ghash_snoc (H : BitVec 128) (P t : List (BitVec 8)) (hP : P.length % 16 = 0)
    (ht : t.length = 16) :
    ghashBytes H (P ++ t) = Sp80038D.mul (ghashBytes H P ^^^ blockOfBytes t) H := by
  unfold ghashBytes ghash
  rw [chunks16_append P t (P.length / 16) (by omega), List.map_append, List.foldl_append,
    chunks16_one t ht]
  rfl

theorem ghash_nil (H : BitVec 128) : ghashBytes H [] = 0#128 := rfl

theorem zeroPad16_of_mod (A : List (BitVec 8)) (h : A.length % 16 = 0) : zeroPad16 A = A := by
  simp [zeroPad16, h]

theorem aadXi_whole (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 = 0) :
    aadXi H A = bytesOfBlock (ghashBytes H (zeroPad16 A)) := by
  have e : 16 * (A.length / 16) = A.length := by omega
  unfold aadXi
  rw [e, List.take_length, List.drop_length, List.nil_append, h, zeroPad16_of_mod A h,
    Nat.sub_zero, xorBytes_zeros _ _ (bytesOfBlock_length _)]

theorem unpack_rev_len (x : BitVec 64) (n : Nat) (h : x.toNat = n) :
    unpack64 (Arm64.rev64 (x <<< 3)) = be64 (8 * n) := by
  have e1 : ∀ w : BitVec 64, unpack64 (Arm64.rev64 w) =
      [w.extractLsb' 56 8, w.extractLsb' 48 8, w.extractLsb' 40 8, w.extractLsb' 32 8,
       w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8, w.extractLsb' 0 8] := by
    intro w
    simp only [unpack64, Arm64.rev64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      interval_cases i <;> simp
  have e2 : ∀ k, k < 8 → (x <<< 3).extractLsb' (8 * k) 8 = BitVec.ofNat 8 (8 * n / 256 ^ k) := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    interval_cases k <;> simp only [Nat.reduceMul, Nat.reducePow] <;> omega
  rw [e1]
  have : be64 (8 * n) = [BitVec.ofNat 8 (8 * n / 256 ^ 7), BitVec.ofNat 8 (8 * n / 256 ^ 6),
      BitVec.ofNat 8 (8 * n / 256 ^ 5), BitVec.ofNat 8 (8 * n / 256 ^ 4),
      BitVec.ofNat 8 (8 * n / 256 ^ 3), BitVec.ofNat 8 (8 * n / 256 ^ 2),
      BitVec.ofNat 8 (8 * n / 256 ^ 1), BitVec.ofNat 8 (8 * n / 256 ^ 0)] := rfl
  rw [this, ← e2 7 (by omega), ← e2 6 (by omega), ← e2 5 (by omega), ← e2 4 (by omega),
    ← e2 3 (by omega), ← e2 2 (by omega), ← e2 1 (by omega), ← e2 0 (by omega)]

/-! ## Vector loads from the context -/

theorem leBytes_read128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    leBytes 16 (m.read128 (a + BitVec.ofNat 64 off)) = sl bs off 16 := by
  apply List.ext_getElem
  · rw [leBytes_length, sl_length _ _ _ hn]
  · intro j h1 h2
    rw [leBytes_length] at h1
    rw [leBytes_getElem, read128_of h off hn j h1]
    simp [sl]

/-! ## The tag -/

end AesGcmAll128.B

end
end

section
section
/-! # Code of `CRYPTO_gcm128_finish` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

end AesGcmAll128.B

end
end

section
section
/-! # The body of `CRYPTO_gcm128_finish`, up to the final branch (text offset 63428)

`finish_body` runs the function from its entry to the `b.hi` that chooses between the tail call to
`CRYPTO_memcmp` and the `-1` exit; there `Xi` holds the tag block and the context represents the
keyed state. `finish`, its refusal and `tag` are derived from it. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- The low halves of `v8`–`v15` are those of entry. -/
def VK (s0 : State) (v : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (v k).truncate 64 = (s0.vregs.regs k).truncate 64

theorem VK.ret {s0 : State} {v : BitVec 5 → BitVec 128} (h : VK s0 v) {sf : State}
    (hk : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (v k).truncate 64) : VK s0 sf.vregs.regs :=
  fun k h1 h2 => (hk k h1 h2).trans (h k h1 h2)

theorem VK.upd {s0 : State} {v : BitVec 5 → BitVec 128} (h : VK s0 v) (j : BitVec 5)
    (y : BitVec 128) (hj : j.toNat < 8 ∨ 16 ≤ j.toNat) : VK s0 (AesGcmAllFw.upd v j y) := by
  intro k h1 h2
  rw [upd_ne]
  · exact h k h1 h2
  · intro e; subst e; omega

theorem sp80_al {s0 : State} (hal : s0.sp &&& 0b1111#64 = 0#64) :
    (s0.sp - 80#64) &&& 0b1111#64 = 0#64 :=
  al16_sub _ 80 (by decide) (by decide) hal

/-! ## The common end: lengths block, GHASH, `Xi ^= EK0` -/

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_finish`: prologue and the three ways to the lengths block -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- Two stores to adjacent saved words. -/
theorem words_write2 {m : Memory} {a : BitVec 64} {ws : List (BitVec 64)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ words ws) ∗ F) (i : Nat) (hi : i + 1 < ws.length) (x y : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      m.canWrite (a + BitVec.ofNat 64 (8 * i) + 8#64) 8 = true ∧
      ((m.write64 (a + BitVec.ofNat 64 (8 * i)) x).write64 (a + BitVec.ofNat 64 (8 * i) + 8#64) y ⊨
        (a ↦ₛ words ((ws.set i x).set (i + 1) y)) ∗ F) := by
  have e : a + BitVec.ofNat 64 (8 * i) + 8#64 = a + BitVec.ofNat 64 (8 * (i + 1)) :=
    add_add_ofNat a (8 * i) 8
  have h1 := words_write h i (by omega) x
  have h2 := words_write h (i + 1) hi y
  have h3 := words_write h1.2 (i + 1) (by simpa using hi) y
  rw [e]
  exact ⟨h1.1, h2.1, h3.2⟩

theorem ten {α : Type} (ws : List α) (h : ws.length = 10) :
    ∃ a b c d e f g i j k, ws = [a, b, c, d, e, f, g, i, j, k] := by
  match ws, h with
  | [a, b, c, d, e, f, g, i, j, k], _ => exact ⟨a, b, c, d, e, f, g, i, j, k, rfl⟩

/-! ## The hash facts -/

/-! ## The body -/

end AesGcmAll128.B

end
end

section
section
/-! # `gcmCtx`: the context bytes in and out, and their `Range` from `within` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197

/-- Take the context bytes out of `gcmCtx`. -/
theorem sat_gcmCtx {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {m : Memory} {F : SepProp} (h : m ⊨ gcmCtx Rep cfg pl c kp st ∗ F) :
    ∃ cb : List (BitVec 8), cb.length = 448 ∧ Rep cfg pl c kp cb st ∧ (m ⊨ (c ↦ₛ cb) ∗ F) := by
  unfold gcmCtx at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨cb, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  exact ⟨cb, h.1.1, h.1.2, h.2⟩

theorem gcmCtx_sat {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {m : Memory} {F : SepProp} (cb : List (BitVec 8)) (h1 : cb.length = 448)
    (h2 : Rep cfg pl c kp cb st) (h : m ⊨ (c ↦ₛ cb) ∗ F) : m ⊨ gcmCtx Rep cfg pl c kp st ∗ F := by
  unfold gcmCtx
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨⟨h1, h2⟩, h⟩

/-- The `Range` of the context from `within`. -/
theorem rng_gcmCtx {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {m : Memory} {F : SepProp} (h : m ⊨ UserSpace.within (gcmCtx Rep cfg pl c kp st) ∗ F) :
    UserSpace.Range c 448 := by
  unfold gcmCtx at h
  obtain ⟨cb, h⟩ := within_exists h
  have h2 := within_split' h
  obtain ⟨hp, _⟩ := within_pure (Satisfies.of_eq h2 rfl)
  have h3 := rng_bytes (F := UserSpace.within ⌜cb.length = 448 ∧ Rep cfg pl c kp cb st⌝ ∗ F) (Satisfies.of_eq h2 (by ac_rfl))
    (by rw [hp.1]; omega)
  rwa [hp.1] at h3


/-- At an entry whose precondition is `⌜p⌝ ∗ gcmCtx ∗ Y` (and `roData`): the `Range` of the context, the bound of the
read-only data, and `within Y`. -/
theorem split_ctx_pre {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {p : Prop} {Y R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within ((⌜p⌝ ∗ gcmCtx Rep cfg pl c kp st ∗ Y) ∗ roData pl) ∗ R) :
    UserSpace.Range c 448 ∧ Bnd (roData pl) ∧ ∃ R' : SepProp, m ⊨ UserSpace.within Y ∗ R' := by
  have s1 := within_split' h
  have s2 := within_split' (Satisfies.of_eq s1 (by ac_rfl) :
    m ⊨ UserSpace.within (⌜p⌝ ∗ gcmCtx Rep cfg pl c kp st ∗ Y) ∗
      (UserSpace.within (roData pl) ∗ R))
  have s3 := within_split' (Satisfies.of_eq s2 (by ac_rfl) :
    m ⊨ UserSpace.within (gcmCtx Rep cfg pl c kp st ∗ Y) ∗
      (UserSpace.within ⌜p⌝ ∗ UserSpace.within (roData pl) ∗ R))
  exact ⟨rng_gcmCtx (F := R ∗ UserSpace.within Y ∗ UserSpace.within (roData pl) ∗ UserSpace.within ⌜p⌝)
    (Satisfies.of_eq s3 (by ac_rfl)),
    bnd_roData (F := UserSpace.within (⌜p⌝ ∗ gcmCtx Rep cfg pl c kp st ∗ Y) ∗ R)
      (Satisfies.of_eq s1 (by ac_rfl)),
    UserSpace.within ⌜p⌝ ∗ UserSpace.within (roData pl) ∗ R ∗ UserSpace.within (gcmCtx Rep cfg pl c kp st),
    Satisfies.of_eq s3 (by ac_rfl)⟩

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_finish`: the two exits

* `finish_tag_internal`: with a null tag or `len > 16`, `finish` returns `-1` and leaves the tag
  block in `Xi` (bytes 64–79 of the context). This is what `CRYPTO_gcm128_tag` relies on.
* `finish_good`, `finish_bad`: the two contracts of the public statement. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

end AesGcmAll128.B

end
end

section
section
/-! # Code of `CRYPTO_gcm128_setiv` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- The words of the function at text offset 59112. -/
def ivW : List (BitVec 32) :=
  [0xd503233f, 0x4f00041f, 0xa9bb7bfd, 0x910003fd, 0xa90153f3, 0xaa0103f4, 0xa9046bf9, 0xaa0003fa,
   0x3d800c1f, 0xf900bc1f, 0xf100305f, 0x54000a40, 0xa9025bf5, 0x91010013, 0xaa0203f5, 0xa90363f7,
   0x3d80101f, 0xf1003c5f, 0x54000a49, 0xd1004058, 0xaa0103f9, 0x927cef16, 0x91018017, 0x910042d6,
   0x8b160036, 0xd2800003, 0x38636a64, 0x38636b25, 0x4a050084, 0x38236a64, 0x91000463, 0xf100407f,
   0x54ffff41, 0xf940bb42, 0x91004339, 0xaa1703e1, 0xaa1303e0, 0xd63f0040, 0xeb1902df, 0x54fffe41,
   0x927cef18, 0x91004294, 0x8b140314, 0x92400ea3, 0xb40001a3, 0xd2800000, 0x38606a61, 0x38606a82,
   0x4a020021, 0x38206a61, 0x91000400, 0xeb03001f, 0x54ffff41, 0xf940bb42, 0xaa1703e1, 0xaa1303e0,
   0xd63f0040, 0xf9402741, 0xd37df2a0, 0xf940bb42, 0xdac00c00, 0xca000020, 0xf9002740, 0xaa1703e1,
   0xaa1303e0, 0xd63f0040, 0x3dc0135f, 0xb9404f40, 0x5ac00800, 0x3d80035f, 0x11000413, 0xa9425bf5,
   0xa94363f7, 0xa9047f5f, 0x91008341, 0xa9580b43, 0xaa1a03e0, 0xd63f0060, 0x5ac00a60, 0xb9000f40,
   0xa94153f3, 0xa9446bf9, 0xa8c57bfd, 0xd50323bf, 0xd2800000, 0xd2800001, 0xd2800002, 0xd2800003,
   0xd2800004, 0xd2800005, 0xd2800010, 0xd2800011, 0xd65f03c0, 0xf9400282, 0x52a02001, 0xb9400a80,
   0x52800053, 0xf9000342, 0x29010740, 0x17ffffe6, 0xaa0203e3, 0x91018017, 0xb4fffa63, 0x17ffffc6]

theorem iv_slice : Slice 59112 ivW := by unfold Slice ivW; decide +kernel

theorem iv_nr0 : (T.relocs.all fun r => decide (r.off < 59112 ∨ 59112 + 416 ≤ r.off)) = true := by
  decide +kernel

/-- Fetch of the unrelocated instruction `i` of the function. -/
theorem iv_f {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    {w : BitVec 32} {ins : Instr} (hw : ivW[i]? = some w)
    (hoff : off = 59112 + 4 * i ∧ ((59112 ≤ off ∧ off < 59528)))
    (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hr : opensslDebianAesGcmAllText.relocAt? off = none := by
    obtain ⟨_, h⟩ := hoff
    exact relocAt_none_of_range iv_nr0 h.1 h.2
  exact fetch_slice hP hCL iv_slice i off hw ⟨hoff.1, by omega, by omega⟩ hr hd

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_setiv`: byte facts, the XOR loop and the common end -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-! ## Byte facts -/

theorem bytesOfBlock_blockOfBytes (bs : List (BitVec 8)) (h : bs.length = 16) :
    bytesOfBlock (blockOfBytes bs) = bs := by
  match bs, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    have e : bytesOfBlock (blockOfBytes [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
        a13, a14, a15]) =
        (List.range 16).map fun i => (blockOfBytes [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
          a11, a12, a13, a14, a15]).extractLsb' (8 * (15 - i)) 8 := rfl
    rw [e]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      interval_cases i <;> simp

/-- `REV` on a 32-bit register. -/
def brev32 (w : BitVec 32) : BitVec 32 :=
  (rev32_64 (w.zeroExtend 64)).truncate 32

theorem leBytes_brev32 (w : BitVec 32) :
    leBytes 4 (brev32 w) = [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8,
      w.extractLsb' 0 8] := by
  simp only [leBytes, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true, brev32, rev32_64]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.zeroExtend_eq_setWidth]
    interval_cases i <;> simp

theorem inc32_lo (J : BitVec 128) : (inc32 J).extractLsb' 0 32 = J.extractLsb' 0 32 + 1#32 := by
  unfold inc32
  have e : (J + 1#128).extractLsb' 0 32 = J.extractLsb' 0 32 + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_add]
  rw [← e]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  interval_cases i <;> simp

theorem inc32_hi (J : BitVec 128) (k : Nat) (hk : 32 ≤ k) (hk2 : k + 8 ≤ 128) :
    (inc32 J).extractLsb' k 8 = J.extractLsb' k 8 := by
  unfold inc32
  have m : ∀ i, 32 ≤ i → (0xffffffff#128 : BitVec 128).getLsbD i = false := by
    intro i hi
    rw [show (0xffffffff#128 : BitVec 128) = (BitVec.allOnes 32).setWidth 128 from rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge (BitVec.allOnes 32) i hi, Bool.and_false]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  rw [m (k + i) (by omega)]
  simp [hi, show k + i < 128 by omega]

theorem bytesOfBlock_inc32 (J : BitVec 128) :
    splice (bytesOfBlock J) 12 (leBytes 4 (brev32 (J.extractLsb' 0 32 + 1#32))) =
      bytesOfBlock (inc32 J) := by
  rw [leBytes_brev32, ← inc32_lo]
  have e : ∀ y : BitVec 128, bytesOfBlock y = [y.extractLsb' 120 8, y.extractLsb' 112 8,
      y.extractLsb' 104 8, y.extractLsb' 96 8, y.extractLsb' 88 8, y.extractLsb' 80 8,
      y.extractLsb' 72 8, y.extractLsb' 64 8, y.extractLsb' 56 8, y.extractLsb' 48 8,
      y.extractLsb' 40 8, y.extractLsb' 32 8, y.extractLsb' 24 8, y.extractLsb' 16 8,
      y.extractLsb' 8 8, y.extractLsb' 0 8] := fun _ => rfl
  have l : ∀ k, k + 8 ≤ 32 → ((inc32 J).extractLsb' 0 32).extractLsb' k 8 =
      (inc32 J).extractLsb' k 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show k + i < 32 by omega]
  rw [l 24 (by omega), l 16 (by omega), l 8 (by omega), l 0 (by omega), e J, e (inc32 J),
    inc32_hi J 120 (by omega) (by omega), inc32_hi J 112 (by omega) (by omega),
    inc32_hi J 104 (by omega) (by omega), inc32_hi J 96 (by omega) (by omega),
    inc32_hi J 88 (by omega) (by omega), inc32_hi J 80 (by omega) (by omega),
    inc32_hi J 72 (by omega) (by omega), inc32_hi J 64 (by omega) (by omega),
    inc32_hi J 56 (by omega) (by omega), inc32_hi J 48 (by omega) (by omega),
    inc32_hi J 40 (by omega) (by omega), inc32_hi J 32 (by omega) (by omega)]
  rfl

theorem splice_splice (bs x y : List (BitVec 8)) (off : Nat) (h : off + x.length ≤ bs.length)
    (hl : y.length = x.length) : splice (splice bs off x) off y = splice bs off y := by
  apply List.ext_getElem?
  intro i
  have l : (splice bs off x).length = bs.length := splice_length _ _ _ h
  rw [splice_getElem? _ _ _ _ (by omega), splice_getElem? _ _ _ _ (by omega),
    splice_getElem? _ _ _ _ (by omega), hl]
  by_cases h1 : i < off
  · simp [h1]
  · by_cases h2 : i < off + x.length
    · simp [h1, h2]
    · simp [h1, h2]

/-! ## The byte-wise XOR loop -/

/-- `cb` with the bytes `64 … 64+k-1` XORed with `iv` from offset `off`. -/
def xk (cb iv : List (BitVec 8)) (off k : Nat) : List (BitVec 8) :=
  cb.mapIdx fun i b => if 64 ≤ i ∧ i < 64 + k then b ^^^ iv.getD (off + (i - 64)) 0 else b

theorem xk_length (cb iv : List (BitVec 8)) (off k : Nat) : (xk cb iv off k).length = cb.length := by
  simp [xk]

theorem xk_zero (cb iv : List (BitVec 8)) (off : Nat) : xk cb iv off 0 = cb := by
  apply List.ext_getElem?
  intro i
  simp only [xk, List.getElem?_mapIdx, Nat.add_zero]
  cases cb[i]? with
  | none => rfl
  | some b => simp [show ¬ (64 ≤ i ∧ i < 64) by omega]

theorem xk_get (cb iv : List (BitVec 8)) (off k : Nat) (h : 64 + k < cb.length) :
    (xk cb iv off k)[64 + k]'(by rw [xk_length]; exact h) = cb[64 + k] := by
  simp [xk]

theorem xk_succ (cb iv : List (BitVec 8)) (off k : Nat) (h : 64 + k < cb.length) :
    (xk cb iv off k).set (64 + k) (cb[64 + k] ^^^ iv.getD (off + k) 0) = xk cb iv off (k + 1) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  by_cases hi : 64 + k = i
  · subst hi
    rw [if_pos rfl, if_pos (by rw [xk_length]; exact h)]
    simp only [xk, List.getElem?_mapIdx, List.getElem?_eq_getElem h, Option.map_some]
    rw [if_pos (by omega), show 64 + k - 64 = k by omega]
  · rw [if_neg hi]
    simp only [xk, List.getElem?_mapIdx]
    cases cb[i]? with
    | none => rfl
    | some b =>
      have : (64 ≤ i ∧ i < 64 + k) ↔ (64 ≤ i ∧ i < 64 + (k + 1)) := by omega
      simp only [Option.map_some, this]

theorem xk_splice (cb iv : List (BitVec 8)) (off n : Nat) (h : 64 + n ≤ cb.length)
    (hv : off + n ≤ iv.length) :
    xk cb iv off n = splice cb 64 (xorBytes (sl cb 64 n) (sl iv off n)) := by
  have l : (xorBytes (sl cb 64 n) (sl iv off n)).length = n := by
    simp [xorBytes, sl_length _ _ _ h, sl_length _ _ _ hv]
  apply List.ext_getElem?
  intro i
  rw [splice_getElem? _ _ _ _ (by omega), l]
  simp only [xk, List.getElem?_mapIdx]
  by_cases h1 : i < 64
  · rw [if_pos h1]
    cases cb[i]? with
    | none => rfl
    | some b => simp [show ¬ 64 ≤ i by omega]
  rw [if_neg h1]
  by_cases h2 : i < 64 + n
  · rw [if_pos h2]
    simp only [xorBytes, List.getElem?_zipWith, sl_getElem?, if_pos (show i - 64 < n by omega)]
    rw [show 64 + (i - 64) = i by omega, List.getElem?_eq_getElem (show i < cb.length by omega),
      List.getElem?_eq_getElem (show off + (i - 64) < iv.length by omega)]
    simp only [Option.map_some, if_pos (show 64 ≤ i ∧ i < 64 + n by omega),
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show off + (i - 64) < iv.length by omega), Option.getD_some]
  · rw [if_neg h2]
    cases cb[i]? with
    | none => rfl
    | some b => simp [show ¬ i < 64 + n by omega]

/-- The XOR loop at text offset `L`: `n` bytes of `iv` from offset `off` (address in `B`) XORed
into `ctx + 64` (address in `A`), index register `I`, scratch registers `D1`, `D2`. -/
theorem xor_loop {pl : Placement} {ex : String → Option (State → State)} (L : Nat)
    (A B D1 D2 I : BitVec 5) (cmpI : Instr) (gc : Gate cpu cmpI)
    (hA : A ≠ 31#5) (hB : B ≠ 31#5) (hD1 : D1 ≠ 31#5) (hD2 : D2 ≠ 31#5) (hI : I ≠ 31#5)
    (dA : A ≠ D1 ∧ A ≠ D2 ∧ A ≠ I) (dB : B ≠ D1 ∧ B ≠ D2 ∧ B ≠ I) (d12 : D1 ≠ D2)
    (d1I : D1 ≠ I) (d2I : D2 ≠ I)
    (f0 : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 L) =
      some (.ldr .W32 .B8 false (.gpr D1) (.RegOffset (.gpr A) (.gpr I) .UXTX 0)))
    (f1 : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (L + 4)) =
      some (.ldr .W32 .B8 false (.gpr D2) (.RegOffset (.gpr B) (.gpr I) .UXTX 0)))
    (f2 : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (L + 8)) =
      some (.logicalShift .W32 .EOR (.gpr D1) (.gpr D1) (.gpr D2) .LSL 0))
    (f3 : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (L + 12)) =
      some (.str .B8 (.gpr D1) (.RegOffset (.gpr A) (.gpr I) .UXTX 0)))
    (f4 : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (L + 16)) =
      some (.addSubImm .W64 .ADD (.gpr I) (.gpr I) 0x001#12 false))
    (f5 : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (L + 20)) =
      some cmpI)
    (f6 : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (L + 24)) =
      some (.bCond .NE 0xffffffffffffffe8#64))
    (n : Nat) (hn : n ≤ 16) (r00 : BitVec 5 → BitVec 64)
    (hcmp : ∀ (sb : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
        (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128),
      (∀ j : BitVec 5, j ≠ D1 → j ≠ D2 → j ≠ I → r j = r00 j) →
      ∃ ps' : PState, execInstWithSvc (evalSvc (P pl ex).svc) cmpI (mkS sb pc r sp ps m v) =
        mkS sb (pc + 4#64) r sp ps' m v ∧ ps'.z = decide (r I = BitVec.ofNat 64 n))
    {c q : BitVec 64} {cb iv : List (BitVec 8)} (off : Nat) (hcb : cb.length = 448)
    (hv : off + n ≤ iv.length) {roI : Bool} {F : SepProp}
    (hA0 : r00 A = c + 64#64) (hB0 : r00 B = q + BitVec.ofNat 64 off)
    {sb : State} (hrun : sb.status = .Running) {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop}
    (K : ∀ r ps m, (∀ j : BitVec 5, j ≠ D1 → j ≠ D2 → j ≠ I → r j = r00 j) →
      (m ⊨ (c ↦ₛ xk cb iv off n) ∗ bytesIn roI q iv ∗ F) → (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 (L + 28)) r sp ps m v) Q) :
    ∀ (d k : Nat), k + d + 1 = n → ∀ (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory),
      (∀ j : BitVec 5, j ≠ D1 → j ≠ D2 → j ≠ I → r j = r00 j) → r I = BitVec.ofNat 64 k →
      (m ⊨ (c ↦ₛ xk cb iv off k) ∗ bytesIn roI q iv ∗ F) → (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 L) r sp ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro k hk r ps m hr hrI hm hCL
    have hkn : k < n := by omega
    have h64 : 64 + k < cb.length := by omega
    have rd := readable_of_rw hm
    have rdv : Readable m q iv := readable_of_bytesIn (ro := roI)
      (F := (c ↦ₛ xk cb iv off k) ∗ F) (Satisfies.of_eq hm (by ac_rfl))
    have rA : r A = c + 64#64 := (hr A dA.1 dA.2.1 dA.2.2).trans hA0
    have rB : r B = q + BitVec.ofNat 64 off := (hr B dB.1 dB.2.1 dB.2.2).trans hB0
    have a1 : c + 64#64 + BitVec.ofNat 64 k = c + BitVec.ofNat 64 (64 + k) := add_add_ofNat c 64 k
    have a2 : q + BitVec.ofNat 64 off + BitVec.ofNat 64 k = q + BitVec.ofNat 64 (off + k) :=
      add_add_ofNat q off k
    have c1 : m.canRead (c + BitVec.ofNat 64 (64 + k)) 1 = true :=
      canRead_slice rd (64 + k) 1 (by rw [xk_length]; omega)
    have c2 : m.canRead (q + BitVec.ofNat 64 (off + k)) 1 = true :=
      canRead_slice rdv (off + k) 1 (by omega)
    have v1 : m.read8 (c + BitVec.ofNat 64 (64 + k)) = cb[64 + k] := by
      rw [read8_of rd (64 + k) (by rw [xk_length]; omega), xk_get cb iv off k h64]
    have v2 : m.read8 (q + BitVec.ofNat 64 (off + k)) = iv.getD (off + k) 0 := by
      rw [read8_of rdv (off + k) (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show off + k < iv.length by omega), Option.getD_some]
    -- ldrb D1
    refine Reach.mk hrun (f0 m hCL) ?_
    rw [ex_ldrb_reg _ _ _ hD1 hA hI (by rw [rA, hrI, a1]; exact c1), rA, hrI, a1, v1, pc4]
    -- ldrb D2
    refine Reach.mk hrun (f1 m hCL) ?_
    have uB : upd r D1 ((cb[64 + k]).zeroExtend 64) B = q + BitVec.ofNat 64 off := by
      rw [upd_ne _ _ dB.1, rB]
    have uI : upd r D1 ((cb[64 + k]).zeroExtend 64) I = BitVec.ofNat 64 k := by
      rw [upd_ne _ _ d1I.symm, hrI]
    rw [ex_ldrb_reg _ _ _ hD2 hB hI (by rw [uB, uI, a2]; exact c2), uB, uI, a2, v2, pc4,
      show L + 4 + 4 = L + 8 from rfl]
    -- eor
    refine Reach.mk hrun (f2 m hCL) ?_
    rw [ex_eor32 _ _ _ hD1 hD1 hD2, pc4]
    obtain ⟨b, hb⟩ : ∃ b, b = cb[64 + k] ^^^ iv.getD (off + k) 0 := ⟨_, rfl⟩
    obtain ⟨r3, hr3⟩ : ∃ r3, r3 = upd (upd (upd r D1 ((cb[64 + k]).zeroExtend 64)) D2
        ((iv.getD (off + k) 0).zeroExtend 64)) D1
        (((upd (upd r D1 ((cb[64 + k]).zeroExtend 64)) D2
            ((iv.getD (off + k) 0).zeroExtend 64) D1).truncate 32 ^^^
          (upd (upd r D1 ((cb[64 + k]).zeroExtend 64)) D2
            ((iv.getD (off + k) 0).zeroExtend 64) D2).truncate 32).zeroExtend 64) := ⟨_, rfl⟩
    rw [← hr3]
    have r3D : (r3 D1).truncate 8 = b := by
      rw [hr3, upd_same, upd_ne _ _ d12, upd_same, upd_same, hb]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show i < 32 by omega, show i < 64 by omega]
    have r3o : ∀ j : BitVec 5, j ≠ D1 → j ≠ D2 → r3 j = r j := by
      intro j h1 h2
      rw [hr3, upd_ne _ _ h1, upd_ne _ _ h2, upd_ne _ _ h1]
    have r3A : r3 A = c + 64#64 := (r3o A dA.1 dA.2.1).trans rA
    have r3I : r3 I = BitVec.ofNat 64 k := (r3o I d1I.symm d2I.symm).trans hrI
    clear hr3
    -- strb
    have w := sat_bytes_write hm (64 + k) (by rw [xk_length]; omega) b
    have cw : m.canWrite (c + BitVec.ofNat 64 (64 + k)) 1 = true := by
      refine canWrite_of fun i hi => ?_
      have : i = 0 := by omega
      subst this
      rw [show c + BitVec.ofNat 64 (64 + k) + BitVec.ofNat 64 0 = c + BitVec.ofNat 64 (64 + k)
        from BitVec.add_zero _]
      exact (sat_bytes_read hm (64 + k) (by rw [xk_length]; omega)).2.1
    rw [show L + 8 + 4 = L + 12 from rfl]
    refine Reach.mkC hrun hCL (f3 m hCL) fun hCL1 => ?_
    rw [ex_strb_reg _ _ _ hD1 hA hI (by rw [r3A, r3I, a1]; exact cw), r3A, r3I, a1, r3D]
      at hCL1 ⊢
    simp only [mkS_mem] at hCL1
    rw [pc4, show L + 12 + 4 = L + 16 from rfl]
    rw [hb, xk_succ cb iv off k h64, ← hb] at w
    generalize m.write8 (c + BitVec.ofNat 64 (64 + k)) b = m' at w hCL1 ⊢
    -- add
    refine Reach.mk hrun (f4 m' hCL1) ?_
    rw [ex_add_imm _ _ hI hI, r3I, pc4, show L + 16 + 4 = L + 20 from rfl,
      show BitVec.ofNat 64 k + (0x001#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (k + 1) by
        rw [BitVec.ofNat_add]; rfl]
    obtain ⟨r4, hr4⟩ : ∃ r4, r4 = upd r3 I (BitVec.ofNat 64 (k + 1)) := ⟨_, rfl⟩
    rw [← hr4]
    have r4o : ∀ j : BitVec 5, j ≠ D1 → j ≠ D2 → j ≠ I → r4 j = r00 j := by
      intro j h1 h2 h3
      rw [hr4, upd_ne _ _ h3, r3o j h1 h2, hr j h1 h2 h3]
    have r4I : r4 I = BitVec.ofNat 64 (k + 1) := by rw [hr4, upd_same]
    clear hr4
    -- cmp
    obtain ⟨ps', he, hz⟩ := hcmp sb (pl.base + BitVec.ofNat 64 (L + 20)) r4 sp ps m' v r4o
    refine Reach.mk hrun (f5 m' hCL1) ?_ (hg := gc)
    rw [he, pc4, show L + 20 + 4 = L + 24 from rfl]
    -- b.ne
    refine Reach.mk hrun (f6 m' hCL1) ?_
    rw [ex_bcond]
    have hzz : ps'.z = decide (k + 1 = n) := by
      rw [hz, r4I]
      by_cases h : k + 1 = n
      · simp [h]
      · have : BitVec.ofNat 64 (k + 1) ≠ BitVec.ofNat 64 n := by
          intro e
          have := congrArg BitVec.toNat e
          simp only [BitVec.toNat_ofNat] at this
          omega
        simp [h, this]
    have hc : ConditionHolds .NE ps' = !decide (k + 1 = n) := by
      simp only [ConditionHolds, hzz]
    rw [hc]
  · have e : k + 1 = n := by omega
    simp only [e, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [pc4, show L + 24 + 4 = L + 28 from rfl]
    rw [e] at w
    exact K r4 ps' m' r4o w hCL1
  · have e : k + 1 ≠ n := by omega
    simp only [e, decide_false, Bool.not_false, if_true]
    rw [show pl.base + BitVec.ofNat 64 (L + 24) + 0xffffffffffffffe8#64 =
      pl.base + BitVec.ofNat 64 L by
        rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
        congr 1
        rw [show BitVec.ofNat 64 24 + 0xffffffffffffffe8#64 = 0#64 from rfl, BitVec.add_zero]]
    exact ih (k + 1) (by omega) r4 ps' m' r4o r4I w hCL1

/-! ## The common end -/

/-- The memory during `setiv`. -/
def IvMem (pl : Placement) (c T : BitVec 64) (sav : List (BitVec 64)) (roK : Bool)
    (kp : BitVec 64) (ks : List (BitVec 8)) (roI : Bool) (q : BitVec 64) (iv : List (BitVec 8))
    (R : SepProp) (m : Memory) (cb : List (BitVec 8)) : Prop :=
  m ⊨ (c ↦ₛ cb) ∗ (T ↦ₛ words sav) ∗ memRegion (T - BitVec.ofNat 64 80) 80 ∗
    bytesIn roK kp ks ∗ bytesIn roI q iv ∗
    roData pl ∗ R

/-- What of the block call's frame the block function does not use. -/
def blockLeft (impl : AesImpl) (sp : BitVec 64) : SepProp :=
  match impl with
  | .v8 => memRegion (sp - BitVec.ofNat 64 80) 80
  | .c => emp

theorem low_eq (impl : AesImpl) (sp : BitVec 64) :
    memRegion (sp - BitVec.ofNat 64 80) 80 = blockFrame impl sp ∗ blockLeft impl sp := by
  cases impl <;> simp only [blockFrame, blockLeft, emp_sepConj, sepConj_emp]

theorem merge160 (x : BitVec 64) :
    memRegion (x - 80#64 - BitVec.ofNat 64 80) 80 ∗ memRegion (x - 80#64) 80 ⊢
      memRegion (x - 160#64) 160 := by
  have eb : x - 80#64 = (x - 80#64 - BitVec.ofNat 64 80) + BitVec.ofNat 64 80 := by bv_omega
  have ea : x - 80#64 - BitVec.ofNat 64 80 = x - 160#64 := by bv_omega
  have := memRegion_merge (x - 80#64 - BitVec.ofNat 64 80) (x - 80#64) 80 80 eb
    (by omega) (by omega)
  rw [← ea]
  exact this

theorem split160 (x : BitVec 64) :
    memRegion (x - 160#64) 160 ⊢
      memRegion (x - 80#64 - BitVec.ofNat 64 80) 80 ∗ memRegion (x - 80#64) 80 := by
  have eS : x - 160#64 + BitVec.ofNat 64 80 = x - 80#64 := by bv_omega
  have eL : x - 160#64 = x - 80#64 - BitVec.ofNat 64 80 := by bv_omega
  have := memRegion_split (x - 160#64) 80 80 (by omega)
  rw [eS] at this
  rw [← eL]
  exact this

theorem range80 (x : BitVec 64) (h : UserSpace.Range (x - BitVec.ofNat 64 160) 160) :
    UserSpace.Range (x - 80#64 - BitVec.ofNat 64 80) 80 := by
  have := Range_mono h (k := 80) (by omega)
  rw [show x - BitVec.ofNat 64 160 = x - 80#64 - BitVec.ofNat 64 80 by bv_omega] at this
  exact this

/-- The save area: `x21`–`x24` are saved only on the long path. -/
def ivSav (s0 : State) (a b c d : BitVec 64) : List (BitVec 64) :=
  [s0.regs.regs 29#5, s0.regs.regs 30#5, s0.regs.regs 19#5, s0.regs.regs 20#5, a, b, c, d,
   s0.regs.regs 25#5, s0.regs.regs 26#5]

/-- The `GhashRep` fields live in bytes 96-375. -/
theorem ghashRep_keep280 {pl : Placement} {pm : Bool} {H : BitVec 128} {cb cb' : List (BitVec 8)}
    (h : GhashRep pl pm H cb) (h1 : sl cb' 96 280 = sl cb 96 280) : GhashRep pl pm H cb' := by
  have e : ∀ off k, 96 ≤ off → off + k ≤ 376 → sl cb' off k = sl cb off k := by
    intro off k a b
    have e : ∀ l : List (BitVec 8), sl l off k = sl (sl l 96 280) (off - 96) k := fun l => by
      rw [sl_sl _ _ _ _ _ (by omega), show 96 + (off - 96) = off by omega]
    rw [e cb', h1, ← e cb]
  have u : ∀ off, 96 ≤ off → off + 8 ≤ 376 → uAt 8 cb' off = uAt 8 cb off := fun off a b =>
    uAt_of_sl 8 _ _ off 8 (Nat.le_refl _) (e off 8 a b)
  refine ghashRep_mk ?_ (by rw [u 360 (by omega) (by omega)]; exact ghashRep_360 h)
    (by rw [u 368 (by omega) (by omega)]; exact ghashRep_368 h)
  rw [e 96 (htLen pm) (by omega) (by cases pm <;> decide)]
  exact ghashRep_ht h

/-- What the representation says of the context bytes that `setiv` keeps. -/
structure Keyed (pl : Placement) (cfg : GcmCfg) (kp : BitVec 64) (key cb : List (BitVec 8)) :
    Prop where
  len : cb.length = 448
  rep : GhashRep pl cfg.pmull (hashKey key) cb
  enc : uAt 8 cb 384 = (opensslDebianAesGcmAllLib.fnAddr pl (blockFn cfg.impl)).toNat
  key : uAt 8 cb 392 = kp.toNat

/-- Bytes 96-375 and 384-399 are kept. -/
theorem Keyed.keep {pl : Placement} {cfg : GcmCfg} {kp : BitVec 64} {key cb cb' : List (BitVec 8)}
    (h : Keyed pl cfg kp key cb) (hl : cb'.length = 448) (h1 : sl cb' 96 280 = sl cb 96 280)
    (h2 : sl cb' 384 16 = sl cb 384 16) : Keyed pl cfg kp key cb' := by
  have u2 : ∀ off, 384 ≤ off → off + 8 ≤ 400 → uAt 8 cb' off = uAt 8 cb off := by
    intro off a b
    refine uAt_of_sl 8 _ _ off 8 (Nat.le_refl _) ?_
    have e : ∀ l : List (BitVec 8), sl l off 8 = sl (sl l 384 16) (off - 384) 8 := fun l => by
      rw [sl_sl _ _ _ _ _ (by omega), show 384 + (off - 384) = off by omega]
    rw [e cb', h2, ← e cb]
  refine ⟨hl, ghashRep_keep280 h.rep h1, ?_, ?_⟩
  · rw [u2 384 (by omega) (by omega), h.enc]
  · rw [u2 392 (by omega) (by omega), h.key]

/-- A store into bytes `[off, off + new.length)` outside the kept fields. -/
theorem Keyed.splice {pl : Placement} {cfg : GcmCfg} {kp : BitVec 64} {key cb : List (BitVec 8)}
    (h : Keyed pl cfg kp key cb) (off : Nat) (new : List (BitVec 8))
    (hn : off + new.length ≤ 96 ∨ (376 ≤ off ∧ off + new.length ≤ 384)) :
    Keyed pl cfg kp key (splice cb off new) := by
  have hl : off + new.length ≤ cb.length := by have := h.len; omega
  refine h.keep (by rw [splice_length _ _ _ hl, h.len]) ?_ ?_
  · rw [sl_splice_ne _ _ _ _ _ hl (by omega)]
  · rw [sl_splice_ne _ _ _ _ _ hl (by omega)]

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_setiv` from text offset 59404: `EK0`, the counter, the epilogue -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu] {cfg : GcmCfg}

theorem sp80_cells {s0 : State} {m : Memory} {F : SepProp} {a b c d : BitVec 64}
    (h : m ⊨ ((s0.sp - 80#64) ↦ₛ words (ivSav s0 a b c d)) ∗ F) (i : Nat) (hi : i < 10)
    (x : BitVec 64) (hx : x = s0.sp - 80#64 + BitVec.ofNat 64 (8 * i)) :
    m.canRead x 8 = true ∧ m.read64 x = (ivSav s0 a b c d)[i]'(by simpa [ivSav] using hi) := by
  subst hx
  exact words_read h i (by simpa [ivSav] using hi)

theorem iv_common {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {s0 : State} (hal : s0.sp &&& 0b1111#64 = 0#64) {kp : BitVec 64}
    {ks iv : List (BitVec 8)} {st : GcmAbs} {roK roI : Bool} {R : SepProp} {key : List (BitVec 8)}
    (hkey : st.key = key) (hks : KeyOk cfg.impl key ks) (hcc : CfgCpu cpu cfg)
    (hrc : UserSpace.Range (s0.regs.regs 0#5) 448) (hrk : UserSpace.Range kp ks.length)
    (hro : Bnd (roData pl))
    (hrs : UserSpace.Range (s0.sp - 80#64 - BitVec.ofNat 64 80) 80)
    (sb : State) (hrun : sb.status = .Running) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) {cb : List (BitVec 8)} {a b c d : BitVec 64}
    (hk : Keyed pl cfg kp key cb) (h48 : sl cb 48 16 = List.replicate 16 0)
    (h376 : sl cb 376 8 = List.replicate 8 0)
    (hY : sl cb 0 16 = bytesOfBlock (preCounter key iv))
    (r19 : (r 19#5).truncate 32 = (preCounter key iv).extractLsb' 0 32 + 1#32)
    (r26 : r 26#5 = s0.regs.regs 0#5)
    (rhi : ∀ k : BitVec 5, k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 27#5 ∨ k = 28#5 →
      r k = s0.regs.regs k)
    (hv : VK s0 v)
    (hm : IvMem pl (s0.regs.regs 0#5) (s0.sp - 80#64) (ivSav s0 a b c d) roK kp ks roI
      (s0.regs.regs 1#5) iv R m cb)
    (hCL : (P pl ex).CodeLoaded m) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 59404) r (s0.sp - 80#64) ps m v)
      (Done pl (gcmSetivSpec 160 gcmRepAll cpu pl) (cfg, roK, kp, ks, st, roI, iv) R s0) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable hE
  have hTal := sp80_al hal
  generalize hc : s0.regs.regs 0#5 = cx at hm r26 hrc
  unfold IvMem at hm
  have hl := hk.len
  -- stp xzr, xzr, [x26, #0x40]
  have w1 := sat_write64' hm 64 (by omega) 0#64
  have l1 : (splice cb 64 (unpack64 0#64)).length = 448 := by
    rw [splice_length _ _ _ (by simp; omega), hl]
  have w2 := sat_write64' w1.2 72 (by omega) 0#64
  have a1 : cx + 0x40#64 + 8#64 = cx + BitVec.ofNat 64 72 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mkC hrun hCL (iv_f hP hCL 73 59404
    (ins := .stp .W64 .xzr .xzr (.Offset (.gpr 26#5) 0x40#64)) rfl (by omega) rfl) fun hCL1 => ?_
  rw [ex_stp_xzr _ (by decide) _ (by rw [r26]; exact w1.1) (by rw [r26, a1]; exact (sat_write64' hm 72 (by omega) 0#64).1),
    r26, a1] at hCL1 ⊢
  simp only [mkS_mem] at hCL1
  rw [pc4]
  have m2 := w2.2
  obtain ⟨cb1, hcb1⟩ : ∃ cb1, cb1 = splice (splice cb 64 (unpack64 0#64)) 72 (unpack64 0#64) :=
    ⟨_, rfl⟩
  rw [← hcb1] at m2
  rw [show cx + 0x40#64 = cx + BitVec.ofNat 64 64 from rfl] at hCL1 ⊢
  generalize ((m.write64 (cx + BitVec.ofNat 64 64) 0#64).write64 (cx + BitVec.ofNat 64 72) 0#64)
    = m1 at m2 hCL1 ⊢
  have hk1 : Keyed pl cfg kp key cb1 := by
    rw [hcb1]; exact (hk.splice 64 _ (by simp)).splice 72 _ (by simp)
  have keep1 : ∀ o n, (o + n ≤ 64 ∨ 80 ≤ o) → sl cb1 o n = sl cb o n := by
    intro o n h
    rw [hcb1, sl_splice_ne _ _ _ _ _ (by simp; omega) (by simp; omega),
      sl_splice_ne _ _ _ _ _ (by simp; omega) (by simp; omega)]
  have xi1 : sl cb1 64 16 = List.replicate 16 0 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, sl_append_sl, hcb1,
      sl_splice_ne _ _ _ _ _ (by simp; omega) (by simp),
      sl_splice_same _ _ _ _ (by simp; omega) (unpack64_length _),
      sl_splice_same _ _ _ _ (by simp; omega) (unpack64_length _)]
    rfl
  -- add x1, x26, #0x20
  refine Reach.mk hrun (iv_f hP hCL1 74 59408
    (ins := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 26#5) 0x020#12 false) rfl (by omega) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  -- ldp x3, x2, [x26, #0x180]
  have rd := readable_of_rw m2
  have l1' : cb1.length = 448 := hk1.len
  have f384 : m1.read64 (cx + 384#64) = opensslDebianAesGcmAllLib.fnAddr pl (blockFn cfg.impl) :=
    read64_fn rd 384 (by omega) hk1.enc
  have f392 : m1.read64 (cx + 392#64) = kp := read64_fn rd 392 (by omega) hk1.key
  have a3 : cx + 0x180#64 + 8#64 = cx + 392#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mk hrun (iv_f hP hCL1 75 59412
    (ins := .ldp .W64 false (.gpr 3#5) (.gpr 2#5) (.Offset (.gpr 26#5) 0x180#64)) rfl
    (by omega) rfl) ?_
  have u26 : ∀ x : BitVec 64, upd r 1#5 x 26#5 = cx := by
    intro x; rw [upd_ne _ _ (by decide), r26]
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _
    (by rw [u26]; exact canRead_slice rd 384 8 (by omega))
    (by rw [u26, a3]; exact canRead_slice rd 392 8 (by omega)), u26, a3,
    show cx + 0x180#64 = cx + 384#64 from rfl, f384, f392, pc4]
  -- mov x0, x26
  refine Reach.mk hrun (iv_f hP hCL1 76 59416
    (ins := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 26#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- blr x3
  refine Reach.mk hrun (iv_f hP hCL1 77 59420 (ins := .blr (.gpr 3#5)) rfl (by omega) rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  refine call_block (c := cx) (cb := cb1) (kp := kp) (ks := ks) (key := key) (roK := roK)
    (impl := cfg.impl) (hcpu := reqAes_of hcc)
    (F := ((s0.sp - 80#64) ↦ₛ words (ivSav s0 a b c d)) ∗ blockLeft cfg.impl (s0.sp - 80#64) ∗
      bytesIn roI (s0.regs.regs 1#5) iv ∗ R)
    hE hks
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26]; rfl)
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false])
    hrun hTal hCL1 l1' hrc hrk hro (fun _ => hrs)
    (Satisfies.of_eq m2 (by rw [low_eq cfg.impl]; ac_rfl)) fun sf hret hm3 => ?_
  have hpc : sf.pc = pl.base + BitVec.ofNat 64 59424 := by
    rw [hret.pc]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have kk : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k := by
    intro k h1 h2
    rw [hret.kept k h1 h2]
    have ne : ∀ j : BitVec 5, (j.toNat < 19 ∨ 30 ≤ j.toNat) → k ≠ j := by
      intro j hj e; subst e; omega
    rw [upd_ne _ _ (ne 30#5 (by decide)), upd_ne _ _ (ne 0#5 (by decide)),
      upd_ne _ _ (ne 2#5 (by decide)), upd_ne _ _ (ne 3#5 (by decide)),
      upd_ne _ _ (ne 1#5 (by decide))]
  have k19 := kk 19#5 (by decide) (by decide)
  have k26 : sf.regs.regs 26#5 = cx := (kk 26#5 (by decide) (by decide)).trans r26
  have khi : ∀ k : BitVec 5, k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 27#5 ∨ k = 28#5 →
      sf.regs.regs k = s0.regs.regs k := by
    intro k h
    have h' : 19 ≤ k.toNat ∧ k.toNat < 30 := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (kk k h'.1 h'.2).trans (rhi k h)
  have hv' : VK s0 sf.vregs.regs := hv.ret hret.vkept
  have hsp := hret.sp
  have hr := hret.running
  have hC := hret.code
  refine Reach.congr (mkS_self sf) ?_
  rw [hpc, hsp]
  clear hret
  generalize sf.regs.regs = r' at k19 k26 khi ⊢
  generalize sf.vregs.regs = v' at hv' ⊢
  generalize sf.pstate = ps'
  generalize sf.mem = m3 at hm3 hC ⊢
  have ey : sl cb1 0 16 = bytesOfBlock (preCounter key iv) := by
    rw [keep1 0 16 (by omega), hY]
  rw [ey] at hm3
  obtain ⟨E, hEdef⟩ : ∃ E, E = Fips197.encrypt key (bytesOfBlock (preCounter key iv)) := ⟨_, rfl⟩
  have lE : E.length = 16 := by rw [hEdef]; exact encrypt_length_k key _ (keyLenOk_of cfg.impl hks)
  rw [← hEdef] at hm3
  obtain ⟨cb2, hcb2⟩ : ∃ cb2, cb2 = splice cb1 32 E := ⟨_, rfl⟩
  rw [← hcb2] at hm3
  have l2 : cb2.length = 448 := by rw [hcb2, splice_length _ _ _ (by omega), l1']
  -- rev w0, w19
  refine Reach.mk hr (iv_f hP hC 78 59424
    (ins := .dataProc1 .W32 .REV (.gpr 0#5) (.gpr 19#5)) rfl (by omega) rfl) ?_
  rw [ex_rev_w _ _ (by decide) (by decide), k19, r19, pc4]
  -- str w0, [x26, #0xc]
  have w3 := sat_write32 hm3 12 (by omega) (brev32 ((preCounter key iv).extractLsb' 0 32 + 1#32))
  have v0 : ((((rev32_64 (((preCounter key iv).extractLsb' 0 32 + 1#32).zeroExtend 64)).truncate
      32).zeroExtend 64 : BitVec 64)).truncate 32 =
      brev32 ((preCounter key iv).extractLsb' 0 32 + 1#32) := by
    unfold brev32
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 64 by omega]
  have u26' : ∀ x : BitVec 64, upd r' 0#5 x 26#5 = cx := by
    intro x; rw [upd_ne _ _ (by decide), k26]
  refine Reach.mkC hr hC (iv_f hP hC 79 59428
    (ins := .str .W32 (.gpr 0#5) (.Offset (.gpr 26#5) 0xc#64)) rfl (by omega) rfl) fun hC4 => ?_
  rw [ex_strw _ _ (by decide) (by decide) _ (by rw [u26']; exact w3.1), u26', upd_same, v0]
    at hC4 ⊢
  simp only [mkS_mem] at hC4
  rw [pc4]
  have m4 := w3.2
  rw [show cx + BitVec.ofNat 64 12 = cx + 0xc#64 from rfl] at m4
  obtain ⟨cb3, hcb3⟩ : ∃ cb3, cb3 = splice cb2 12
      (leBytes 4 (brev32 ((preCounter key iv).extractLsb' 0 32 + 1#32))) := ⟨_, rfl⟩
  rw [← hcb3] at m4
  generalize m3.write32 (cx + 0xc#64) (brev32 ((preCounter key iv).extractLsb' 0 32 + 1#32))
    = m' at m4 hC4 ⊢
  have l3 : cb3.length = 448 := by
    rw [hcb3, splice_length _ _ _ (by rw [leBytes_length]; omega), l2]
  have keep3 : ∀ o n, 16 ≤ o → (o + n ≤ 32 ∨ 48 ≤ o) → sl cb3 o n = sl cb1 o n := by
    intro o n h1 h2
    rw [hcb3, sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega)
      (by rw [leBytes_length]; omega), hcb2, sl_splice_ne _ _ _ _ _ (by omega) (by omega)]
  have hk3 : Keyed pl cfg kp key cb3 :=
    hk1.keep l3 (keep3 _ _ (by omega) (by omega)) (keep3 _ _ (by omega) (by omega))
  -- the representation
  have rep : gcmRepAll cfg pl cx kp cb3 ⟨key, some iv, [], none⟩ := by
    refine ⟨hk3.rep, hk3.enc, hk3.key, ?_⟩
    have z48 : sl cb3 48 16 = List.replicate 16 0 := by
      rw [keep3 _ _ (by omega) (by omega), keep1 _ _ (by omega), h48]
    have z376 : sl cb3 376 8 = List.replicate 8 0 := by
      rw [keep3 _ _ (by omega) (by omega), keep1 _ _ (by omega), h376]
    have u0 : ∀ off, off + 8 ≤ 64 → 48 ≤ off → uAt 8 cb3 off = 0 := by
      intro off h1 h2
      have : sl cb3 off 8 = List.replicate 8 0 := by
        have e := sl_sl cb3 48 16 (off - 48) 8 (by omega)
        rw [show 48 + (off - 48) = off by omega, z48] at e
        rw [← e]
        unfold sl
        rw [List.drop_replicate, List.take_replicate]
        congr 1; omega
      rw [← uAt_sl 8 cb3 off 8 (Nat.le_refl _), this]; rfl
    have u4 : ∀ off, off + 4 ≤ 384 → 376 ≤ off → uAt 4 cb3 off = 0 := by
      intro off h1 h2
      have : sl cb3 off 4 = List.replicate 4 0 := by
        have e := sl_sl cb3 376 8 (off - 376) 4 (by omega)
        rw [show 376 + (off - 376) = off by omega, z376] at e
        rw [← e]
        unfold sl
        rw [List.drop_replicate, List.take_replicate]
        congr 1; omega
      rw [← uAt_sl 4 cb3 off 4 (Nat.le_refl _), this]; rfl
    show MsgRep cb3 key iv [] none
    refine ⟨?_, u0 48 (by omega) (by omega), u0 56 (by omega) (by omega), ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · show sl cb3 32 16 = _
      rw [hcb3, sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega)
        (by rw [leBytes_length]; omega), hcb2, sl_splice_same _ _ _ _ (by omega) lE, hEdef]
    · show sl cb3 0 16 = bytesOfBlock (inc32 (preCounter key iv))
      have e0 : sl cb2 0 16 = bytesOfBlock (preCounter key iv) := by
        rw [hcb2, sl_splice_ne _ _ _ _ _ (by omega) (by omega), ey]
      have : sl cb3 0 16 = splice (sl cb2 0 16) 12
          (leBytes 4 (brev32 ((preCounter key iv).extractLsb' 0 32 + 1#32))) := by
        have e : ∀ l : List (BitVec 8), l.length = 448 → sl l 0 16 = l.take 16 := fun l _ => rfl
        rw [hcb3]
        apply List.ext_getElem?
        intro i
        have l4 : (leBytes 4 (brev32 ((preCounter key iv).extractLsb' 0 32 + 1#32))).length = 4 :=
          leBytes_length _ _
        rw [sl_getElem?, splice_getElem? (sl cb2 0 16) _ _ _
          (by rw [sl_length _ _ _ (by omega)]; omega), splice_getElem? cb2 _ _ _ (by omega)]
        simp only [sl_getElem?, l4, Nat.zero_add]
        by_cases h1 : i < 12
        · simp [h1, show i < 16 by omega]
        by_cases h2 : i < 16
        · simp [h1, h2]
        · simp [h1, h2, show ¬ i < 12 + 4 by omega]
      rw [this, e0, bytesOfBlock_inc32]
    · intro h; exact absurd rfl h
    · rw [u4 376 (by omega) (by omega)]; omega
    · rw [u4 376 (by omega) (by omega)]; rfl
    · intro _; exact u4 376 (by omega) (by omega)
    · exact u4 380 (by omega) (by omega)
    · show sl cb3 64 16 = aadXi (hashKey key) []
      rw [keep3 _ _ (by omega) (by omega), xi1, aadXi_whole _ _ rfl, zeroPad16_of_mod [] rfl, ghash_nil]
      decide
  -- the epilogue
  have hs : m' ⊨ ((s0.sp - 80#64) ↦ₛ words (ivSav s0 a b c d)) ∗
      (memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ ((cx ↦ₛ cb3) ∗
      bytesIn roK kp ks ∗ roData pl ∗
      bytesIn roI (s0.regs.regs 1#5) iv ∗ R)) :=
    Satisfies.of_eq m4 (by rw [low_eq cfg.impl]; ac_rfl)
  have b0 : m'.canRead (s0.sp - 80#64) 8 = true ∧
      m'.read64 (s0.sp - 80#64) = s0.regs.regs 29#5 :=
    sp80_cells hs 0 (by omega) _ (BitVec.add_zero _).symm
  have b1 : m'.canRead (s0.sp - 80#64 + 8#64) 8 = true ∧
      m'.read64 (s0.sp - 80#64 + 8#64) = s0.regs.regs 30#5 := sp80_cells hs 1 (by omega) _ rfl
  have b2 : m'.canRead (s0.sp - 80#64 + 0x10#64) 8 = true ∧
      m'.read64 (s0.sp - 80#64 + 0x10#64) = s0.regs.regs 19#5 := sp80_cells hs 2 (by omega) _ rfl
  have b3 : m'.canRead (s0.sp - 80#64 + 0x18#64) 8 = true ∧
      m'.read64 (s0.sp - 80#64 + 0x18#64) = s0.regs.regs 20#5 := sp80_cells hs 3 (by omega) _ rfl
  have b8 : m'.canRead (s0.sp - 80#64 + 0x40#64) 8 = true ∧
      m'.read64 (s0.sp - 80#64 + 0x40#64) = s0.regs.regs 25#5 := sp80_cells hs 8 (by omega) _ rfl
  have b9 : m'.canRead (s0.sp - 80#64 + 0x48#64) 8 = true ∧
      m'.read64 (s0.sp - 80#64 + 0x48#64) = s0.regs.regs 26#5 := sp80_cells hs 9 (by omega) _ rfl
  have a2 : s0.sp - 80#64 + 0x10#64 + 8#64 = s0.sp - 80#64 + 0x18#64 := by
    rw [BitVec.add_assoc]; rfl
  have a8 : s0.sp - 80#64 + 0x40#64 + 8#64 = s0.sp - 80#64 + 0x48#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mk hr (iv_f hP hC4 80 59432
    (ins := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal b2.1 (by rw [a2]; exact b3.1), a2, b2.2,
    b3.2, pc4]
  refine Reach.mk hr (iv_f hP hC4 81 59436
    (ins := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64)) rfl (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal b8.1 (by rw [a8]; exact b9.1), a8, b8.2,
    b9.2, pc4]
  refine Reach.mk hr (iv_f hP hC4 82 59440
    (ins := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x50#64)) rfl (by omega)
    rfl) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hTal b0.1 b1.1, b0.2, b1.2, pc4,
    show s0.sp - 80#64 + 0x50#64 = s0.sp from BitVec.sub_add_cancel _ _]
  refine Reach.mk hr (iv_f hP hC4 83 59444 (ins := .hint 0x1d#7) rfl (by omega) rfl) ?_
  rw [ex_hint, pc4]
  refine Reach.mk hr (iv_f hP hC4 84 59448
    (ins := .moveWide .W64 .MOVZ (.gpr 0#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (iv_f hP hC4 85 59452
    (ins := .moveWide .W64 .MOVZ (.gpr 1#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (iv_f hP hC4 86 59456
    (ins := .moveWide .W64 .MOVZ (.gpr 2#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (iv_f hP hC4 87 59460
    (ins := .moveWide .W64 .MOVZ (.gpr 3#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (iv_f hP hC4 88 59464
    (ins := .moveWide .W64 .MOVZ (.gpr 4#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (iv_f hP hC4 89 59468
    (ins := .moveWide .W64 .MOVZ (.gpr 5#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (iv_f hP hC4 90 59472
    (ins := .moveWide .W64 .MOVZ (.gpr 16#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (iv_f hP hC4 91 59476
    (ins := .moveWide .W64 .MOVZ (.gpr 17#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (iv_f hP hC4 92 59480 (ins := .ret (.gpr 30#5)) rfl (by omega) rfl) ?_
  rw [ex_ret]
  refine Reach.done (done_of_mkS hr ?_ rfl ?_ hv' ?_)
  · simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  · intro k h1 h2
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    have g := fun (k : BitVec 5) h => khi k h
    interval_cases j <;>
      simp (config := {decide := true}) only [upd_apply, if_true, if_false] <;>
      exact g _ (by decide)
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  simp only [gcmSetivSpec, e0, e1, hc, hkey, sepConj_assoc]
  refine gcmCtx_sat cb3 l3 rep ?_
  have hlen : 8 * (ivSav s0 a b c d).length = 80 := rfl
  have wr := words_region (s0.sp - 80#64) (ivSav s0 a b c d)
  rw [hlen] at wr
  have fr := sat_sep_mono (Satisfies.of_eq hs
    (Q := (memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗
      ((s0.sp - 80#64) ↦ₛ words (ivSav s0 a b c d))) ∗ ((cx ↦ₛ cb3) ∗
      bytesIn roK kp ks ∗ roData pl ∗
      bytesIn roI (s0.regs.regs 1#5) iv ∗ R)) (by ac_rfl))
    (Entails.trans (sepConj_mono (Entails.refl _) wr) (merge160 s0.sp))
  exact Satisfies.of_eq fr (by simp only [stackFrame]; ac_rfl)

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_setiv` for IV lengths other than 12: GHASH of the IV -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu] {cfg : GcmCfg}

theorem unpack64_xor (a b : BitVec 64) :
    unpack64 (a ^^^ b) = xorBytes (unpack64 a) (unpack64 b) := by
  simp [unpack64, xorBytes, BitVec.extractLsb'_xor]

theorem unpack64_read64 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    unpack64 (m.read64 (a + BitVec.ofNat 64 off)) = sl bs off 8 := by
  apply List.ext_getElem
  · rw [unpack64_length, sl_length _ _ _ hn]
  · intro j h1 h2
    rw [unpack64_length] at h1
    rw [unpack64_getElem _ _ h1, read64_of h off hn j h1]
    simp [sl]

theorem leBytes4_read32 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) :
    leBytes 4 (m.read32 (a + BitVec.ofNat 64 off)) = sl bs off 4 := by
  apply List.ext_getElem
  · rw [leBytes_length, sl_length _ _ _ hn]
  · intro j h1 h2
    rw [leBytes_length] at h1
    rw [leBytes_getElem, read32_of h off hn j h1]
    simp [sl]

theorem leBytes4_inj (a b : BitVec 32) (h : leBytes 4 a = leBytes 4 b) : a = b := by
  simp only [leBytes, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have g : ∀ k, a.extractLsb' k 8 = b.extractLsb' k 8 → ∀ j < 8,
      a.getLsbD (k + j) = b.getLsbD (k + j) := by
    intro k e j hj
    have := congrArg (fun x : BitVec 8 => x.getLsbD j) e
    simpa [BitVec.getLsbD_extractLsb', hj] using this
  by_cases c0 : i < 8
  · simpa using g 0 h0 i c0
  by_cases c1 : i < 16
  · have := g 8 h1 (i - 8) (by omega)
    rwa [show 8 + (i - 8) = i by omega] at this
  by_cases c2 : i < 24
  · have := g 16 h2 (i - 16) (by omega)
    rwa [show 16 + (i - 16) = i by omega] at this
  · have := g 24 h3 (i - 24) (by omega)
    rwa [show 24 + (i - 24) = i by omega] at this

/-- Bytes 12–15 of a block are the byte reverse of its low 32 bits. -/
theorem sl_bytesOfBlock12 (J : BitVec 128) :
    sl (bytesOfBlock J) 12 4 = leBytes 4 (brev32 (J.extractLsb' 0 32)) := by
  rw [leBytes_brev32]
  have l : ∀ k, k + 8 ≤ 32 → (J.extractLsb' 0 32).extractLsb' k 8 = J.extractLsb' k 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show k + i < 32 by omega]
  rw [l 24 (by omega), l 16 (by omega), l 8 (by omega), l 0 (by omega)]
  rfl

theorem brev32_brev32 (w : BitVec 32) : brev32 (brev32 w) = w := by
  unfold brev32 rev32_64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
  interval_cases i <;> simp

theorem and_not15 (x : BitVec 64) :
    x &&& 0xfffffffffffffff0#64 = BitVec.ofNat 64 (x.toNat / 16 * 16) := by
  have e : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

theorem and_15 (x : BitVec 64) : x &&& 0x000000000000000f#64 = BitVec.ofNat 64 (x.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  have : (0x000000000000000f#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

/-- The registers common to every path past the saves. -/
structure IvRegs (s0 : State) (len : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  r19 : r 19#5 = s0.regs.regs 0#5 + 64#64
  r21 : r 21#5 = BitVec.ofNat 64 len
  r23 : r 23#5 = s0.regs.regs 0#5 + 96#64
  r26 : r 26#5 = s0.regs.regs 0#5
  r27 : r 27#5 = s0.regs.regs 27#5
  r28 : r 28#5 = s0.regs.regs 28#5

theorem IvRegs.congr {s0 : State} {len : Nat} {r r' : BitVec 5 → BitVec 64}
    (h : IvRegs s0 len r) (e : ∀ k : BitVec 5, k = 19#5 ∨ k = 21#5 ∨ k = 23#5 ∨ k = 26#5 ∨
      k = 27#5 ∨ k = 28#5 → r' k = r k) : IvRegs s0 len r' where
  r19 := (e _ (by simp)).trans h.r19
  r21 := (e _ (by simp)).trans h.r21
  r23 := (e _ (by simp)).trans h.r23
  r26 := (e _ (by simp)).trans h.r26
  r27 := (e _ (by simp)).trans h.r27
  r28 := (e _ (by simp)).trans h.r28

theorem IvRegs.upd {s0 : State} {len : Nat} {r : BitVec 5 → BitVec 64} (h : IvRegs s0 len r)
    (j : BitVec 5) (y : BitVec 64)
    (hj : j ≠ 19#5 ∧ j ≠ 21#5 ∧ j ≠ 23#5 ∧ j ≠ 26#5 ∧ j ≠ 27#5 ∧ j ≠ 28#5) :
    IvRegs s0 len (AesGcmAllFw.upd r j y) :=
  h.congr fun k hk => by
    rw [upd_ne]
    obtain ⟨a, b, c, d, e, f⟩ := hj
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [a.symm, b.symm, c.symm, d.symm, e.symm, f.symm]

theorem IvRegs.ret {s0 : State} {len : Nat} {r : BitVec 5 → BitVec 64} (h : IvRegs s0 len r)
    {sf : State} (hk : KeptRegs sf r) : IvRegs s0 len sf.regs.regs :=
  h.congr fun k hk' => by
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by decide) (by decide)

theorem IvRegs.agree {s0 : State} {len : Nat} {r r' : BitVec 5 → BitVec 64} {D1 D2 I : BitVec 5}
    (h : IvRegs s0 len r) (e : ∀ j : BitVec 5, j ≠ D1 → j ≠ D2 → j ≠ I → r' j = r j)
    (hj : ∀ j : BitVec 5, j = D1 ∨ j = D2 ∨ j = I →
      j ≠ 19#5 ∧ j ≠ 21#5 ∧ j ≠ 23#5 ∧ j ≠ 26#5 ∧ j ≠ 27#5 ∧ j ≠ 28#5) :
    IvRegs s0 len r' :=
  h.congr fun k hk => by
    refine e k ?_ ?_ ?_
    all_goals
      intro he
      have := hj k (by simp [he])
      obtain ⟨a, b, c, d, e', f⟩ := this
      rcases hk with h' | h' | h' | h' | h' | h'
      exacts [a h', b h', c h', d h', e' h', f h']

/-- What is fixed through the hashing: the context before `Xi` is touched, `cbL`. -/
structure Base (pl : Placement) (cfg : GcmCfg) (kp : BitVec 64) (key cbL : List (BitVec 8)) : Prop where
  keyed : Keyed pl cfg kp key cbL
  z48 : sl cbL 48 16 = List.replicate 16 0
  z376 : sl cbL 376 8 = List.replicate 8 0

theorem Base.xi {pl : Placement} {kp : BitVec 64} {key cbL : List (BitVec 8)}
    (h : Base pl cfg kp key cbL) (X : List (BitVec 8)) (hX : X.length = 16) :
    Keyed pl cfg kp key (splice cbL 64 X) ∧ sl (splice cbL 64 X) 64 16 = X ∧
      (splice cbL 64 X).length = 448 := by
  have l := h.keyed.len
  exact ⟨h.keyed.splice 64 X (by omega), sl_splice_same _ _ _ _ (by omega) hX,
    by rw [splice_length _ _ _ (by omega), l]⟩

/-- The fixed data of a run past the saves. -/
structure Ctx (cpu : Arm64.V2.Cpu) (pl : Placement) (cfg : GcmCfg) (ex : String → Option (State → State)) (s0 : State)
    (ks iv key cbL : List (BitVec 8)) (st : GcmAbs) (kp : BitVec 64) : Prop where
  env : EnvOk pl ex
  al : s0.sp &&& 0b1111#64 = 0#64
  hkey : st.key = key
  hks : KeyOk cfg.impl key ks
  cc : CfgCpu cpu cfg
  rc : UserSpace.Range (s0.regs.regs 0#5) 448
  rk : UserSpace.Range kp ks.length
  ro : Bnd (roData pl)
  rs : UserSpace.Range (s0.sp - 80#64 - BitVec.ofNat 64 80) 80
  len : 8 * iv.length < 2 ^ 64
  not12 : iv.length ≠ 12
  base : Base pl cfg kp key cbL

/-- From the length block (text offset 59340) to the end. -/
theorem iv_len {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
    {ks iv key cbL : List (BitVec 8)} {st : GcmAbs} {kp : BitVec 64} {roK roI : Bool}
    {R : SepProp} (g : Ctx cpu pl cfg ex s0 ks iv key cbL st kp)
    (sb : State) (hrun : sb.status = .Running) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (hr : IvRegs s0 iv.length r) (hv : VK s0 v)
    (hm : IvMem pl (s0.regs.regs 0#5) (s0.sp - 80#64)
      (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5) (s0.regs.regs 23#5) (s0.regs.regs 24#5))
      roK kp ks roI (s0.regs.regs 1#5) iv R m
      (splice cbL 64 (bytesOfBlock (ghashBytes (hashKey key) (zeroPad16 iv)))))
    (hCL : (P pl ex).CodeLoaded m) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 59340) r (s0.sp - 80#64) ps m v)
      (Done pl (gcmSetivSpec 160 gcmRepAll cpu pl) (cfg, roK, kp, ks, st, roI, iv) R s0) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hE := g.env
  have hP := placeable hE
  have hTal := sp80_al g.al
  obtain ⟨G, hG⟩ : ∃ G, G = ghashBytes (hashKey key) (zeroPad16 iv) := ⟨_, rfl⟩
  rw [← hG] at hm
  obtain ⟨hkX, xiX, lX⟩ := g.base.xi (bytesOfBlock G) (bytesOfBlock_length _)
  obtain ⟨cbX, hcbX⟩ : ∃ cbX, cbX = splice cbL 64 (bytesOfBlock G) := ⟨_, rfl⟩
  rw [← hcbX] at hm hkX xiX lX
  generalize hc : s0.regs.regs 0#5 = c at hm
  have r19 := hr.r19; have r23 := hr.r23; have r26 := hr.r26
  rw [hc] at r19 r23 r26
  unfold IvMem at hm
  have rd := readable_of_rw hm
  obtain ⟨x1, hx1⟩ : ∃ x1, m.read64 (c + 72#64) = x1 := ⟨_, rfl⟩
  -- ldr x1, [x26, #0x48]
  refine Reach.mk hrun (iv_f hP hCL 57 59340
    (ins := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 26#5) 0x48#64)) rfl (by omega) rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by rw [r26]; exact canRead_slice rd 72 8 (by omega)), r26,
    show c + 0x48#64 = c + 72#64 from rfl, hx1, pc4]
  -- lsl x0, x21, #3
  refine Reach.mk hrun (iv_f hP hCL 58 59344
    (ins := .bitfield .W64 .UBFM (.gpr 0#5) (.gpr 21#5) 61 60) rfl (by omega) rfl) ?_
  rw [ex_ubfm_lsl3 _ _ (by decide) (by decide), pc4]
  have f368 : m.read64 (c + 368#64) = opensslDebianAesGcmAllLib.fnAddr pl (gmultName cfg.pmull) :=
    read64_fn rd 368 (by omega) (ghashRep_368 hkX.rep)
  -- ldr x2, [x26, #0x170]
  refine Reach.mk hrun (iv_f hP hCL 59 59348
    (ins := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 26#5) 0x170#64)) rfl (by omega) rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26]
        exact canRead_slice rd 368 8 (by omega))]
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26,
    show c + 0x170#64 = c + 368#64 from rfl, f368, hr.r21]
  rw [pc4]
  -- rev x0, x0
  refine Reach.mk hrun (iv_f hP hCL 60 59352
    (ins := .dataProc1 .W64 .REV (.gpr 0#5) (.gpr 0#5)) rfl (by omega) rfl) ?_
  rw [ex_rev _ _ (by decide) (by decide), pc4]
  -- eor x0, x1, x0
  refine Reach.mk hrun (iv_f hP hCL 61 59356
    (ins := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 1#5) (.gpr 0#5) .LSL 0) rfl (by omega)
    rfl) ?_
  rw [ex_eor64 _ _ _ (by decide) (by decide) (by decide), pc4]
  obtain ⟨y, hy⟩ : ∃ y, y = x1 ^^^ Arm64.rev64 (BitVec.ofNat 64 iv.length <<< 3) := ⟨_, rfl⟩
  have w := sat_write64' hm 72 (by omega) y
  refine Reach.mkC hrun hCL (iv_f hP hCL 62 59360
    (ins := .str .X64 (.gpr 0#5) (.Offset (.gpr 26#5) 0x48#64)) rfl (by omega) rfl)
    fun hCL1 => ?_
  rw [ex_str64_gpr _ _ (by decide) (by decide) _
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26]
        exact w.1)] at hCL1 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26,
    show c + 0x48#64 = c + BitVec.ofNat 64 72 from rfl, ← hy, mkS_mem] at hCL1 ⊢
  rw [pc4]
  have m1 := w.2
  obtain ⟨cbY, hcbY⟩ : ∃ cbY, cbY = splice cbX 72 (unpack64 y) := ⟨_, rfl⟩
  rw [← hcbY] at m1
  generalize m.write64 (c + BitVec.ofNat 64 72) y = m' at m1 hCL1 ⊢
  have hkY : Keyed pl cfg kp key cbY := by
    rw [hcbY]; exact hkX.splice 72 _ (by simp)
  have keepY : ∀ o n, (o + n ≤ 72 ∨ 80 ≤ o) → sl cbY o n = sl cbX o n := by
    intro o n h
    rw [hcbY, sl_splice_ne _ _ _ _ _ (by simp; omega) (by simp; omega)]
  obtain ⟨t, ht⟩ : ∃ t, t = List.replicate 8 (0#8) ++ be64 (8 * iv.length) := ⟨_, rfl⟩
  have tl : t.length = 16 := by rw [ht]; simp [be64]
  have xiY : sl cbY 64 16 = xorBytes (bytesOfBlock G) t := by
    have split : bytesOfBlock G = sl cbX 64 8 ++ sl cbX 72 8 := by
      rw [← xiX, show (16 : Nat) = 8 + 8 from rfl, sl_append_sl]
    have e72 : sl cbY 72 8 = xorBytes (sl cbX 72 8) (be64 (8 * iv.length)) := by
      rw [hcbY, sl_splice_same _ _ _ _ (by simp; omega) (unpack64_length _), hy, unpack64_xor,
        ← hx1, show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl,
        unpack64_read64 rd 72 (by omega),
        unpack_rev_len _ iv.length (by have := g.len; rw [BitVec.toNat_ofNat]; omega)]
    have l8 : (sl cbX 64 8).length = 8 := sl_length _ _ _ (by omega)
    rw [show (16 : Nat) = 8 + 8 from rfl, sl_append_sl, keepY 64 8 (by omega), e72, split, ht]
    unfold xorBytes
    rw [List.zipWith_append (by rw [l8, List.length_replicate])]
    congr 1
    exact (xorBytes_zeros _ 8 l8).symm
  -- mov x1, x23; mov x0, x19
  refine Reach.mk hrun (iv_f hP hCL1 63 59364
    (ins := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 23#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (iv_f hP hCL1 64 59368
    (ins := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (iv_f hP hCL1 65 59372 (ins := .blr (.gpr 2#5)) rfl (by omega) rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  refine call_gmult (c := c) (cb := cbY) (H := hashKey key) (pm := cfg.pmull) (hcpu := reqPmull_of g.cc)
    (F := ((s0.sp - 80#64) ↦ₛ words (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5)
        (s0.regs.regs 23#5) (s0.regs.regs 24#5))) ∗
        memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ bytesIn roK kp ks ∗
      bytesIn roI (s0.regs.regs 1#5) iv ∗ R) hE
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r23])
    hrun hTal hCL1 hkY.len (ghashRep_ht hkY.rep) (hc ▸ g.rc) g.ro (Satisfies.of_eq m1 (by ac_rfl)) fun sf hret hm3 => ?_
  have J : Sp80038D.mul (blockOfBytes (sl cbY 64 16)) (hashKey key) = preCounter key iv := by
    rw [xiY, blockOfBytes_xor _ _ (by rw [bytesOfBlock_length, tl]), blockOfBytes_bytesOfBlock,
      hG, ← ghash_snoc _ _ _ (zeroPad16_length_mod iv) tl, ht]
    unfold preCounter
    rw [if_neg g.not12, List.append_assoc]
    exact rfl
  rw [J] at hm3
  have hpc : sf.pc = pl.base + BitVec.ofNat 64 59376 := by
    rw [hret.pc]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have hr' : IvRegs s0 iv.length sf.regs.regs := by
    refine IvRegs.ret ?_ hret.kept
    exact ((((((hr.upd 1#5 _ (by decide)).upd 0#5 _ (by decide)).upd 2#5 _ (by decide)).upd
      0#5 _ (by decide)).upd 0#5 _ (by decide)).upd 1#5 _ (by decide)).upd 0#5 _ (by decide)
      |>.upd 30#5 _ (by decide)
  have hv' : VK s0 sf.vregs.regs := hv.ret hret.vkept
  have hsp := hret.sp
  have hrn := hret.running
  have hC := hret.code
  refine Reach.congr (mkS_self sf) ?_
  rw [hpc, hsp]
  clear hret
  generalize sf.regs.regs = r' at hr' ⊢
  generalize sf.vregs.regs = v' at hv' ⊢
  generalize sf.pstate = ps'
  generalize sf.mem = m3 at hm3 hC ⊢
  obtain ⟨cbZ, hcbZ⟩ : ∃ cbZ, cbZ = splice cbY 64 (bytesOfBlock (preCounter key iv)) := ⟨_, rfl⟩
  rw [← hcbZ] at hm3
  have bl : (bytesOfBlock (preCounter key iv)).length = 16 := bytesOfBlock_length _
  have lY := hkY.len
  have hkZ : Keyed pl cfg kp key cbZ := by
    rw [hcbZ]; exact hkY.splice 64 _ (by omega)
  have xiZ : sl cbZ 64 16 = bytesOfBlock (preCounter key iv) := by
    rw [hcbZ, sl_splice_same _ _ _ _ (by omega) bl]
  have rd3 := readable_of_rw hm3
  have lZ := hkZ.len
  have s19 := hr'.r19; have s26 := hr'.r26
  rw [hc] at s19 s26
  -- ldr q31, [x26, #0x40]
  refine Reach.mk hrn (iv_f hP hC 66 59376
    (ins := .ldrSimd .Q128 31#5 (.Offset (.gpr 26#5) 0x40#64)) rfl (by omega) rfl) ?_
  rw [ex_ldrq_off _ _ (by decide) _ (by rw [s26]; exact canRead_slice rd3 64 16 (by omega)),
    s26, pc4]
  -- ldr w0, [x26, #0x4c]
  have w76 : m3.read32 (c + 0x4c#64) = brev32 ((preCounter key iv).extractLsb' 0 32) := by
    apply leBytes4_inj
    rw [show (0x4c#64 : BitVec 64) = BitVec.ofNat 64 76 from rfl,
      leBytes4_read32 rd3 76 (by omega), ← sl_bytesOfBlock12, ← xiZ, sl_sl _ _ _ _ _ (by omega)]
  refine Reach.mk hrn (iv_f hP hC 67 59380
    (ins := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 26#5) 0x4c#64)) rfl (by omega) rfl) ?_
  rw [ex_ldrw _ _ (by decide) (by decide) _
    (by rw [s26]; exact canRead_slice rd3 76 4 (by omega)), s26, w76, pc4]
  -- rev w0, w0
  refine Reach.mk hrn (iv_f hP hC 68 59384
    (ins := .dataProc1 .W32 .REV (.gpr 0#5) (.gpr 0#5)) rfl (by omega) rfl) ?_
  have z32 : ∀ z : BitVec 32, (z.zeroExtend 64).truncate 32 = z := by
    intro z
    apply BitVec.eq_of_toNat_eq
    have := z.isLt
    simp <;> omega
  rw [ex_rev_w _ _ (by decide) (by decide), upd_same, z32,
    show (rev32_64 ((brev32 ((preCounter key iv).extractLsb' 0 32)).zeroExtend 64)).truncate 32 =
      brev32 (brev32 ((preCounter key iv).extractLsb' 0 32)) from rfl, brev32_brev32, pc4]
  -- str q31, [x26]
  have w := sat_write128 hm3 0 (by omega) (m3.read128 (c + 0x40#64))
  have ec : c + BitVec.ofNat 64 0 = c + 0x0#64 := rfl
  have u26 : ∀ x y : BitVec 64, upd (upd r' 0#5 x) 0#5 y 26#5 = c := by
    intro x y; rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), s26]
  refine Reach.mkC hrn hC (iv_f hP hC 69 59388
    (ins := .strSimd .Q128 31#5 (.Offset (.gpr 26#5) 0x0#64)) rfl (by omega) rfl) fun hC4 => ?_
  rw [ex_strq_off _ _ (by decide) _ (by rw [u26, ← ec]; exact w.1), u26, ← ec, upd_same]
    at hC4 ⊢
  simp only [mkS_mem] at hC4
  rw [pc4]
  have m4 := w.2
  have val : leBytes 16 (m3.read128 (c + 0x40#64)) = bytesOfBlock (preCounter key iv) := by
    rw [show (0x40#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
      leBytes_read128 rd3 64 (by omega), xiZ]
  rw [val] at m4
  obtain ⟨cbW, hcbW⟩ : ∃ cbW, cbW = splice cbZ 0 (bytesOfBlock (preCounter key iv)) := ⟨_, rfl⟩
  rw [← hcbW] at m4
  generalize m3.write128 (c + BitVec.ofNat 64 0) (m3.read128 (c + 0x40#64)) = m5 at m4 hC4 ⊢
  -- add w19, w0, #1
  refine Reach.mk hrn (iv_f hP hC4 70 59392
    (ins := .addSubImm .W32 .ADD (.gpr 19#5) (.gpr 0#5) 0x001#12 false) rfl (by omega) rfl) ?_
  rw [ex_add32_imm _ _ (by decide) (by decide), upd_same, z32, pc4]
  have hs : m5 ⊨ ((s0.sp - 80#64) ↦ₛ words (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5)
      (s0.regs.regs 23#5) (s0.regs.regs 24#5))) ∗ ((c ↦ₛ cbW) ∗ memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ bytesIn roK kp ks ∗
      bytesIn roI (s0.regs.regs 1#5) iv ∗ roData pl ∗ R) :=
    Satisfies.of_eq m4 (by ac_rfl)
  have b4 : m5.canRead (s0.sp - 80#64 + 0x20#64) 8 = true ∧
      m5.read64 (s0.sp - 80#64 + 0x20#64) = s0.regs.regs 21#5 := sp80_cells hs 4 (by omega) _ rfl
  have b5 : m5.canRead (s0.sp - 80#64 + 0x28#64) 8 = true ∧
      m5.read64 (s0.sp - 80#64 + 0x28#64) = s0.regs.regs 22#5 := sp80_cells hs 5 (by omega) _ rfl
  have b6 : m5.canRead (s0.sp - 80#64 + 0x30#64) 8 = true ∧
      m5.read64 (s0.sp - 80#64 + 0x30#64) = s0.regs.regs 23#5 := sp80_cells hs 6 (by omega) _ rfl
  have b7 : m5.canRead (s0.sp - 80#64 + 0x38#64) 8 = true ∧
      m5.read64 (s0.sp - 80#64 + 0x38#64) = s0.regs.regs 24#5 := sp80_cells hs 7 (by omega) _ rfl
  have a4 : s0.sp - 80#64 + 0x20#64 + 8#64 = s0.sp - 80#64 + 0x28#64 := by
    rw [BitVec.add_assoc]; rfl
  have a6 : s0.sp - 80#64 + 0x30#64 + 8#64 = s0.sp - 80#64 + 0x38#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Reach.mk hrn (iv_f hP hC4 71 59396
    (ins := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal b4.1 (by rw [a4]; exact b5.1), a4, b4.2,
    b5.2, pc4]
  refine Reach.mk hrn (iv_f hP hC4 72 59400
    (ins := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)) rfl (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal b6.1 (by rw [a6]; exact b7.1), a6, b6.2,
    b7.2, pc4]
  have hkW : Keyed pl cfg kp key cbW := by
    rw [hcbW]; exact hkZ.splice 0 _ (by omega)
  have keepW : ∀ o n, 16 ≤ o → (o + n ≤ 64 ∨ 80 ≤ o) → sl cbW o n = sl cbL o n := by
    intro o n h1 h2
    rw [hcbW, sl_splice_ne _ _ _ _ _ (by omega) (by omega), hcbZ,
      sl_splice_ne _ _ _ _ _ (by omega) (by omega), keepY _ _ (by omega), hcbX,
      sl_splice_ne _ _ _ _ _ (by rw [bytesOfBlock_length]; have := g.base.keyed.len; omega)
        (by rw [bytesOfBlock_length]; omega)]
  refine iv_common (key := key) hE g.al (st := st) g.hkey g.hks g.cc g.rc g.rk g.ro g.rs sf hrn _ _ m5 _
    (cb := cbW) (a := s0.regs.regs 21#5) (b := s0.regs.regs 22#5) (c := s0.regs.regs 23#5)
    (d := s0.regs.regs 24#5) hkW (by rw [keepW _ _ (by omega) (by omega), g.base.z48])
    (by rw [keepW _ _ (by omega) (by omega), g.base.z376])
    (by rw [hcbW, sl_splice_same _ _ _ _ (by omega) bl]) ?_ ?_ ?_
    (hv'.upd 31#5 _ (by decide)) (by unfold IvMem; rw [hc]; exact Satisfies.of_eq m4 (by ac_rfl))
    hC4
  · simp (config := {decide := true}) only [upd_apply, if_true, if_false]
    rw [z32]; rfl
  · simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc, s26]
  · intro k hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, hr'.r27, hr'.r28]

/-- `Xi` after `w` whole blocks of the IV. -/
abbrev Gw (key iv : List (BitVec 8)) (w : Nat) : BitVec 128 :=
  ghashBytes (hashKey key) (iv.take (16 * w))

/-- The trailing partial block (text offset 59292). -/
theorem iv_tail {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
    {ks iv key cbL : List (BitVec 8)} {st : GcmAbs} {kp : BitVec 64} {roK roI : Bool}
    {R : SepProp} (g : Ctx cpu pl cfg ex s0 ks iv key cbL st kp)
    (w rem : Nat) (hlen : iv.length = 16 * w + rem) (h1 : 1 ≤ rem) (h2 : rem < 16)
    (sb : State) (hrun : sb.status = .Running) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (hr : IvRegs s0 iv.length r) (hv : VK s0 v)
    (r3 : r 3#5 = BitVec.ofNat 64 rem)
    (r20 : r 20#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * w))
    (hm : IvMem pl (s0.regs.regs 0#5) (s0.sp - 80#64)
      (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5) (s0.regs.regs 23#5) (s0.regs.regs 24#5))
      roK kp ks roI (s0.regs.regs 1#5) iv R m (splice cbL 64 (bytesOfBlock (Gw key iv w))))
    (hCL : (P pl ex).CodeLoaded m) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 59292) r (s0.sp - 80#64) ps m v)
      (Done pl (gcmSetivSpec 160 gcmRepAll cpu pl) (cfg, roK, kp, ks, st, roI, iv) R s0) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hE := g.env
  have hP := placeable hE
  have hTal := sp80_al g.al
  obtain ⟨hkT, xiT, lT⟩ := g.base.xi (bytesOfBlock (Gw key iv w)) (bytesOfBlock_length _)
  obtain ⟨cbT, hcbT⟩ : ∃ cbT, cbT = splice cbL 64 (bytesOfBlock (Gw key iv w)) := ⟨_, rfl⟩
  rw [← hcbT] at hm hkT xiT lT
  generalize hc : s0.regs.regs 0#5 = c at hm
  unfold IvMem at hm
  -- mov x0, #0
  refine Reach.mk hrun (iv_f hP hCL 45 59292
    (ins := .moveWide .W64 .MOVZ (.gpr 0#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = upd r 0#5 ((0x0000#16 : BitVec 16).zeroExtend 64) := ⟨_, rfl⟩
  rw [← hr1]
  have h1r : IvRegs s0 iv.length r1 := by rw [hr1]; exact hr.upd 0#5 _ (by decide)
  have r13 : r1 3#5 = BitVec.ofNat 64 rem := by rw [hr1, upd_ne _ _ (by decide), r3]
  have r120 : r1 20#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * w) := by
    rw [hr1, upd_ne _ _ (by decide), r20]
  have r10 : r1 0#5 = BitVec.ofNat 64 0 := by rw [hr1, upd_same]; rfl
  clear hr1
  have A0 : r1 19#5 = c + 64#64 := by rw [h1r.r19, hc]
  refine xor_loop (pl := pl) (ex := ex) 59296 19#5 20#5 1#5 2#5 0#5
    (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 3#5) .LSL 0)
    (by exact Gate.of_has HasBits.h (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun m h => iv_f hP h 46 59296 rfl (by omega) rfl)
    (fun m h => iv_f hP h 47 59300 rfl (by omega) rfl)
    (fun m h => iv_f hP h 48 59304 rfl (by omega) rfl)
    (fun m h => iv_f hP h 49 59308 rfl (by omega) rfl)
    (fun m h => iv_f hP h 50 59312 rfl (by omega) rfl)
    (fun m h => iv_f hP h 51 59316 rfl (by omega) rfl)
    (fun m h => iv_f hP h 52 59320 rfl (by omega) rfl)
    rem (by omega) r1 ?_ (c := c) (q := s0.regs.regs 1#5) (cb := cbT) (iv := iv) (16 * w)
    hkT.len (by omega) (roI := roI)
    (F := ((s0.sp - 80#64) ↦ₛ words (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5)
        (s0.regs.regs 23#5) (s0.regs.regs 24#5))) ∗
        memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ bytesIn roK kp ks ∗
      roData pl ∗ R)
    A0 r120 hrun (v := v) ?_ (rem - 1) 0 (by omega) r1 ps m (fun _ _ _ _ => rfl) r10
    (by rw [xk_zero]; exact Satisfies.of_eq hm (by ac_rfl)) hCL
  · intro sb' pc r' sp ps' m' v' hagree
    refine ⟨_, ex_cmp_reg _ _ (by decide) (by decide), ?_⟩
    rw [res_eq, hagree 3#5 (by decide) (by decide) (by decide), r13]
  intro r2 ps2 m2 hagree hm2 hC2
  have h2r : IvRegs s0 iv.length r2 := h1r.agree hagree (by
    intro j hj; rcases hj with rfl | rfl | rfl <;> decide)
  have s19 := h2r.r19; have s23 := h2r.r23; have s26 := h2r.r26
  rw [hc] at s19 s23 s26
  have xl : (xorBytes (sl cbT 64 rem) (sl iv (16 * w) rem)).length = rem := by
    have := hkT.len
    simp [xorBytes, sl_length cbT 64 rem (by omega), sl_length iv (16 * w) rem (by omega)]
  obtain ⟨cbU, hcbU⟩ : ∃ cbU, cbU = xk cbT iv (16 * w) rem := ⟨_, rfl⟩
  rw [← hcbU] at hm2
  have lT' := hkT.len
  have eU : cbU = splice cbT 64 (xorBytes (sl cbT 64 rem) (sl iv (16 * w) rem)) := by
    rw [hcbU, xk_splice _ _ _ _ (by omega) (by omega)]
  have hkU : Keyed pl cfg kp key cbU := by
    rw [eU]; exact hkT.splice 64 _ (by omega)
  have lU := hkU.len
  have xiU : sl cbU 64 16 = xorBytes (bytesOfBlock (Gw key iv w))
      (sl iv (16 * w) rem ++ List.replicate (16 - rem) 0) := by
    have d : sl cbU 64 16 = xorBytes (sl cbT 64 rem) (sl iv (16 * w) rem) ++
        sl cbT (64 + rem) (16 - rem) := by
      conv => lhs; rw [show (16 : Nat) = rem + (16 - rem) by omega]
      rw [sl_append_sl, eU, sl_splice_same _ _ _ _ (by omega) xl,
        sl_splice_ne _ _ _ _ _ (by omega) (by omega)]
    have split : bytesOfBlock (Gw key iv w) = sl cbT 64 rem ++ sl cbT (64 + rem) (16 - rem) := by
      rw [← xiT, ← sl_append_sl, show rem + (16 - rem) = 16 by omega]
    have l1 : (sl cbT 64 rem).length = rem := sl_length _ _ _ (by omega)
    have l2 : (sl iv (16 * w) rem).length = rem := sl_length _ _ _ (by omega)
    rw [d, split]
    unfold xorBytes
    rw [List.zipWith_append (by omega)]
    congr 1
    exact (xorBytes_zeros _ (16 - rem) (sl_length _ _ _ (by omega))).symm
  have rd := readable_of_rw hm2
  have f368 : m2.read64 (c + 368#64) = opensslDebianAesGcmAllLib.fnAddr pl (gmultName cfg.pmull) :=
    read64_fn rd 368 (by omega) (ghashRep_368 hkU.rep)
  refine Reach.mk hrun (iv_f hP hC2 53 (59296 + 28)
    (ins := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 26#5) 0x170#64)) rfl (by omega) rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by rw [s26]; exact canRead_slice rd 368 8 (by omega)), s26,
    show c + 0x170#64 = c + 368#64 from rfl, f368, pc4]
  refine Reach.mk hrun (iv_f hP hC2 54 59328
    (ins := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 23#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (iv_f hP hC2 55 59332
    (ins := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (iv_f hP hC2 56 59336 (ins := .blr (.gpr 2#5)) rfl (by omega) rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  refine call_gmult (c := c) (cb := cbU) (H := hashKey key) (pm := cfg.pmull) (hcpu := reqPmull_of g.cc)
    (F := ((s0.sp - 80#64) ↦ₛ words (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5)
        (s0.regs.regs 23#5) (s0.regs.regs 24#5))) ∗
        memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ bytesIn roK kp ks ∗
      bytesIn roI (s0.regs.regs 1#5) iv ∗ R) hE
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, s19])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, s23])
    hrun hTal hC2 lU (ghashRep_ht hkU.rep) (hc ▸ g.rc) g.ro (Satisfies.of_eq hm2 (by ac_rfl)) fun sf hret hm3 => ?_
  have G : Sp80038D.mul (blockOfBytes (sl cbU 64 16)) (hashKey key) =
      ghashBytes (hashKey key) (zeroPad16 iv) := by
    have tl : (sl iv (16 * w) rem ++ List.replicate (16 - rem) (0#8)).length = 16 := by
      rw [List.length_append, sl_length _ _ _ (by omega), List.length_replicate]; omega
    have wl : (iv.take (16 * w)).length % 16 = 0 := by
      rw [List.length_take]; omega
    have z : zeroPad16 iv = iv.take (16 * w) ++
        (sl iv (16 * w) rem ++ List.replicate (16 - rem) 0) := by
      unfold zeroPad16
      rw [← List.append_assoc, show sl iv (16 * w) rem = iv.drop (16 * w) from
          List.take_of_length_le (by rw [List.length_drop]; omega), List.take_append_drop,
        show (16 - iv.length % 16) % 16 = 16 - rem by omega]
    rw [xiU, blockOfBytes_xor _ _ (by rw [bytesOfBlock_length]; exact tl.symm),
      blockOfBytes_bytesOfBlock, z]
    exact (ghash_snoc _ _ _ wl tl).symm
  rw [G] at hm3
  have eF : splice cbU 64 (bytesOfBlock (ghashBytes (hashKey key) (zeroPad16 iv))) =
      splice cbL 64 (bytesOfBlock (ghashBytes (hashKey key) (zeroPad16 iv))) := by
    have lL := g.base.keyed.len
    have bT : (bytesOfBlock (Gw key iv w)).length = 16 := bytesOfBlock_length _
    have e2 : cbU = splice cbL 64 (sl cbU 64 16) := by
      have e3 : cbU = splice cbT 64 (sl cbU 64 16) := by
        apply List.ext_getElem?
        intro i
        rw [splice_getElem? _ _ _ _ (by omega), sl_length _ _ _ (by omega), sl_getElem?]
        by_cases c1 : i < 64
        · rw [if_pos c1, eU, splice_getElem? _ _ _ _ (by omega), if_pos c1]
        by_cases c2 : i < 64 + 16
        · rw [if_neg c1, if_pos c2, if_pos (by omega), show 64 + (i - 64) = i by omega]
        · rw [if_neg c1, if_neg c2, eU, splice_getElem? _ _ _ _ (by omega), xl, if_neg c1,
            if_neg (by omega)]
      conv => lhs; rw [e3, hcbT]
      exact splice_splice _ _ _ _ (by omega) (by rw [sl_length _ _ _ (by omega), bT])
    conv => lhs; rw [e2]
    exact splice_splice _ _ _ _ (by rw [sl_length _ _ _ (by omega)]; omega)
      (by rw [bytesOfBlock_length, sl_length _ _ _ (by omega)])
  rw [eF] at hm3
  have hpc : sf.pc = pl.base + BitVec.ofNat 64 59340 := by
    rw [hret.pc]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have hr' : IvRegs s0 iv.length sf.regs.regs := by
    refine IvRegs.ret ?_ hret.kept
    exact (((h2r.upd 2#5 _ (by decide)).upd 1#5 _ (by decide)).upd 0#5 _ (by decide)).upd
      30#5 _ (by decide)
  have hv' : VK s0 sf.vregs.regs := hv.ret hret.vkept
  have hsp := hret.sp
  have hrn := hret.running
  have hC := hret.code
  refine Reach.congr (mkS_self sf) ?_
  rw [hpc, hsp]
  exact iv_len g sf hrn _ _ _ _ hr' hv'
    (by unfold IvMem; rw [hc]; exact Satisfies.of_eq hm3 (by ac_rfl)) hC

/-- The loop over the whole blocks of the IV (text offset 59212), with `d + 1` blocks left. -/
theorem iv_blocks {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
    {ks iv key cbL : List (BitVec 8)} {st : GcmAbs} {kp : BitVec 64} {roK roI : Bool}
    {R : SepProp} (g : Ctx cpu pl cfg ex s0 ks iv key cbL st kp)
    (N : Nat) (hN : N = iv.length / 16) :
    ∀ (d j : Nat), j + d + 1 = N →
    ∀ (sb : State), sb.status = .Running → ∀ (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128), IvRegs s0 iv.length r → VK s0 v →
      r 20#5 = s0.regs.regs 1#5 →
      r 22#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * N) →
      r 24#5 = BitVec.ofNat 64 (iv.length - 16) →
      r 25#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * j) →
      IvMem pl (s0.regs.regs 0#5) (s0.sp - 80#64)
        (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5) (s0.regs.regs 23#5) (s0.regs.regs 24#5))
        roK kp ks roI (s0.regs.regs 1#5) iv R m (splice cbL 64 (bytesOfBlock (Gw key iv j))) →
      (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 59212) r (s0.sp - 80#64) ps m v)
        (Done pl (gcmSetivSpec 160 gcmRepAll cpu pl) (cfg, roK, kp, ks, st, roI, iv) R s0) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hE := g.env
  have hP := placeable hE
  have hTal := sp80_al g.al
  have hl64 : iv.length < 2 ^ 61 := by have := g.len; omega
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j hj sb hrun r ps m v hr hv r20 r22 r24 r25 hm hCL
    have hjl : 16 * j + 16 ≤ iv.length := by omega
    obtain ⟨hkT, xiT, lT⟩ := g.base.xi (bytesOfBlock (Gw key iv j)) (bytesOfBlock_length _)
    obtain ⟨cbT, hcbT⟩ : ∃ cbT, cbT = splice cbL 64 (bytesOfBlock (Gw key iv j)) := ⟨_, rfl⟩
    rw [← hcbT] at hm hkT xiT lT
    generalize hc : s0.regs.regs 0#5 = c at hm
    unfold IvMem at hm
    -- mov x3, #0
    refine Reach.mk hrun (iv_f hP hCL 25 59212
      (ins := .moveWide .W64 .MOVZ (.gpr 3#5) 0x0000#16 0) rfl (by omega) rfl) ?_
    rw [ex_movz64 _ (by decide), pc4]
    obtain ⟨r1, hr1⟩ : ∃ r1, r1 = upd r 3#5 ((0x0000#16 : BitVec 16).zeroExtend 64) := ⟨_, rfl⟩
    rw [← hr1]
    have h1r : IvRegs s0 iv.length r1 := by rw [hr1]; exact hr.upd 3#5 _ (by decide)
    have o1 : ∀ k : BitVec 5, k ≠ 3#5 → r1 k = r k := fun k h => by rw [hr1, upd_ne _ _ h]
    have r13 : r1 3#5 = BitVec.ofNat 64 0 := by rw [hr1, upd_same]; rfl
    clear hr1
    have A0 : r1 19#5 = c + 64#64 := by rw [h1r.r19, hc]
    have B0 : r1 25#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * j) := by
      rw [o1 _ (by decide), r25]
    refine xor_loop (pl := pl) (ex := ex) 59216 19#5 25#5 4#5 5#5 3#5
      (.addSubImm .W64 .SUBS .xzr (.gpr 3#5) 0x010#12 false)
      (by exact Gate.of_has HasBits.h (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun m h => iv_f hP h 26 59216 rfl (by omega) rfl)
      (fun m h => iv_f hP h 27 59220 rfl (by omega) rfl)
      (fun m h => iv_f hP h 28 59224 rfl (by omega) rfl)
      (fun m h => iv_f hP h 29 59228 rfl (by omega) rfl)
      (fun m h => iv_f hP h 30 59232 rfl (by omega) rfl)
      (fun m h => iv_f hP h 31 59236 rfl (by omega) rfl)
      (fun m h => iv_f hP h 32 59240 rfl (by omega) rfl)
      16 (by omega) r1 ?_ (c := c) (q := s0.regs.regs 1#5) (cb := cbT) (iv := iv) (16 * j)
      hkT.len hjl (roI := roI)
      (F := ((s0.sp - 80#64) ↦ₛ words (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5)
          (s0.regs.regs 23#5) (s0.regs.regs 24#5))) ∗
        memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ bytesIn roK kp ks ∗
        roData pl ∗ R)
      A0 B0 hrun (v := v) ?_ 15 0 (by omega) r1 ps m (fun _ _ _ _ => rfl) r13
      (by rw [xk_zero]; exact Satisfies.of_eq hm (by ac_rfl)) hCL
    · intro sb' pc r' sp ps' m' v' _
      refine ⟨_, ex_cmp_imm _ (by decide) _, ?_⟩
      rw [res_eq]; rfl
    intro r2 ps2 m2 hagree hm2 hC2
    have h2r : IvRegs s0 iv.length r2 := h1r.agree hagree (by
      intro j hj; rcases hj with rfl | rfl | rfl <;> decide)
    have s19 := h2r.r19; have s23 := h2r.r23; have s26 := h2r.r26
    rw [hc] at s19 s23 s26
    have o2 : ∀ k : BitVec 5, k ≠ 4#5 → k ≠ 5#5 → k ≠ 3#5 → r2 k = r k := fun k a b c =>
      (hagree k a b c).trans (o1 k c)
    have s20 : r2 20#5 = s0.regs.regs 1#5 := (o2 _ (by decide) (by decide) (by decide)).trans r20
    have s22 : r2 22#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * N) :=
      (o2 _ (by decide) (by decide) (by decide)).trans r22
    have s24 : r2 24#5 = BitVec.ofNat 64 (iv.length - 16) :=
      (o2 _ (by decide) (by decide) (by decide)).trans r24
    have s25 : r2 25#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * j) :=
      (o2 _ (by decide) (by decide) (by decide)).trans r25
    have lT' := hkT.len
    have xl : (xorBytes (sl cbT 64 16) (sl iv (16 * j) 16)).length = 16 := by
      simp [xorBytes, sl_length cbT 64 16 (by omega), sl_length iv (16 * j) 16 (by omega)]
    have eU : xk cbT iv (16 * j) 16 =
        splice cbL 64 (xorBytes (bytesOfBlock (Gw key iv j)) (sl iv (16 * j) 16)) := by
      have lL := g.base.keyed.len
      rw [xk_splice _ _ _ _ (by omega) (by omega), xiT, hcbT,
        splice_splice _ _ _ _ (by rw [bytesOfBlock_length]; omega)
          (by simp [xorBytes, bytesOfBlock_length, sl_length iv (16 * j) 16 hjl])]
    rw [eU] at hm2
    obtain ⟨X, hX⟩ : ∃ X, X = xorBytes (bytesOfBlock (Gw key iv j)) (sl iv (16 * j) 16) :=
      ⟨_, rfl⟩
    rw [← hX] at hm2
    have Xl : X.length = 16 := by rw [hX, ← xiT, xl]
    obtain ⟨hkU, xiU, lU⟩ := g.base.xi X Xl
    obtain ⟨cbU, hcbU⟩ : ∃ cbU, cbU = splice cbL 64 X := ⟨_, rfl⟩
    rw [← hcbU] at hm2 hkU xiU lU
    have rd := readable_of_rw hm2
    have f368 : m2.read64 (c + 368#64) = opensslDebianAesGcmAllLib.fnAddr pl (gmultName cfg.pmull) :=
      read64_fn rd 368 (by omega) (ghashRep_368 hkU.rep)
    refine Reach.mk hrun (iv_f hP hC2 33 (59216 + 28)
      (ins := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 26#5) 0x170#64)) rfl (by omega)
      rfl) ?_
    rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
      (by rw [s26]; exact canRead_slice rd 368 8 (by omega)), s26,
      show c + 0x170#64 = c + 368#64 from rfl, f368, pc4]
    refine Reach.mk hrun (iv_f hP hC2 34 59248
      (ins := .addSubImm .W64 .ADD (.gpr 25#5) (.gpr 25#5) 0x010#12 false) rfl (by omega) rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    refine Reach.mk hrun (iv_f hP hC2 35 59252
      (ins := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 23#5) .LSL 0) rfl (by omega) rfl) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    refine Reach.mk hrun (iv_f hP hC2 36 59256
      (ins := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) rfl (by omega) rfl) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    refine Reach.mk hrun (iv_f hP hC2 37 59260 (ins := .blr (.gpr 2#5)) rfl (by omega) rfl) ?_
    rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
    refine call_gmult (c := c) (cb := cbU) (H := hashKey key) (pm := cfg.pmull) (hcpu := reqPmull_of g.cc)
      (F := ((s0.sp - 80#64) ↦ₛ words (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5)
          (s0.regs.regs 23#5) (s0.regs.regs 24#5))) ∗
        memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ bytesIn roK kp ks ∗
        bytesIn roI (s0.regs.regs 1#5) iv ∗ R) hE
      (by simp (config := {decide := true}) only [upd_apply, if_true, if_false])
      (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, s19])
      (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, s23])
      hrun hTal hC2 lU (ghashRep_ht hkU.rep) (hc ▸ g.rc) g.ro (Satisfies.of_eq hm2 (by ac_rfl)) fun sf hret hm3 => ?_
    have G : Sp80038D.mul (blockOfBytes (sl cbU 64 16)) (hashKey key) = Gw key iv (j + 1) := by
      have tl : (sl iv (16 * j) 16).length = 16 := sl_length _ _ _ hjl
      have wl : (iv.take (16 * j)).length % 16 = 0 := by rw [List.length_take]; omega
      unfold Gw
      rw [xiU, hX, blockOfBytes_xor _ _ (by rw [bytesOfBlock_length]; exact tl.symm),
        blockOfBytes_bytesOfBlock, show 16 * (j + 1) = 16 * j + 16 by omega, List.take_add,
        ghash_snoc _ _ _ wl tl]
    have eF : splice cbU 64 (bytesOfBlock (Gw key iv (j + 1))) =
        splice cbL 64 (bytesOfBlock (Gw key iv (j + 1))) := by
      have lL := g.base.keyed.len
      rw [hcbU]
      exact splice_splice _ _ _ _ (by omega) (by rw [bytesOfBlock_length, Xl])
    rw [G, eF] at hm3
    have hpc : sf.pc = pl.base + BitVec.ofNat 64 59264 := by
      rw [hret.pc]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
    have hr' : IvRegs s0 iv.length sf.regs.regs := by
      refine IvRegs.ret ?_ hret.kept
      exact ((((h2r.upd 2#5 _ (by decide)).upd 25#5 _ (by decide)).upd 1#5 _ (by decide)).upd
        0#5 _ (by decide)).upd 30#5 _ (by decide)
    have t20 : sf.regs.regs 20#5 = s0.regs.regs 1#5 := by
      rw [hret.kept _ (by decide) (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, s20]
    have t22 : sf.regs.regs 22#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * N) := by
      rw [hret.kept _ (by decide) (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, s22]
    have t24 : sf.regs.regs 24#5 = BitVec.ofNat 64 (iv.length - 16) := by
      rw [hret.kept _ (by decide) (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, s24]
    have t25 : sf.regs.regs 25#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [hret.kept _ (by decide) (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, s25]
      rw [show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    have hv' : VK s0 sf.vregs.regs := hv.ret hret.vkept
    have hsp := hret.sp
    have hrn := hret.running
    have hC := hret.code
    refine Reach.congr (mkS_self sf) ?_
    rw [hpc, hsp]
    clear hret
    generalize sf.regs.regs = r' at hr' t20 t22 t24 t25 ⊢
    generalize sf.vregs.regs = v' at hv' ⊢
    generalize sf.pstate = ps'
    generalize sf.mem = m3 at hm3 hC ⊢
    -- cmp x22, x25
    refine Reach.mk hrn (iv_f hP hC 38 59264
      (ins := .addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 25#5) .LSL 0) rfl (by omega) rfl) ?_
    rw [ex_cmp_reg _ _ (by decide) (by decide), pc4]
    refine Reach.mk hrn (iv_f hP hC 39 59268
      (ins := .bCond .NE 0xffffffffffffffc8#64) rfl (by omega) rfl) ?_
    rw [ex_bcond, ne_cmp, t22, t25]
    have hm4 : IvMem pl (s0.regs.regs 0#5) (s0.sp - 80#64)
        (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5) (s0.regs.regs 23#5)
          (s0.regs.regs 24#5)) roK kp ks roI (s0.regs.regs 1#5) iv R m3
        (splice cbL 64 (bytesOfBlock (Gw key iv (j + 1)))) := by
      unfold IvMem; rw [hc]; exact Satisfies.of_eq hm3 (by ac_rfl)
  · -- the last block
    have e : j + 1 = N := by omega
    rw [if_neg (by rw [e]; simp), pc4]
    have hr1 := hr'
    -- and x24, x24, #~15
    refine Reach.mk hrn (iv_f hP hC 40 59272
      (ins := .logicalImm .W64 .AND (.gpr 24#5) (.gpr 24#5) 0xfffffffffffffff0#64) rfl (by omega)
      rfl) ?_
    rw [ex_and_imm _ _ (by decide) (by decide), pc4]
    refine Reach.mk hrn (iv_f hP hC 41 59276
      (ins := .addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 0x010#12 false) rfl (by omega) rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    refine Reach.mk hrn (iv_f hP hC 42 59280
      (ins := .addSubShift .W64 .ADD (.gpr 20#5) (.gpr 24#5) (.gpr 20#5) .LSL 0) rfl (by omega)
      rfl) ?_
    rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
    refine Reach.mk hrn (iv_f hP hC 43 59284
      (ins := .logicalImm .W64 .AND (.gpr 3#5) (.gpr 21#5) 0x000000000000000f#64) rfl (by omega)
      rfl) ?_
    rw [ex_and_imm _ _ (by decide) (by decide), pc4]
    obtain ⟨r3', hr3'⟩ : ∃ q, q = upd (upd (upd (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64))
        20#5 (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64) 20#5 +
          (0x010#12 : BitVec 12).zeroExtend 64)) 20#5
        (upd (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64)) 20#5
            (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64) 20#5 +
              (0x010#12 : BitVec 12).zeroExtend 64) 24#5 +
          upd (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64)) 20#5
            (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64) 20#5 +
              (0x010#12 : BitVec 12).zeroExtend 64) 20#5)) 3#5
        (upd (upd (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64))
            20#5 (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64) 20#5 +
              (0x010#12 : BitVec 12).zeroExtend 64)) 20#5
          (upd (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64)) 20#5
              (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64) 20#5 +
                (0x010#12 : BitVec 12).zeroExtend 64) 24#5 +
            upd (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64)) 20#5
              (upd r' 24#5 (r' 24#5 &&& 0xfffffffffffffff0#64) 20#5 +
                (0x010#12 : BitVec 12).zeroExtend 64) 20#5) 21#5 &&&
          0x000000000000000f#64) := ⟨_, rfl⟩
    rw [← hr3']
    have h3r : IvRegs s0 iv.length r3' := by
      rw [hr3']
      exact (((hr'.upd 24#5 _ (by decide)).upd 20#5 _ (by decide)).upd 20#5 _
        (by decide)).upd 3#5 _ (by decide)
    have u3 : r3' 3#5 = BitVec.ofNat 64 (iv.length % 16) := by
      rw [hr3']
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, hr'.r21]
      rw [and_15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show iv.length < 2 ^ 64 by omega)]
    have u20 : r3' 20#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * N) := by
      rw [hr3']
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, t20, t24]
      rw [and_not15, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show iv.length - 16 < 2 ^ 64 by omega),
        show 16 * N = (iv.length - 16) / 16 * 16 + 16 by omega, BitVec.ofNat_add,
        show (0x010#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 16 from rfl]
      ac_rfl
    clear hr3'
    refine Reach.mk hrn (iv_f hP hC 44 59288
      (ins := .cbz .W64 false (.gpr 3#5) 0x34#64) rfl (by omega) rfl) ?_
    rw [ex_cbz _ (by decide), u3]
    rw [e] at hm4
    by_cases hz : iv.length % 16 = 0
    · rw [if_pos (by rw [hz]), show pl.base + BitVec.ofNat 64 59288 + 0x34#64 =
        pl.base + BitVec.ofNat 64 59340 from pc_add _ 59288 52]
      have eG : Gw key iv N = ghashBytes (hashKey key) (zeroPad16 iv) := by
        unfold Gw
        rw [zeroPad16_of_mod iv hz, List.take_of_length_le (by omega)]
      rw [eG] at hm4
      exact iv_len g sf hrn _ _ _ _ h3r hv' hm4 hC
    · have hnz : BitVec.ofNat 64 (iv.length % 16) ≠ 0#64 := by
        intro e'
        have := congrArg BitVec.toNat e'
        simp only [BitVec.toNat_ofNat] at this
        omega
      rw [if_neg hnz, pc4]
      exact iv_tail g N (iv.length % 16) (by omega) (by omega) (by omega) sf hrn _ _ _ _ h3r hv'
        u3 u20 hm4 hC
  · -- more blocks
    have ne : s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * N) ≠
        s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * (j + 1)) := by
      intro e'
      have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp e')
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [if_pos (by simpa using ne), show pl.base + BitVec.ofNat 64 59268 + 0xffffffffffffffc8#64 =
      pl.base + BitVec.ofNat 64 59212 by
        rw [show (59268 : Nat) = 59212 + 56 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
          BitVec.add_assoc]
        congr 1]
    exact ih (j + 1) (by omega) sf hrn _ _ _ _ hr' hv' t20 t22 t24 t25 hm4 hC

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_setiv`: the prologue, the 12-byte path and the entry of the GHASH path -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu] {cfg : GcmCfg}

theorem lo32_iv12 (iv : List (BitVec 8)) (h : iv.length = 12) :
    (blockOfBytes (iv ++ [0, 0, 0, 1])).extractLsb' 0 32 = 1#32 := by
  have l : (iv ++ [0, 0, 0, 1]).length = 16 := by simp [h]
  have e := sl_bytesOfBlock12 (blockOfBytes (iv ++ [0, 0, 0, 1]))
  rw [bytesOfBlock_blockOfBytes _ l] at e
  have s : sl (iv ++ [0, 0, 0, 1]) 12 4 = [0, 0, 0, 1] := by
    unfold sl; rw [List.drop_left' h]; rfl
  rw [s] at e
  have e' : leBytes 4 (brev32 1#32) =
      leBytes 4 (brev32 ((blockOfBytes (iv ++ [0, 0, 0, 1])).extractLsb' 0 32)) := by
    rw [← e]; decide
  have := congrArg brev32 (leBytes4_inj _ _ e')
  rw [brev32_brev32, brev32_brev32] at this
  exact this.symm

theorem keyOk_len (impl : AesImpl) {key ks : List (BitVec 8)} (h : KeyOk impl key ks) :
    ks.length = 244 := by
  cases impl
  · exact h.2.1
  · exact h.2.1

theorem setiv_ok : publicOk "CRYPTO_gcm128_setiv" (gcmSetivSpec 160 gcmRepAll) := by
  refine publicOk_ofW 59112 (by unfold opensslDebianAesGcmAllLib; decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpreW hal hCL
  have hP := placeable hE
  have hTal := sp80_al hal
  obtain ⟨cfg, roK, kp, ks, st, roI, iv⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  obtain ⟨hrc0, hro, R', hY⟩ := split_ctx_pre (Rep := gcmRepAll) hpreW
  have hY2 := within_split' hY
  have hpre := unwithin hpreW
  simp only [gcmSetivSpec, e0, e1, e2, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcfg, hks, h2, h8⟩, hpre⟩ := hpre
  haveI := hasBits_of hcfg
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hrk : UserSpace.Range kp ks.length :=
    rng_bytesIn (F := UserSpace.within (bytesIn roI (s0.regs.regs 1#5) iv ∗ stackFrame s0 160) ∗ R')
      hY2 (by rw [keyOk_len _ hks]; omega)
  have hY3 := within_split' (Satisfies.of_eq hY2 (by ac_rfl) :
    s0.mem ⊨ UserSpace.within (bytesIn roI (s0.regs.regs 1#5) iv ∗ stackFrame s0 160) ∗
      (UserSpace.within (bytesIn roK kp ks) ∗ R'))
  have hrs160 : UserSpace.Range (s0.sp - BitVec.ofNat 64 160) 160 :=
    rng_stack (F := UserSpace.within (bytesIn roI (s0.regs.regs 1#5) iv) ∗
      (UserSpace.within (bytesIn roK kp ks) ∗ R')) (Satisfies.of_eq hY3 (by ac_rfl)) (by omega)
  have hrs := range80 s0.sp hrs160
  obtain ⟨cb, hcb, hR, hm⟩ := sat_gcmCtx hpre
  obtain ⟨key, hkey⟩ : ∃ key, st.key = key := ⟨_, rfl⟩
  rw [hkey] at hks
  obtain ⟨hgr, r384, r392, _⟩ := hR
  rw [hkey] at hgr
  have hk0 : Keyed pl cfg kp key cb := ⟨hcb, hgr, r384, r392⟩
  have hx2 : s0.regs.regs 2#5 = BitVec.ofNat 64 iv.length := by
    apply BitVec.eq_of_toNat_eq
    rw [h2, BitVec.toNat_ofNat]; omega
  generalize hc : s0.regs.regs 0#5 = c at hm hk0
  -- the save area
  have hm0 := sat_sep_mono (Satisfies.of_eq hm (by simp only [stackFrame]; ac_rfl :
    _ = memRegion (s0.sp - 160#64) 160 ∗ ((c ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      bytesIn roI (s0.regs.regs 1#5) iv ∗ roData pl ∗ R))) (split160 s0.sp)
  obtain ⟨ws, hwl, hm2⟩ := sat_words (n := 10) (a := s0.sp - 80#64)
    (F := memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ (c ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      bytesIn roI (s0.regs.regs 1#5) iv ∗ roData pl ∗ R)
    (Satisfies.of_eq hm0 (by ac_rfl)) (by omega)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, rfl⟩ := ten ws hwl
  have espT : s0.sp + 0xffffffffffffffb0#64 = s0.sp - 80#64 := by bv_omega
  refine Reach.congr (s' := mkS s0 (pl.base + BitVec.ofNat 64 59112) s0.regs.regs s0.sp
    s0.pstate s0.mem s0.vregs.regs) (by rw [← hpc]; exact mkS_self s0) ?_
  -- paciasp, movi
  refine Reach.mk hrun (iv_f hP hCL 0 59112 (ins := .hint 0x19#7) rfl (by omega) rfl) ?_
  rw [ex_hint, pc4]
  refine Reach.mk hrun (iv_f hP hCL 1 59116
    (ins := .simdImmShift true false 0x0#4 0x0#3 0x00#5 0x00#5 0x1f#5) rfl (by omega) rfl) ?_
  rw [ex_movi0, pc4]
  -- stp x29, x30, [sp, #-0x50]!
  have s01 := words_write2 hm2 0 (by simp) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  rw [show s0.sp - 80#64 + BitVec.ofNat 64 (8 * 0) = s0.sp - 80#64 from BitVec.add_zero _] at s01
  refine Reach.mkC hrun hCL (iv_f hP hCL 2 59120
    (ins := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffb0#64)) rfl
    (by omega) rfl) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [espT]; exact s01.1)
    (by rw [espT]; exact s01.2.1), espT] at hCL1 ⊢
  rw [pc4]
  have m1 := s01.2.2
  simp only [mkS_mem] at hCL1
  generalize (Memory.write64 (s0.mem.write64 (s0.sp - 80#64) (s0.regs.regs 29#5))
    (s0.sp - 80#64 + 8#64) (s0.regs.regs 30#5)) = ma at m1 hCL1 ⊢
  refine Reach.mk hrun (iv_f hP hCL1 3 59124
    (ins := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) rfl (by omega) rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  have s23 := words_write2 m1 2 (by simp) (s0.regs.regs 19#5) (s0.regs.regs 20#5)
  refine Reach.mkC hrun hCL1 (iv_f hP hCL1 4 59128
    (ins := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by omega) rfl)
    fun hCL2 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by exact s23.1) (by exact s23.2.1)]
    at hCL2 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_mem] at hCL2 ⊢
  rw [pc4]
  have m2 : ((ma.write64 (s0.sp - 80#64 + 0x10#64) (s0.regs.regs 19#5)).write64
      (s0.sp - 80#64 + 0x10#64 + 8#64) (s0.regs.regs 20#5)) ⊨ _ := s23.2.2
  generalize ((ma.write64 (s0.sp - 80#64 + 0x10#64) (s0.regs.regs 19#5)).write64
      (s0.sp - 80#64 + 0x10#64 + 8#64) (s0.regs.regs 20#5)) = mb at m2 hCL2 ⊢
  refine Reach.mk hrun (iv_f hP hCL2 5 59132
    (ins := .logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  have s89 := words_write2 m2 8 (by simp) (s0.regs.regs 25#5) (s0.regs.regs 26#5)
  refine Reach.mkC hrun hCL2 (iv_f hP hCL2 6 59136
    (ins := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64)) rfl (by omega) rfl)
    fun hCL3 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by exact s89.1) (by exact s89.2.1)]
    at hCL3 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_mem] at hCL3 ⊢
  rw [pc4]
  have m3 : ((mb.write64 (s0.sp - 80#64 + 0x40#64) (s0.regs.regs 25#5)).write64
      (s0.sp - 80#64 + 0x40#64 + 8#64) (s0.regs.regs 26#5)) ⊨ _ := s89.2.2
  generalize ((mb.write64 (s0.sp - 80#64 + 0x40#64) (s0.regs.regs 25#5)).write64
      (s0.sp - 80#64 + 0x40#64 + 8#64) (s0.regs.regs 26#5)) = mc at m3 hCL3 ⊢
  refine Reach.mk hrun (iv_f hP hCL3 7 59140
    (ins := .logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 0#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc]
  -- str q31, [x0, #0x30]
  have hsave : IvMem pl c (s0.sp - 80#64) (ivSav s0 w4 w5 w6 w7) roK kp ks roI
      (s0.regs.regs 1#5) iv R mc cb := by
    unfold IvMem ivSav
    exact Satisfies.of_eq m3 (by
      simp only [List.set_cons_zero, List.set_cons_succ]
      ac_rfl)
  clear m1 m2 m3 s01 s23 s89 hm2 hm hpre
  unfold IvMem at hsave
  have w48 := sat_write128 hsave 48 (by omega) 0#128
  refine Reach.mkC hrun hCL3 (iv_f hP hCL3 8 59144
    (ins := .strSimd .Q128 31#5 (.Offset (.gpr 0#5) 0x30#64)) rfl (by omega) rfl) fun hCL4 => ?_
  rw [ex_strq_off _ _ (by decide) _
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc]
        exact w48.1)] at hCL4 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc, mkS_mem,
    show c + 0x30#64 = c + BitVec.ofNat 64 48 from rfl] at hCL4 ⊢
  rw [pc4]
  have m4 := w48.2
  obtain ⟨cbA, hcbA⟩ : ∃ cbA, cbA = splice cb 48 (leBytes 16 0#128) := ⟨_, rfl⟩
  rw [← hcbA] at m4
  generalize mc.write128 (c + BitVec.ofNat 64 48) 0#128 = md at m4 hCL4 ⊢
  have lA : cbA.length = 448 := by
    rw [hcbA, splice_length _ _ _ (by rw [leBytes_length]; omega), hcb]
  -- str xzr, [x0, #0x178]
  have w376 := sat_write64' m4 376 (by omega) 0#64
  refine Reach.mkC hrun hCL4 (iv_f hP hCL4 9 59148
    (ins := .str .X64 .xzr (.Offset (.gpr 0#5) 0x178#64)) rfl (by omega) rfl) fun hCL5 => ?_
  rw [ex_str64_xzr _ (by decide) _
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc]
        exact w376.1)] at hCL5 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc, mkS_mem,
    show c + 0x178#64 = c + BitVec.ofNat 64 376 from rfl] at hCL5 ⊢
  rw [pc4]
  have m5 := w376.2
  obtain ⟨cbB, hcbB⟩ : ∃ cbB, cbB = splice cbA 376 (unpack64 0#64) := ⟨_, rfl⟩
  rw [← hcbB] at m5
  generalize md.write64 (c + BitVec.ofNat 64 376) 0#64 = m' at m5 hCL5 ⊢
  have lB : cbB.length = 448 := by
    rw [hcbB, splice_length _ _ _ (by rw [unpack64_length]; omega), lA]
  have z16 : leBytes 16 (0#128) = List.replicate 16 (0#8) := by decide
  have z8 : unpack64 (0#64) = List.replicate 8 (0#8) := by decide
  have hkB : Keyed pl cfg kp key cbB := by
    refine hk0.keep lB ?_ ?_
    · rw [hcbB, sl_splice_ne _ _ _ _ _ (by rw [unpack64_length]; omega) (by omega), hcbA,
        sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega)
          (by rw [leBytes_length]; omega)]
    · rw [hcbB, sl_splice_ne _ _ _ _ _ (by rw [unpack64_length]; omega)
          (by rw [unpack64_length]; omega), hcbA,
        sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega)
          (by rw [leBytes_length]; omega)]
  have base : Base pl cfg kp key cbB := by
    refine ⟨hkB, ?_, ?_⟩
    · rw [hcbB, sl_splice_ne _ _ _ _ _ (by rw [unpack64_length]; omega) (by omega), hcbA,
        sl_splice_same _ _ _ _ (by rw [leBytes_length]; omega) (leBytes_length _ _), z16]
      exact rfl
    · rw [hcbB, sl_splice_same _ _ _ _ (by rw [unpack64_length]; omega) (unpack64_length _), z8]
      exact rfl
  -- cmp x2, #12
  refine Reach.mk hrun (iv_f hP hCL5 10 59152
    (ins := .addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x00c#12 false) rfl (by omega) rfl) ?_
  rw [ex_cmp_imm _ (by decide), pc4]
  obtain ⟨r, hr⟩ : ∃ r : BitVec 5 → BitVec 64, r =
      upd (upd (upd s0.regs.regs 29#5 (s0.sp - 80#64 + (0x000#12 : BitVec 12).zeroExtend 64))
        20#5 (s0.regs.regs 1#5)) 26#5 c := ⟨_, rfl⟩
  rw [← hr]
  have r0 : r 0#5 = c := by
    rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc]
  have r1 : r 1#5 = s0.regs.regs 1#5 := by
    rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have r2 : r 2#5 = BitVec.ofNat 64 iv.length := by
    rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, hx2]
  have r20 : r 20#5 = s0.regs.regs 1#5 := by
    rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have r26 : r 26#5 = c := by
    rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have rhi : ∀ k : BitVec 5, k = 19#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 27#5 ∨
      k = 28#5 → r k = s0.regs.regs k := by
    intro k hk
    rw [hr]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  clear hr
  have hv : VK s0 (upd s0.vregs.regs 31#5 0#128) :=
    VK.upd (v := s0.vregs.regs) (fun _ _ _ => rfl) 31#5 _ (by decide)
  have rv31 : upd s0.vregs.regs 31#5 0#128 31#5 = 0#128 := upd_same _ _ _
  generalize upd s0.vregs.regs 31#5 0#128 = v at hv rv31 ⊢
  -- b.eq
  refine Reach.mk hrun (iv_f hP hCL5 11 59156 (ins := .bCond .EQ 0x148#64) rfl (by omega) rfl) ?_
  have flag : ConditionHolds .EQ (AddWithCarry64 (r 2#5)
      (~~~((0x00c#12 : BitVec 12).zeroExtend 64)) true).2 = decide (iv.length = 12) := by
    simp only [ConditionHolds, res_eq, r2]
    by_cases h : iv.length = 12
    · rw [h]; rfl
    · have : BitVec.ofNat 64 iv.length ≠ (0x00c#12 : BitVec 12).zeroExtend 64 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, show ((0x00c#12 : BitVec 12).zeroExtend 64).toNat = 12 from rfl]
          at this
        omega
      simp only [decide_eq_false h, decide_eq_false this]
  rw [ex_bcond, flag]
  by_cases h12 : iv.length = 12
  · -- the 96-bit IV
    rw [if_pos (by exact decide_eq_true h12), show pl.base + BitVec.ofNat 64 59156 + 0x148#64 =
      pl.base + BitVec.ofNat 64 59484 from pc_add _ 59156 328]
    have rdI : Readable m' (s0.regs.regs 1#5) iv := readable_of_bytesIn (ro := roI)
      (F := (c ↦ₛ cbB) ∗ ((s0.sp - 80#64) ↦ₛ words (ivSav s0 w4 w5 w6 w7)) ∗
        memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ bytesIn roK kp ks ∗ roData pl ∗ R)
      (Satisfies.of_eq m5 (by ac_rfl))
    obtain ⟨a, ha⟩ : ∃ a, m'.read64 (s0.regs.regs 1#5 + 0x0#64) = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, m'.read32 (s0.regs.regs 1#5 + 0x8#64) = b := ⟨_, rfl⟩
    have ua : unpack64 a = sl iv 0 8 := by
      rw [← ha, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact unpack64_read64 rdI 0 (by omega)
    have ub : leBytes 4 b = sl iv 8 4 := by
      rw [← hb, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      exact leBytes4_read32 rdI 8 (by omega)
    refine Reach.mk hrun (iv_f hP hCL5 93 59484
      (ins := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 20#5) 0x0#64)) rfl (by omega) rfl) ?_
    rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
      (by rw [r20]; exact canRead_slice rdI 0 8 (by omega)), r20, ha, pc4]
    refine Reach.mk hrun (iv_f hP hCL5 94 59488
      (ins := .moveWide .W32 .MOVZ (.gpr 1#5) 0x0100#16 16) rfl (by omega) rfl) ?_
    rw [ex_movz32_hw _ (by decide), pc4]
    refine Reach.mk hrun (iv_f hP hCL5 95 59492
      (ins := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 20#5) 0x8#64)) rfl (by omega) rfl) ?_
    rw [ex_ldrw _ _ (by decide) (by decide) _
      (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r20]
          exact canRead_slice rdI 8 4 (by omega))]
    simp (config := {decide := true}) only [upd_apply, if_true, if_false, r20, hb]
    rw [pc4]
    refine Reach.mk hrun (iv_f hP hCL5 96 59496
      (ins := .moveWide .W32 .MOVZ (.gpr 19#5) 0x0002#16 0) rfl (by omega) rfl) ?_
    rw [ex_movz32 _ (by decide), pc4]
    have w0' := sat_write64' m5 0 (by omega) a
    refine Reach.mkC hrun hCL5 (iv_f hP hCL5 97 59500
      (ins := .str .X64 (.gpr 2#5) (.Offset (.gpr 26#5) 0x0#64)) rfl (by omega) rfl)
      fun hCL6 => ?_
    rw [ex_str64_gpr _ _ (by decide) (by decide) _
      (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26]
          exact w0'.1)] at hCL6 ⊢
    simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26, mkS_mem,
      show c + 0x0#64 = c + BitVec.ofNat 64 0 from rfl] at hCL6 ⊢
    rw [pc4]
    have m6 := w0'.2
    obtain ⟨cbC, hcbC⟩ : ∃ cbC, cbC = splice cbB 0 (unpack64 a) := ⟨_, rfl⟩
    rw [← hcbC] at m6
    generalize m'.write64 (c + BitVec.ofNat 64 0) a = m6' at m6 hCL6 ⊢
    have lC : cbC.length = 448 := by
      rw [hcbC, splice_length _ _ _ (by rw [unpack64_length]; omega), lB]
    have z32 : ∀ z : BitVec 32, (z.zeroExtend 64).truncate 32 = z := by
      intro z
      apply BitVec.eq_of_toNat_eq
      have := z.isLt
      simp <;> omega
    obtain ⟨one, hone⟩ : ∃ one : BitVec 32,
        one = (((0x0100#16 : BitVec 16).zeroExtend 64 <<< 16).truncate 32) := ⟨_, rfl⟩
    have w8 := sat_write32 m6 8 (by omega) b
    obtain ⟨cbD, hcbD⟩ : ∃ cbD, cbD = splice cbC 8 (leBytes 4 b) := ⟨_, rfl⟩
    have lD : cbD.length = 448 := by
      rw [hcbD, splice_length _ _ _ (by rw [leBytes_length]; omega), lC]
    have w12 := sat_write32 w8.2 12 (by rw [← hcbD]; omega) one
    have cw12 := (sat_write32 m6 12 (by omega) one).1
    have a12 : c + 0x8#64 + 4#64 = c + BitVec.ofNat 64 12 := by rw [BitVec.add_assoc]; rfl
    refine Reach.mkC hrun hCL6 (iv_f hP hCL6 98 59504
      (ins := .stp .W32 (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 26#5) 0x8#64)) rfl (by omega) rfl)
      fun hCL7 => ?_
    rw [ex_stpw _ _ _ (by decide) (by decide) (by decide) _
      (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26]
          exact w8.1)
      (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26]
          rw [a12]; exact cw12)] at hCL7 ⊢
    simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26, mkS_mem, z32,
      a12, ← hone, show c + 0x8#64 = c + BitVec.ofNat 64 8 from rfl] at hCL7 ⊢
    rw [pc4]
    have m7 := w12.2
    rw [← hcbD] at m7
    obtain ⟨cbE, hcbE⟩ : ∃ cbE, cbE = splice cbD 12 (leBytes 4 one) := ⟨_, rfl⟩
    rw [← hcbE] at m7
    generalize (m6'.write32 (c + BitVec.ofNat 64 8) b).write32 (c + BitVec.ofNat 64 12) one = m7'
      at m7 hCL7 ⊢
    have lE : cbE.length = 448 := by
      rw [hcbE, splice_length _ _ _ (by rw [leBytes_length]; omega), lD]
    refine Reach.mk hrun (iv_f hP hCL7 99 59508
      (ins := .b 0xffffffffffffff98#64) rfl (by omega) rfl) ?_
    rw [ex_b, show pl.base + BitVec.ofNat 64 59508 + 0xffffffffffffff98#64 =
      pl.base + BitVec.ofNat 64 59404 by
        rw [show (59508 : Nat) = 59404 + 104 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
          BitVec.add_assoc]
        congr 1]
    have keepE : ∀ o n, 16 ≤ o → sl cbE o n = sl cbB o n := by
      intro o n ho
      rw [hcbE, sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega)
          (by rw [leBytes_length]; omega), hcbD,
        sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega)
          (by rw [leBytes_length]; omega), hcbC,
        sl_splice_ne _ _ _ _ _ (by rw [unpack64_length]; omega)
          (by rw [unpack64_length]; omega)]
    have hkE : Keyed pl cfg kp key cbE :=
      hkB.keep lE (keepE _ _ (by omega)) (keepE _ _ (by omega))
    have hone4 : leBytes 4 one = [0, 0, 0, 1] := by rw [hone]; decide
    have Y : sl cbE 0 16 = iv ++ [0, 0, 0, 1] := by
      have p1 : sl cbE 0 8 = sl iv 0 8 := by
        rw [hcbE, sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega) (by omega), hcbD,
          sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega) (by omega), hcbC,
          sl_splice_same _ _ _ _ (by rw [unpack64_length]; omega) (unpack64_length _), ua]
      have p2 : sl cbE 8 4 = sl iv 8 4 := by
        rw [hcbE, sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega) (by omega), hcbD,
          sl_splice_same _ _ _ _ (by rw [leBytes_length]; omega) (leBytes_length _ _), ub]
      have p3 : sl cbE 12 4 = [0, 0, 0, 1] := by
        rw [hcbE, sl_splice_same _ _ _ _ (by rw [leBytes_length]; omega) (leBytes_length _ _),
          hone4]
      have piv : iv = sl iv 0 8 ++ sl iv 8 4 := by
        have := sl_append_sl iv 0 8 4
        rw [Nat.zero_add] at this
        rw [← this]
        exact (List.take_of_length_le (by simp [h12])).symm
      rw [show (16 : Nat) = 8 + (4 + 4) from rfl, sl_append_sl, sl_append_sl,
        show 0 + 8 = 8 from rfl, show 8 + 4 = 12 from rfl, p1, p2, p3, ← List.append_assoc, ← piv]
    have hJ : preCounter key iv = blockOfBytes (iv ++ [0, 0, 0, 1]) := by
      unfold preCounter; rw [if_pos h12]
    refine iv_common (key := key) hE hal (st := st) hkey hks hcfg hrc0 hrk hro hrs s0 hrun _ _ m7' _
      (cb := cbE) (a := w4) (b := w5) (c := w6) (d := w7) hkE
      (by rw [keepE _ _ (by omega), base.z48]) (by rw [keepE _ _ (by omega), base.z376])
      (by rw [Y, hJ, bytesOfBlock_blockOfBytes _ (by simp [h12])]) ?_ ?_ ?_ hv
      (by unfold IvMem; rw [hc]; exact m7) hCL7
    · simp (config := {decide := true}) only [upd_apply, if_true, if_false]
      rw [hJ, lo32_iv12 iv h12]
      decide
    · simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26, hc]
    · intro k hk
      have h' : k = 19#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 27#5 ∨ k = 28#5 :=
        Or.inr hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) only [upd_apply, if_true, if_false] <;>
        exact rhi _ (by simp)
  · -- GHASH of the IV
    rw [if_neg (by simpa using h12), pc4]
    have s45 := words_write2 (a := s0.sp - 80#64) (ws := ivSav s0 w4 w5 w6 w7)
      (Satisfies.of_eq m5 (Q := ((s0.sp - 80#64) ↦ₛ words (ivSav s0 w4 w5 w6 w7)) ∗
        ((c ↦ₛ cbB) ∗ memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ bytesIn roK kp ks ∗ bytesIn roI (s0.regs.regs 1#5) iv ∗
          roData pl ∗ R)) (by ac_rfl)) 4 (by simp [ivSav])
      (s0.regs.regs 21#5) (s0.regs.regs 22#5)
    have e21 : r 21#5 = s0.regs.regs 21#5 := rhi _ (by simp)
    have e22 : r 22#5 = s0.regs.regs 22#5 := rhi _ (by simp)
    refine Reach.mkC hrun hCL5 (iv_f hP hCL5 12 59160
      (ins := .stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by omega) rfl)
      fun hCL6 => ?_
    rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by exact s45.1) (by exact s45.2.1),
      e21, e22] at hCL6 ⊢
    simp only [mkS_mem] at hCL6
    rw [pc4]
    have m6 : ((m'.write64 (s0.sp - 80#64 + 0x20#64) (s0.regs.regs 21#5)).write64
        (s0.sp - 80#64 + 0x20#64 + 8#64) (s0.regs.regs 22#5)) ⊨ _ := s45.2.2
    generalize ((m'.write64 (s0.sp - 80#64 + 0x20#64) (s0.regs.regs 21#5)).write64
        (s0.sp - 80#64 + 0x20#64 + 8#64) (s0.regs.regs 22#5)) = m6' at m6 hCL6 ⊢
    refine Reach.mk hrun (iv_f hP hCL6 13 59164
      (ins := .addSubImm .W64 .ADD (.gpr 19#5) (.gpr 0#5) 0x040#12 false) rfl (by omega) rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), r0, pc4]
    refine Reach.mk hrun (iv_f hP hCL6 14 59168
      (ins := .logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0) rfl (by omega) rfl) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    have s67 := words_write2 m6 6 (by simp [ivSav]) (s0.regs.regs 23#5) (s0.regs.regs 24#5)
    refine Reach.mkC hrun hCL6 (iv_f hP hCL6 15 59172
      (ins := .stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)) rfl (by omega) rfl)
      fun hCL7 => ?_
    rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by exact s67.1) (by exact s67.2.1)]
      at hCL7 ⊢
    simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_mem,
      rhi 23#5 (by simp), rhi 24#5 (by simp)] at hCL7 ⊢
    rw [pc4]
    have m7 : ((m6'.write64 (s0.sp - 80#64 + 0x30#64) (s0.regs.regs 23#5)).write64
        (s0.sp - 80#64 + 0x30#64 + 8#64) (s0.regs.regs 24#5)) ⊨ _ := s67.2.2
    generalize ((m6'.write64 (s0.sp - 80#64 + 0x30#64) (s0.regs.regs 23#5)).write64
        (s0.sp - 80#64 + 0x30#64 + 8#64) (s0.regs.regs 24#5)) = m7' at m7 hCL7 ⊢
    have m7c : m7' ⊨ (c ↦ₛ cbB) ∗ ((s0.sp - 80#64) ↦ₛ words (ivSav s0 (s0.regs.regs 21#5)
        (s0.regs.regs 22#5) (s0.regs.regs 23#5) (s0.regs.regs 24#5))) ∗
        memRegion (s0.sp - 80#64 - BitVec.ofNat 64 80) 80 ∗ bytesIn roK kp ks ∗
        bytesIn roI (s0.regs.regs 1#5) iv ∗ roData pl ∗ R :=
      Satisfies.of_eq m7 (by
        simp only [ivSav, List.set_cons_zero, List.set_cons_succ]
        ac_rfl)
    -- str q31, [x0, #0x40]
    have w64 := sat_write128 m7c 64 (by omega) 0#128
    refine Reach.mkC hrun hCL7 (iv_f hP hCL7 16 59176
      (ins := .strSimd .Q128 31#5 (.Offset (.gpr 0#5) 0x40#64)) rfl (by omega) rfl)
      fun hCL8 => ?_
    rw [ex_strq_off _ _ (by decide) _
      (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r0]
          exact w64.1)] at hCL8 ⊢
    simp (config := {decide := true}) only [upd_apply, if_true, if_false, r0, rv31, mkS_mem,
      show c + 0x40#64 = c + BitVec.ofNat 64 64 from rfl] at hCL8 ⊢
    rw [pc4]
    have m8 := w64.2
    have xi0 : leBytes 16 (0#128) = bytesOfBlock (Gw key iv 0) := by
      have : Gw key iv 0 = 0#128 := by
        show ghashBytes _ (iv.take (16 * 0)) = _
        rw [Nat.mul_zero, List.take_zero, ghash_nil]
      rw [this]; decide
    rw [xi0] at m8
    generalize m7'.write128 (c + BitVec.ofNat 64 64) 0#128 = m8' at m8 hCL8 ⊢
    have g : Ctx cpu pl cfg ex s0 ks iv key cbB st kp := ⟨hE, hal, hkey, hks, hcfg, hrc0, hrk, hro, hrs, h8, h12, base⟩
    have m8I : IvMem pl (s0.regs.regs 0#5) (s0.sp - 80#64)
        (ivSav s0 (s0.regs.regs 21#5) (s0.regs.regs 22#5) (s0.regs.regs 23#5)
          (s0.regs.regs 24#5)) roK kp ks roI (s0.regs.regs 1#5) iv R m8'
        (splice cbB 64 (bytesOfBlock (Gw key iv 0))) := by
      unfold IvMem; rw [hc]; exact m8
    -- cmp x2, #15
    refine Reach.mk hrun (iv_f hP hCL8 17 59180
      (ins := .addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x00f#12 false) rfl (by omega) rfl) ?_
    rw [ex_cmp_imm _ (by decide), pc4]
    refine Reach.mk hrun (iv_f hP hCL8 18 59184
      (ins := .bCond .LS 0x148#64) rfl (by omega) rfl) ?_
    obtain ⟨r1', hr1⟩ : ∃ q : BitVec 5 → BitVec 64, q =
        upd (upd r 19#5 (c + (0x040#12 : BitVec 12).zeroExtend 64)) 21#5 (r 2#5) := ⟨_, rfl⟩
    rw [← hr1]
    have t0 : r1' 0#5 = c := by
      rw [hr1]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, r0]
    have t1 : r1' 1#5 = s0.regs.regs 1#5 := by
      rw [hr1]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, r1]
    have t2 : r1' 2#5 = BitVec.ofNat 64 iv.length := by
      rw [hr1]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, r2]
    have t19 : r1' 19#5 = c + 64#64 := by
      rw [hr1]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]; rfl
    have t20 : r1' 20#5 = s0.regs.regs 1#5 := by
      rw [hr1]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, r20]
    have t21 : r1' 21#5 = BitVec.ofNat 64 iv.length := by
      rw [hr1]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, r2]
    have t26 : r1' 26#5 = c := by
      rw [hr1]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26]
    have t27 : r1' 27#5 = s0.regs.regs 27#5 := by
      rw [hr1]; simp (config := {decide := true}) only [upd_apply, if_true, if_false,
        rhi 27#5 (by simp)]
    have t28 : r1' 28#5 = s0.regs.regs 28#5 := by
      rw [hr1]; simp (config := {decide := true}) only [upd_apply, if_true, if_false,
        rhi 28#5 (by simp)]
    clear hr1
    have flag2 : ConditionHolds .LS (AddWithCarry64 (r1' 2#5)
        (~~~((0x00f#12 : BitVec 12).zeroExtend 64)) true).2 = decide (iv.length ≤ 15) := by
      have e : (0x00f#12 : BitVec 12).zeroExtend 64 = 15#64 := rfl
      have n2 : (BitVec.ofNat 64 iv.length).toNat = iv.length := by
        rw [BitVec.toNat_ofNat]; omega
      have n15 : (15#64 : BitVec 64).toNat = 15 := rfl
      simp only [ConditionHolds, c_eq, res_eq, t2, e, n2, n15]
      by_cases h : iv.length = 15
      · rw [h]; rfl
      · have : BitVec.ofNat 64 iv.length ≠ 15#64 := by
          intro e'; exact h (by rw [← n2, e', n15])
        by_cases h2 : iv.length ≤ 15
        · simp [this, h2, show ¬ 15 ≤ iv.length by omega]
        · simp [this, h2, show 15 ≤ iv.length by omega]
    rw [ex_bcond, flag2]
    by_cases hs : iv.length ≤ 15
    · rw [if_pos (by exact decide_eq_true hs), show pl.base + BitVec.ofNat 64 59184 + 0x148#64 =
        pl.base + BitVec.ofNat 64 59512 from pc_add _ 59184 328]
      refine Reach.mk hrun (iv_f hP hCL8 100 59512
        (ins := .logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 2#5) .LSL 0) rfl (by omega) rfl) ?_
      rw [ex_mov _ _ (by decide) (by decide), t2, pc4]
      refine Reach.mk hrun (iv_f hP hCL8 101 59516
        (ins := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 0#5) 0x060#12 false) rfl (by omega)
        rfl) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      obtain ⟨r2', hr2⟩ : ∃ q : BitVec 5 → BitVec 64, q =
          upd (upd r1' 3#5 (BitVec.ofNat 64 iv.length)) 23#5
            (upd r1' 3#5 (BitVec.ofNat 64 iv.length) 0#5 +
              (0x060#12 : BitVec 12).zeroExtend 64) := ⟨_, rfl⟩
      rw [← hr2]
      have hregs : IvRegs s0 iv.length r2' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals rw [hr2]; simp (config := {decide := true}) only [upd_apply, if_true, if_false,
          t0, t19, t21, t26, t27, t28, hc]
        rfl
      have u3 : r2' 3#5 = BitVec.ofNat 64 iv.length := by
        rw [hr2]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
      have u20 : r2' 20#5 = s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * 0) := by
        rw [hr2]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, t20]
        exact (BitVec.add_zero _).symm
      clear hr2
      refine Reach.mk hrun (iv_f hP hCL8 102 59520
        (ins := .cbz .W64 false (.gpr 3#5) 0xffffffffffffff4c#64) rfl (by omega) rfl) ?_
      rw [ex_cbz _ (by decide), u3]
      by_cases h0 : iv.length = 0
      · rw [if_pos (by rw [h0]), show pl.base + BitVec.ofNat 64 59520 + 0xffffffffffffff4c#64 =
          pl.base + BitVec.ofNat 64 59340 by
            rw [show (59520 : Nat) = 59340 + 180 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
              BitVec.add_assoc]
            congr 1]
        have eG : Gw key iv 0 = ghashBytes (hashKey key) (zeroPad16 iv) := by
          have : iv = [] := List.eq_nil_of_length_eq_zero h0
          unfold Gw
          rw [this]; rfl
        rw [eG] at m8I
        exact iv_len g s0 hrun _ _ _ _ hregs hv m8I hCL8
      · have hnz : BitVec.ofNat 64 iv.length ≠ 0#64 := by
          intro e'
          have := congrArg BitVec.toNat e'
          simp only [BitVec.toNat_ofNat] at this
          omega
        rw [if_neg hnz, pc4]
        refine Reach.mk hrun (iv_f hP hCL8 103 59524
          (ins := .b 0xffffffffffffff18#64) rfl (by omega) rfl) ?_
        rw [ex_b, show pl.base + BitVec.ofNat 64 59524 + 0xffffffffffffff18#64 =
          pl.base + BitVec.ofNat 64 59292 by
            rw [show (59524 : Nat) = 59292 + 232 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
              BitVec.add_assoc]
            congr 1]
        exact iv_tail g 0 iv.length (by omega) (by omega) (by omega) s0 hrun _ _ _ _ hregs hv
          u3 u20 m8I hCL8
    · rw [if_neg (by simpa using hs), pc4]
      obtain ⟨N, hN⟩ : ∃ N, N = iv.length / 16 := ⟨_, rfl⟩
      refine Reach.mk hrun (iv_f hP hCL8 19 59188
        (ins := .addSubImm .W64 .SUB (.gpr 24#5) (.gpr 2#5) 0x010#12 false) rfl (by omega)
        rfl) ?_
      have sub : BitVec.ofNat 64 iv.length - (0x010#12 : BitVec 12).zeroExtend 64 =
          BitVec.ofNat 64 (iv.length - 16) := by
        rw [show (0x010#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 16 from rfl]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [ex_sub_imm _ _ (by decide) (by decide), t2, sub, pc4]
      refine Reach.mk hrun (iv_f hP hCL8 20 59192
        (ins := .logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 1#5) .LSL 0) rfl (by omega)
        rfl) ?_
      rw [ex_mov _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (iv_f hP hCL8 21 59196
        (ins := .logicalImm .W64 .AND (.gpr 22#5) (.gpr 24#5) 0xfffffffffffffff0#64) rfl
        (by omega) rfl) ?_
      rw [ex_and_imm _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (iv_f hP hCL8 22 59200
        (ins := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 0#5) 0x060#12 false) rfl (by omega)
        rfl) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (iv_f hP hCL8 23 59204
        (ins := .addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5) 0x010#12 false) rfl (by omega)
        rfl) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (iv_f hP hCL8 24 59208
        (ins := .addSubShift .W64 .ADD (.gpr 22#5) (.gpr 1#5) (.gpr 22#5) .LSL 0) rfl (by omega)
        rfl) ?_
      rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, t0, t1]
      have v22 : s0.regs.regs 1#5 + ((BitVec.ofNat 64 (iv.length - 16) &&&
            0xfffffffffffffff0#64) + (0x010#12 : BitVec 12).zeroExtend 64) =
          s0.regs.regs 1#5 + BitVec.ofNat 64 (16 * N) := by
        rw [and_not15, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show iv.length - 16 < 2 ^ 64 by omega),
          show (0x010#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 16 from rfl,
          ← BitVec.ofNat_add, show (iv.length - 16) / 16 * 16 + 16 = 16 * N by omega]
      rw [v22]
      refine iv_blocks g N hN (N - 1) 0 (by omega) s0 hrun _ _ _ _ ?_ hv ?_ ?_ ?_ ?_ m8I hCL8
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp (config := {decide := true}) only [upd_apply, if_true, if_false,
          t19, t21, t26, t27, t28, hc]
        rfl
      · simp (config := {decide := true}) only [upd_apply, if_true, if_false, t20]
      · simp (config := {decide := true}) only [upd_apply, if_true, if_false]
      · simp (config := {decide := true}) only [upd_apply, if_true, if_false]
      · simp (config := {decide := true}) only [upd_apply, if_true, if_false]
        exact (BitVec.add_zero _).symm

end AesGcmAll128.B

end
end

section
section
theorem AesGcmDebianAll.gcm_setiv_ok_dev :
    AesGcmDebianAll.publicOk "CRYPTO_gcm128_setiv" (AesGcmDebianAll.gcmSetivSpec 160 AesGcmDebianAll.gcmRepAll) :=
  AesGcmAll128.B.setiv_ok

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "CRYPTO_gcm128_setiv" (gcmSetivSpec 160 gcmRepAll) := by
  apply AesGcmDebianAll.gcm_setiv_ok_dev <;> assumption

end
