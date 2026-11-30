-- Prove2me | solution 1 for AesGcmDebian.publicOk_ossl_gcm_one_shot_noWrap_of_aad_update_cipher_update_final
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T13:21:20.180154+00:00
-- url     : https://prove2.me/submissions/5e49c797-59b4-452e-a70e-784f248db944

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap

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

theorem lib_text : opensslDebianAesGcmLib.text = opensslDebianAesGcmText := by
  unfold opensslDebianAesGcmLib; rfl

theorem text_code : opensslDebianAesGcmText.code = opensslDebianAesGcmPlacedCode := by
  unfold opensslDebianAesGcmText; rfl

theorem code_length : opensslDebianAesGcmPlacedCode.length = 66656 := by decide +kernel

theorem text_length : opensslDebianAesGcmLib.text.code.length = 66656 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmText.align = 32 := by unfold opensslDebianAesGcmText; rfl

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

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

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

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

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

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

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

theorem publicOk_of {α : Type} {name : String} {spec : Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmLib.exports)
    (hsym : lookup name opensslDebianAesGcmText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmText.symbols.map Prod.fst)
    (h : ∀ (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec pl).pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach (P pl ex) s0 (Done pl (spec pl) x R s0)) :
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

theorem frame64 (sp : BitVec 64) :
    stackFrameAt sp 64 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ((sp - 64#64) ↦₆₄ v0) ∗ ((sp - 56#64) ↦₆₄ v1) ∗ ((sp - 48#64) ↦₆₄ v2) ∗ ((sp - 40#64) ↦₆₄ v3) ∗
      ((sp - 32#64) ↦₆₄ v4) ∗ ((sp - 24#64) ↦₆₄ v5) ∗ ((sp - 16#64) ↦₆₄ v6) ∗ ((sp - 8#64) ↦₆₄ v7) :=
  rfl

/-! ## Stores and loads of single cells -/

/-! ## Words inside readable bytes -/

theorem eq_of_bytes64 {x y : BitVec 64}
    (h : ∀ j, j < 8 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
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

/-! ## The capability word -/

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

end AesGcmGoal

namespace AesGcmGoal

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

theorem cmp32_z (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  have : (AddWithCarry32 x (~~~y) true).2.z =
      ((1#33 + ((~~~y).zeroExtend 33 + x.zeroExtend 33)).truncate 32 == 0#32) := rfl
  rw [this, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cmp32_imm (n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) 0#12 false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry32 ((r n).truncate 32) (~~~(0#32)) true).2 m v := by
  simp [execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.readReg32,
    hn]

theorem ex_csinc32 (d : BitVec 5) (hd : d ≠ 31#5) (c : CondCode) :
    execInstWithSvc svc (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then 0#64 else 1#64)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, execCondSelect, State.readReg, State.writeReg, State.readReg32, hd, h]

theorem ex_cbz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + off else pc + 4#64) r sp ps m v := by
  have e : ((r t).truncate 32).zeroExtend 64 = 0#64 ↔ (r t).truncate 32 = 0#32 := by
    generalize (r t).truncate 32 = x
    simp only [← BitVec.toNat_inj, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    have := x.isLt; omega
  by_cases h : (r t).truncate 32 = 0#32
  · have h' := e.mpr h
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, h]
  · have h' : ¬ ((r t).truncate 32).zeroExtend 64 = 0#64 := fun hc => h (e.mp hc)
    simp_all [execInstWithSvc, State.readReg, State.readReg32]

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

/-! ## The provider table in the data object -/

theorem table_bytes (pl : Placement) :
    opensslDebianAesGcmLib.patchedData pl (opensslDebianAesGcmData[3]'(by decide)) =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map fun i => opensslDebianAesGcmLib.text.resolve pl
        (((opensslDebianAesGcmData[3]'(by decide)).relocs.map (·.sym)).getD i "")).flatMap
        (leBytes 8) := by
  have e3 : opensslDebianAesGcmData[3]'(by decide) =
      { sym := "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro", align := 8, readOnly := false,
        bytes := opensslDebianAesGcmPlacedData3, zeroTail := 0,
        relocs := (opensslDebianAesGcmData[3]'(by decide)).relocs } := rfl
  have r3 : (opensslDebianAesGcmData[3]'(by decide)).relocs = [
      { off := 0, kind := .abs64, sym := "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" },
      { off := 8, kind := .abs64, sym := "ossl_gcm_setiv" },
      { off := 16, kind := .abs64, sym := "ossl_gcm_aad_update" },
      { off := 24, kind := .abs64, sym := "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" },
      { off := 32, kind := .abs64, sym := "ossl_gcm_cipher_final" },
      { off := 40, kind := .abs64, sym := "ossl_gcm_one_shot" },
      { off := 48, kind := .abs64, sym := "aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" },
      { off := 56, kind := .abs64, sym := "ossl_gcm_setiv" },
      { off := 64, kind := .abs64, sym := "ossl_gcm_aad_update" },
      { off := 72, kind := .abs64, sym := "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" },
      { off := 80, kind := .abs64, sym := "ossl_gcm_cipher_final" },
      { off := 88, kind := .abs64, sym := "ossl_gcm_one_shot" }] := rfl
  rw [e3, r3]
  have z : opensslDebianAesGcmPlacedData3 = List.replicate 96 0#8 := by
    unfold opensslDebianAesGcmPlacedData3; rfl
  have a0 : ∀ t : BitVec 64, addSignedAddr t 0 = t := by
    intro t; simp [addSignedAddr]
  have bl : ∀ t : BitVec 64, bytesLE 8 t = leBytes 8 t := fun _ => rfl
  have l8 : ∀ t : BitVec 64, (leBytes 8 t) = [t.extractLsb' 0 8, t.extractLsb' 8 8,
      t.extractLsb' 16 8, t.extractLsb' 24 8, t.extractLsb' 32 8, t.extractLsb' 40 8,
      t.extractLsb' 48 8, t.extractLsb' 56 8] := fun _ => rfl
  simp only [PlacedLib.patchedData, PlacedLib.patchDataReloc, List.foldl_cons, List.foldl_nil, a0, bl,
    lib_text, z, l8, List.replicate, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, List.cons_append, List.nil_append, List.append_nil, List.map_cons,
    List.map_nil, List.flatMap_cons, List.flatMap_nil, List.getD_cons_zero, List.getD_cons_succ,
    Nat.reduceAdd]

/-- The slot of the table `armv8_aes_gcm` at offset `8 i` holds the address of `name`. -/
theorem table_slot {m : Memory} {pl : Placement} {F : SepProp}
    (hs : m ⊨ opensslDebianAesGcmLib.dataInit pl ∗ F) (off : Nat) (hoff : off + 8 ≤ 96)
    (w : BitVec 64)
    (hw : ((opensslDebianAesGcmLib.patchedData pl
        (opensslDebianAesGcmData[3]'(by decide))).drop off).take 8 = leBytes 8 w) :
    m.read64 (tableAddr pl + BitVec.ofNat 64 off) = w ∧
      m.canRead (tableAddr pl + BitVec.ofNat 64 off) 8 = true := by
  have e : opensslDebianAesGcmLib.dataInit pl ⊢
      (tableAddr pl ↦ₛ opensslDebianAesGcmLib.patchedData pl
        (opensslDebianAesGcmData[3]'(by decide))) ∗
      ((pointsToBytesRO (pl.ρ (opensslDebianAesGcmData[0]'(by decide)).sym)
          (opensslDebianAesGcmLib.patchedData pl (opensslDebianAesGcmData[0]'(by decide)))) ∗
       (pointsToBytesRO (pl.ρ (opensslDebianAesGcmData[1]'(by decide)).sym)
          (opensslDebianAesGcmLib.patchedData pl (opensslDebianAesGcmData[1]'(by decide)))) ∗
       (pointsToBytesRO (pl.ρ (opensslDebianAesGcmData[2]'(by decide)).sym)
          (opensslDebianAesGcmLib.patchedData pl (opensslDebianAesGcmData[2]'(by decide))))) := by
    refine Entails.of_eq ?_
    have hd : opensslDebianAesGcmLib.data = opensslDebianAesGcmData := by
      unfold opensslDebianAesGcmLib; rfl
    unfold PlacedLib.dataInit
    rw [hd]
    have : opensslDebianAesGcmData = [opensslDebianAesGcmData[0]'(by decide),
        opensslDebianAesGcmData[1]'(by decide), opensslDebianAesGcmData[2]'(by decide),
        opensslDebianAesGcmData[3]'(by decide)] := rfl
    conv_lhs => rw [this]
    have r0 : (opensslDebianAesGcmData[0]'(by decide)).readOnly = true := rfl
    have r1 : (opensslDebianAesGcmData[1]'(by decide)).readOnly = true := rfl
    have r2 : (opensslDebianAesGcmData[2]'(by decide)).readOnly = true := rfl
    have r3 : (opensslDebianAesGcmData[3]'(by decide)).readOnly = false := rfl
    have s3 : pl.ρ (opensslDebianAesGcmData[3]'(by decide)).sym = tableAddr pl := rfl
    simp only [List.map_cons, List.map_nil, sepAll, r0, r1, r2, r3, s3, if_true,
      Bool.false_eq_true, if_false, sepConj_emp]
    ac_rfl
  have h := Satisfies.of_eq (Q := (tableAddr pl ↦ₛ opensslDebianAesGcmLib.patchedData pl
        (opensslDebianAesGcmData[3]'(by decide))) ∗ _) (sat_sep_mono hs e) (sepConj_assoc _ _ _)
  have hR := readable_of_rw h
  have hl : 96 ≤ (opensslDebianAesGcmLib.patchedData pl
      (opensslDebianAesGcmData[3]'(by decide))).length := by
    have := congrArg List.length (table_bytes pl)
    rw [this]; simp [leBytes_length]
  refine ⟨read64_word hR off w (by omega) hw, ?_⟩
  exact canRead_slice hR off 8 (by omega)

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
/-! # `ossl_gcm_one_shot` through the table `armv8_aes_gcm` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmGoalV3

open AesGcmGoal

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197

theorem sl_os : Slice 0x1036c [0xd503233f#32, 0xa9bc7bfd#32, 0x910003fd#32, 0xa90153f3#32, 0xaa0303f4#32, 0xaa0003f3#32, 0xa9025bf5#32, 0xaa0503f5#32, 0xaa0603f6#32, 0xf9407803#32, 0xf9400863#32, 0xf9001bf7#32, 0xaa0403f7#32, 0xd63f0060#32, 0x34000400#32, 0xf9407a64#32, 0xaa1503e3#32, 0xaa1703e2#32, 0xaa1403e1#32, 0xaa1303e0#32, 0xf9400c84#32, 0xd63f0080#32, 0x34000300#32, 0xf9407a62#32, 0xd2800200#32, 0xaa1603e1#32, 0xf9401042#32, 0xf9000e60#32, 0xaa1303e0#32, 0xd63f0040#32, 0x7100001f#32, 0xf9401bf7#32, 0x1a9f07e0#32, 0xa94153f3#32, 0xa9425bf5#32, 0xa8c47bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem encBit_set (pm : List (BitVec 8)) (h : pm.length = 88) :
    encBit (setTaglen16 pm) = encBit pm := by
  unfold encBit setTaglen16
  congr 1
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [leBytes_length, h]), List.getElem?_drop]
  simp [leBytes_length, h]

theorem setTaglen16_length (pm : List (BitVec 8)) (h : pm.length = 88) :
    (setTaglen16 pm).length = 88 := by
  simp [setTaglen16, leBytes_length, h]

theorem setTaglen16_idem (pm : List (BitVec 8)) (h : pm.length = 88) :
    setTaglen16 (setTaglen16 pm) = setTaglen16 pm := by
  unfold setTaglen16
  have l1 : (pm.take 24).length = 24 := by simp [h]
  have l2 : (pm.take 24 ++ leBytes 8 (16#64)).length = 32 := by simp [leBytes_length, h]
  rw [List.drop_left' l2, List.append_assoc (pm.take 24), List.take_left' l1, ← List.append_assoc]

theorem taglenOf_set (pm : List (BitVec 8)) (h : pm.length = 88) :
    taglenOf (setTaglen16 pm) = 16 := by
  unfold taglenOf setTaglen16
  have e : uAt 8 (pm.take 24 ++ leBytes 8 (16#64) ++ pm.drop 32) 24 = uAt 8 (unpack64 16#64) 0 := by
    apply uAt_congr
    intro k hk
    rw [unpack64_eq_leBytes]
    simp only [List.getD_eq_getElem?_getD, Nat.zero_add]
    rw [List.getElem?_append_left (by simp [leBytes_length, h]; omega),
      List.getElem?_append_right (by simp [h])]
    simp [h]
  rw [e, uAt_unpack]
  rfl

theorem store_taglen (pm : List (BitVec 8)) :
    splice pm 24 (unpack64 16#64) = setTaglen16 pm := by
  unfold splice setTaglen16
  rw [unpack64_eq_leBytes, leBytes_length]

theorem slot {pl : Placement} (i : Nat) (name : String) (o : Nat)
    (h : ((([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map fun i => opensslDebianAesGcmLib.text.resolve pl
        (((opensslDebianAesGcmData[3]'(by decide)).relocs.map (·.sym)).getD i "")).flatMap
        (leBytes 8)).drop (8 * i)).take 8 = leBytes 8 (opensslDebianAesGcmLib.text.resolve pl name))
    (hs : lookup name opensslDebianAesGcmText.symbols = some o) :
    ((opensslDebianAesGcmLib.patchedData pl (opensslDebianAesGcmData[3]'(by decide))).drop (8 * i)).take 8 =
      leBytes 8 (pl.base + BitVec.ofNat 64 o) := by
  rw [table_bytes, h]
  unfold CodeBlock.resolve
  rw [lib_text, hs]

theorem oneShotNW_ok (Rep : GcmRep)
    (haad : publicOk "ossl_gcm_aad_update" (provAadSpec (provRepOf Rep)))
    (hupd : internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      (provUpdateSpecNoWrap (provRepOf Rep)))
    (hfin : publicOk "ossl_gcm_cipher_final" (provFinalSpec (provRepOf Rep))) :
    publicOk "ossl_gcm_one_shot" (provOneShotSpecNoWrap (provRepOf Rep)) := by
  refine publicOk_of 0x1036c (by unfold opensslDebianAesGcmLib; decide +kernel)
    (by decide +kernel) (by decide +kernel)
    fun pl ex hE g R s0 hpc hrun hpre hal hCL => ?_
  obtain ⟨pm, lc, key, iv, A, ro, a, io, x, o, t, cap⟩ := g
  have hP := placeable hE
  rw [← mkS_self s0, hpc]
  generalize hr : s0.regs.regs = r
  generalize hm : s0.mem = m
  rw [hm] at hpre hCL
  generalize hsp : s0.sp = sp at hal ⊢
  generalize hps : s0.pstate = ps
  generalize hvv : s0.vregs.regs = v
  change m ⊨ (⌜NoSignedWrap (s0.readReg64 .x3) x.length⌝ ∗ (⌜pm.length = 88 ∧ lc.length = 8 ∧ (s0.readReg64 .x2).toNat = a.length ∧
          A.length + a.length ≤ 2 ^ 61 ∧ (s0.readReg64 .x4).toNat = x.length ∧ o.length = x.length ∧
          x.length ≤ 2 ^ 36 - 32 ∧ t.length = 16 ∧ s0.readReg64 .x6 ≠ 0 ∧ CapOk cap⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ ((s0.readReg64 .x0 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗
        provEng (provRepOf Rep) pl (s0.readReg64 .x0) ⟨key, some iv, A, none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) a ∗
        ioPre io (s0.readReg64 .x3) (s0.readReg64 .x5) x o ∗ (s0.readReg64 .x6 ↦ₛ t) ∗
        armcapRes pl cap ∗ stackFrame s0 4320)) ∗ opensslDebianAesGcmLib.dataInit pl ∗ R at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hnw, hpre⟩ := hpre
  rw [region_frame s0 4320 rfl (by omega) (by omega)] at hpre
  have e0 : s0.readReg64 .x0 = r 0#5 := by rw [← hr]; rfl
  have e1 : s0.readReg64 .x1 = r 1#5 := by rw [← hr]; rfl
  have e2 : s0.readReg64 .x2 = r 2#5 := by rw [← hr]; rfl
  have e3 : s0.readReg64 .x3 = r 3#5 := by rw [← hr]; rfl
  have e4 : s0.readReg64 .x4 = r 4#5 := by rw [← hr]; rfl
  have e5 : s0.readReg64 .x5 = r 5#5 := by rw [← hr]; rfl
  have e6 : s0.readReg64 .x6 = r 6#5 := by rw [← hr]; rfl
  rw [sepConj_assoc, sat_pure_sep, e0, e1, e2, e3, e4, e5, e6, hsp] at hpre
  rw [e3] at hnw
  obtain ⟨⟨hpm, hlc, hla, hbA, hlx, hlo, hbx, hlt, h6, hcap⟩, hpre⟩ := hpre
  rw [frame_split sp 64 4256 4320 rfl rfl (by omega) rfl (by omega), frame64,
    show BitVec.ofNat 64 64 = 64#64 from rfl] at hpre
  generalize hHW : ((r 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) = HW at hpre
  generalize hAAD : bytesIn ro (r 1#5) a = AAD at hpre
  generalize hCAP : armcapRes pl cap = CAP at hpre
  generalize hD : opensslDebianAesGcmLib.dataInit pl = D at hpre
  generalize hIO : ioPre io (r 3#5) (r 5#5) x o = IO at hpre
  have hpre2 : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ((sp - 64#64) ↦₆₄ v0) ∗ ((sp - 56#64) ↦₆₄ v1) ∗ ((sp - 48#64) ↦₆₄ v2) ∗ ((sp - 40#64) ↦₆₄ v3) ∗
      ((sp - 32#64) ↦₆₄ v4) ∗ ((sp - 24#64) ↦₆₄ v5) ∗ ((sp - 16#64) ↦₆₄ v6) ∗ ((sp - 8#64) ↦₆₄ v7)) ∗
      (stackFrameAt (sp - 64#64) 4256 ∗ (r 0#5 ↦ₛ pm) ∗ HW ∗
        provEng (provRepOf Rep) pl (r 0#5) ⟨key, some iv, A, none⟩ ∗ AAD ∗ IO ∗ (r 6#5 ↦ₛ t) ∗
        CAP ∗ D ∗ R) := Satisfies.of_eq hpre (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hpre2
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2⟩ := hpre2
  simp only [sepConj_assoc] at hm2
  generalize hEng0 : provEng (provRepOf Rep) pl (r 0#5) ⟨key, some iv, A, none⟩ = E0 at hm2
  generalize hFR : stackFrameAt (sp - 64#64) 4256 = FR at hm2
  have hal' : (sp - 64#64) &&& 0b1111#64 = 0#64 := al16_sub sp 64 rfl (by decide) hal
  have aneg : sp + 0xffffffffffffffc0#64 = sp - 64#64 := by bv_omega
  have a8 : sp - 64#64 + 8#64 = sp - 56#64 := by bv_omega
  have a16 : sp - 64#64 + 16#64 = sp - 48#64 := by bv_omega
  have a24 : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
  have a32 : sp - 64#64 + 32#64 = sp - 32#64 := by bv_omega
  have a40 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have a48 : sp - 64#64 + 48#64 = sp - 16#64 := by bv_omega
  -- the four stores
  have w01 := two_write (show m ⊨ ((sp - 64#64) ↦₆₄ o0) ∗ ((sp - 56#64) ↦₆₄ o1) ∗ _ from hm2)
    (r 29#5) (r 30#5)
  obtain ⟨cw0, cw1, hm3⟩ := w01
  refine stepS hrun hP hCL sl_os 0 0x1036c 0xd503233f#32
    (.hint 0x19#7) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_hint, pc4]
  refine stepC hrun hP hCL sl_os 1 0x10370 0xa9bc7bfd#32
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffc0#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact cw0)
    (by rw [aneg, a8]; exact cw1), pc4, aneg, a8]
  intro hCL1
  rw [mkS_mem] at hCL1
  generalize (m.write64 (sp - 64#64) (r 29#5)).write64 (sp - 56#64) (r 30#5) = m1 at hm3 hCL1 ⊢
  refine stepS hrun hP hCL1 sl_os 2 0x10374 0x910003fd#32
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pc4]
  simp only [show BitVec.zeroExtend 64 (0#12) = 0#64 from rfl, BitVec.add_zero]
  have w23 := two_write (show m1 ⊨ ((sp - 48#64) ↦₆₄ o2) ∗ ((sp - 40#64) ↦₆₄ o3) ∗
      (((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 32#64) ↦₆₄ o4) ∗
        ((sp - 24#64) ↦₆₄ o5) ∗ ((sp - 16#64) ↦₆₄ o6) ∗ ((sp - 8#64) ↦₆₄ o7) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
        HW ∗ E0 ∗ AAD ∗ IO ∗ (r 6#5 ↦ₛ t) ∗ CAP ∗ D ∗ R) from Satisfies.of_eq hm3 (by ac_rfl))
    (r 19#5) (r 20#5)
  obtain ⟨cw2, cw3, hm4⟩ := w23
  refine stepC hrun hP hCL1 sl_os 3 0x10378 0xa90153f3#32
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact cw2)
    (by rw [a16, a24]; exact cw3), pc4, a16, a24]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hCL2
  rw [mkS_mem] at hCL2
  generalize (m1.write64 (sp - 48#64) (r 19#5)).write64 (sp - 40#64) (r 20#5) = m2 at hm4 hCL2 ⊢
  refine stepS hrun hP hCL2 sl_os 4 0x1037c 0xaa0303f4#32
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 3#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 20#5 3#5 (by decide) (by decide), pc4]
  refine stepS hrun hP hCL2 sl_os 5 0x10380 0xaa0003f3#32
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 19#5 0#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  have w45 := two_write (show m2 ⊨ ((sp - 32#64) ↦₆₄ o4) ∗ ((sp - 24#64) ↦₆₄ o5) ∗
      (((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
        ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 16#64) ↦₆₄ o6) ∗ ((sp - 8#64) ↦₆₄ o7) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
        HW ∗ E0 ∗ AAD ∗ IO ∗ (r 6#5 ↦ₛ t) ∗ CAP ∗ D ∗ R) from Satisfies.of_eq hm4 (by ac_rfl))
    (r 21#5) (r 22#5)
  obtain ⟨cw4, cw5, hm5⟩ := w45
  refine stepC hrun hP hCL2 sl_os 6 0x10384 0xa9025bf5#32
    (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_stp64_sp 21#5 22#5 (by decide) (by decide) _ hal' (by rw [a32]; exact cw4)
    (by rw [a32, a40]; exact cw5), pc4, a32, a40]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hCL3
  rw [mkS_mem] at hCL3
  generalize (m2.write64 (sp - 32#64) (r 21#5)).write64 (sp - 24#64) (r 22#5) = m3 at hm5 hCL3 ⊢
  refine stepS hrun hP hCL3 sl_os 7 0x10388 0xaa0503f5#32
    (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 5#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 21#5 5#5 (by decide) (by decide), pc4]
  refine stepS hrun hP hCL3 sl_os 8 0x1038c 0xaa0603f6#32
    (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 6#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 22#5 6#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  -- the context's `hw` pointer and the table
  have hHWR : Readable m3 (r 0#5 + 232#64) (lc ++ leBytes 8 (tableAddr pl)) := by
    refine readable_of_rw (F := ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗
      ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
      ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 16#64) ↦₆₄ o6) ∗ ((sp - 8#64) ↦₆₄ o7) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
      E0 ∗ AAD ∗ IO ∗ (r 6#5 ↦ₛ t) ∗ CAP ∗ D ∗ R) ?_
    rw [hHW]; exact Satisfies.of_eq hm5 (by ac_rfl)
  have a240 : r 0#5 + 232#64 + BitVec.ofNat 64 8 = r 0#5 + 0xf0#64 := by
    rw [BitVec.add_assoc]; rfl
  have hw8 : m3.read64 (r 0#5 + 0xf0#64) = tableAddr pl ∧ m3.canRead (r 0#5 + 0xf0#64) 8 = true := by
    have l : (lc ++ leBytes 8 (tableAddr pl)).length = 16 := by simp [hlc, leBytes_length]
    have h1 := read64_word hHWR 8 (tableAddr pl) (by omega)
      (by rw [List.drop_left' hlc, List.take_of_length_le (by simp [leBytes_length])])
    have h2 := canRead_slice hHWR 8 8 (by omega)
    rw [a240] at h1 h2
    exact ⟨h1, h2⟩
  have hD3 : m3 ⊨ opensslDebianAesGcmLib.dataInit pl ∗ (((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗
      ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
      ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 16#64) ↦₆₄ o6) ∗ ((sp - 8#64) ↦₆₄ o7) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
      HW ∗ E0 ∗ AAD ∗ IO ∗ (r 6#5 ↦ₛ t) ∗ CAP ∗ R) := by
    rw [hD]; exact Satisfies.of_eq hm5 (by ac_rfl)
  have ts2 := table_slot hD3 16 (by omega) _ (slot 2 "ossl_gcm_aad_update" 0x10220 rfl
    (by decide +kernel))
  rw [show tableAddr pl + BitVec.ofNat 64 16 = tableAddr pl + 0x10#64 from rfl] at ts2
  refine stepS hrun hP hCL3 sl_os 9 0x10390 0xf9407803#32
    (.ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0xf0#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldr64_gpr 3#5 0#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact hw8.2), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, hw8.1]
  refine stepS hrun hP hCL3 sl_os 10 0x10394 0xf9400863#32
    (.ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 3#5) 0x10#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldr64_gpr 3#5 3#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_true]; exact ts2.2), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ts2.1]
  have w6 : m3 ⊨ ((sp - 16#64) ↦₆₄ o6) ∗ (((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗
      ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
      ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
      HW ∗ E0 ∗ AAD ∗ IO ∗ (r 6#5 ↦ₛ t) ∗ CAP ∗ D ∗ R) := Satisfies.of_eq hm5 (by ac_rfl)
  have c6 := sat64_read w6
  have hm6 := sat64_write w6 (r 23#5)
  refine stepC hrun hP hCL3 sl_os 11 0x10398 0xf9001bf7#32
    (.str .X64 (.gpr 23#5) (.Offset .sp 0x30#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_str64_sp 23#5 (by decide) _ hal' (by rw [a48]; exact c6.2.2), pc4, a48]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hCL4
  rw [mkS_mem] at hCL4
  generalize m3.write64 (sp - 16#64) (r 23#5) = m4 at hm6 hCL4 ⊢
  refine stepS hrun hP hCL4 sl_os 12 0x1039c 0xaa0403f7#32
    (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 4#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 23#5 4#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  -- blr x3: aad update
  refine stepS hrun hP hCL4 sl_os 13 0x103a0 0xd63f0060#32
    (.blr (.gpr 3#5)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  rw [← hFR, frame_split (sp - 64#64) 80 4176 4256 rfl rfl (by omega) rfl (by omega), ← hEng0,
    ← hAAD] at hm6
  refine call_internal (name := "ossl_gcm_aad_update")
    (x := (key, iv, A, ro, a)) haad.2 hE (off := 0x10220)
    (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (F := ((sp - 16#64) ↦₆₄ r 23#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗
      ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
      ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗
      stackFrameAt (sp - 64#64 - BitVec.ofNat 64 80) 4176 ∗ (r 0#5 ↦ₛ pm) ∗
      HW ∗ IO ∗ (r 6#5 ↦ₛ t) ∗ CAP ∗ R)
    hrun hal' hCL4 ?_ ?_
  · dsimp only [provAadSpec]
    rw [region_frame _ 80 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨hla, hbA⟩, ?_⟩
    rw [hD]
    exact Satisfies.of_eq hm6 (by ac_rfl)
  intro sf hRet hpost
  dsimp only [provAadSpec] at hpost
  rw [region_frame _ 80 rfl (by omega) (by omega)] at hpost
  simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false] at hpost
  rw [sepConj_assoc, sat_pure_sep] at hpost
  obtain ⟨hw0, hpost⟩ := hpost
  have hCL5 := hRet.code
  have run1 : sf.status = .Running := hRet.running
  have hw0' : (sf.regs.regs 0#5).truncate 32 = 1#32 := hw0
  rw [← mkS_self sf, hRet.pc, hRet.sp]
  simp only [upd_apply, if_true]
  generalize hm7 : sf.mem = m5 at hpost hCL5 ⊢
  generalize hr1 : sf.regs.regs = r1 at hw0' ⊢
  have k1 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r1 k =
      (if k = 23#5 then r 4#5 else if k = 22#5 then r 6#5 else if k = 21#5 then r 5#5
       else if k = 19#5 then r 0#5 else if k = 20#5 then r 3#5
       else if k = 29#5 then sp - 64#64 else r k) := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [← hr1, hRet.kept k h1 h2]
    simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 3#5 (by decide))]
  have x19 : r1 19#5 = r 0#5 := by rw [k1 _ (by decide) (by decide)]; simp
  have x20 : r1 20#5 = r 3#5 := by rw [k1 _ (by decide) (by decide)]; simp
  have x21 : r1 21#5 = r 5#5 := by rw [k1 _ (by decide) (by decide)]; simp
  have x22 : r1 22#5 = r 6#5 := by rw [k1 _ (by decide) (by decide)]; simp
  have x23 : r1 23#5 = r 4#5 := by rw [k1 _ (by decide) (by decide)]; simp
  rw [show sf.vregs.regs = sf.vregs.regs from rfl]
  generalize hv1 : sf.vregs.regs = v1
  have kv1 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v1 k).truncate 64 = (v k).truncate 64 :=
    fun k h1 h2 => by rw [← hv1]; exact hRet.vkept k h1 h2
  generalize sf.pstate = ps1
  refine stepS run1 hP hCL5 sl_os 14 0x103a4 0x34000400#32
    (.cbz .W32 false (.gpr 0#5) 0x80#64) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_cbz32 0#5 (by decide)]
  rw [if_neg (by rw [hw0']; decide), pc4]
  -- reassemble the frame
  generalize hEng1 : provEng (provRepOf Rep) pl (r 0#5) ⟨key, some iv, A ++ a, none⟩ = E1 at hpost
  have hm8 : m5 ⊨ FR ∗ (E1 ∗ AAD ∗ D ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗
      ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗
      (r 0#5 ↦ₛ pm) ∗ HW ∗ IO ∗ (r 6#5 ↦ₛ t) ∗ CAP ∗ R) := by
    rw [← hFR, frame_split (sp - 64#64) 80 4176 4256 rfl rfl (by omega) rfl (by omega), ← hAAD,
      ← hD]
    exact Satisfies.of_eq hpost (by ac_rfl)
  clear hpost
  have hHWR5 : Readable m5 (r 0#5 + 232#64) (lc ++ leBytes 8 (tableAddr pl)) := by
    refine readable_of_rw (F := FR ∗ E1 ∗ AAD ∗ D ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗
      ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗
      ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗
      (r 0#5 ↦ₛ pm) ∗ IO ∗ (r 6#5 ↦ₛ t) ∗ CAP ∗ R) ?_
    rw [hHW]; exact Satisfies.of_eq hm8 (by ac_rfl)
  have hw9 : m5.read64 (r 0#5 + 0xf0#64) = tableAddr pl ∧ m5.canRead (r 0#5 + 0xf0#64) 8 = true := by
    have l : (lc ++ leBytes 8 (tableAddr pl)).length = 16 := by simp [hlc, leBytes_length]
    have h1 := read64_word hHWR5 8 (tableAddr pl) (by omega)
      (by rw [List.drop_left' hlc, List.take_of_length_le (by simp [leBytes_length])])
    have h2 := canRead_slice hHWR5 8 8 (by omega)
    rw [a240] at h1 h2
    exact ⟨h1, h2⟩
  have hD5 : m5 ⊨ opensslDebianAesGcmLib.dataInit pl ∗ (FR ∗ E1 ∗ AAD ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗
      ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗
      ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗
      (r 0#5 ↦ₛ pm) ∗ HW ∗ IO ∗ (r 6#5 ↦ₛ t) ∗ CAP ∗ R) := by
    rw [hD]; exact Satisfies.of_eq hm8 (by ac_rfl)
  have ts3 := table_slot hD5 24 (by omega) _ (slot 3
    "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" 0xff40 rfl
    (by decide +kernel))
  rw [show tableAddr pl + BitVec.ofNat 64 24 = tableAddr pl + 0x18#64 from rfl] at ts3
  refine stepS run1 hP hCL5 sl_os 15 0x103a8 0xf9407a64#32
    (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 19#5) 0xf0#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) _
    (by rw [x19]; exact hw9.2), pc4]
  simp only [x19, hw9.1]
  refine stepS run1 hP hCL5 sl_os 16 0x103ac 0xaa1503e3#32
    (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 21#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 3#5 21#5 (by decide) (by decide), pc4]
  refine stepS run1 hP hCL5 sl_os 17 0x103b0 0xaa1703e2#32
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 23#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 2#5 23#5 (by decide) (by decide), pc4]
  refine stepS run1 hP hCL5 sl_os 18 0x103b4 0xaa1403e1#32
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 1#5 20#5 (by decide) (by decide), pc4]
  refine stepS run1 hP hCL5 sl_os 19 0x103b8 0xaa1303e0#32
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 0#5 19#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, x19, x20, x21, x23]
  refine stepS run1 hP hCL5 sl_os 20 0x103bc 0xf9400c84#32
    (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 4#5) 0x18#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldr64_gpr 4#5 4#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact ts3.2), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ts3.1]
  refine stepS run1 hP hCL5 sl_os 21 0x103c0 0xd63f0080#32
    (.blr (.gpr 4#5)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  rw [← hFR, frame_split (sp - 64#64) 368 3888 4256 rfl rfl (by omega) rfl (by omega), ← hEng1,
    ← hIO, ← hCAP] at hm8
  refine call_internal (name := "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]")
    (x := (pm, key, iv, A ++ a, none, io, x, o, cap)) hupd hE (off := 0xff40)
    (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (F := ((sp - 16#64) ↦₆₄ r 23#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗
      ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
      ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗
      stackFrameAt (sp - 64#64 - BitVec.ofNat 64 368) 3888 ∗ HW ∗ AAD ∗ (r 6#5 ↦ₛ t) ∗ R)
    run1 hal' hCL5 ?_ ?_
  · dsimp only [provUpdateSpecNoWrap, provUpdateSpec]
    rw [region_frame _ 368 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨by simpa [x20] using hnw, ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨hpm, hlx, hlo, by simpa using hbx, hcap⟩, ?_⟩
    rw [hD]
    exact Satisfies.of_eq hm8 (by ac_rfl)
  intro sf2 hRet2 hpost
  dsimp only [provUpdateSpecNoWrap, provUpdateSpec] at hpost
  rw [region_frame _ 368 rfl (by omega) (by omega)] at hpost
  simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, Option.getD_none,
    List.nil_append, List.length_nil] at hpost
  rw [sepConj_assoc, sat_pure_sep] at hpost
  obtain ⟨hw2, hpost⟩ := hpost
  have hCL6 := hRet2.code
  have run2 : sf2.status = .Running := hRet2.running
  have hw2' : (sf2.regs.regs 0#5).truncate 32 = 1#32 := hw2
  rw [← mkS_self sf2, hRet2.pc, hRet2.sp]
  simp only [upd_apply, if_true]
  generalize hm9 : sf2.mem = m6 at hpost hCL6 ⊢
  generalize hr2 : sf2.regs.regs = r2 at hw2' ⊢
  have k2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r2 k = r1 k := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [← hr2, hRet2.kept k h1 h2]
    simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 4#5 (by decide)),
      if_neg (ne 3#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)),
      if_neg (ne 0#5 (by decide))]
  have y19 : r2 19#5 = r 0#5 := by rw [k2 _ (by decide) (by decide), x19]
  have y22 : r2 22#5 = r 6#5 := by rw [k2 _ (by decide) (by decide), x22]
  generalize hv2 : sf2.vregs.regs = v2
  have kv2 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v2 k).truncate 64 = (v k).truncate 64 :=
    fun k h1 h2 => by rw [← hv2, hRet2.vkept k h1 h2]; exact kv1 k h1 h2
  generalize sf2.pstate = ps2
  refine stepS run2 hP hCL6 sl_os 22 0x103c4 0x34000300#32
    (.cbz .W32 false (.gpr 0#5) 0x60#64) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_cbz32 0#5 (by decide)]
  rw [if_neg (by rw [hw2']; decide), pc4]
  generalize hC : (if encBit pm = true then ctrBytes key iv 0 x else x) = C at hpost
  generalize hEng2 : provEng (provRepOf Rep) pl (r 0#5) ⟨key, some iv, A ++ a, some C⟩ = E2 at hpost
  generalize hIOp : ioPost io (r 3#5) (r 5#5) x (ctrBytes key iv 0 x) = IOp at hpost
  have hm10 : m6 ⊨ FR ∗ ((r 0#5 ↦ₛ pm) ∗ E2 ∗ IOp ∗ CAP ∗ D ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗
      ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗
      ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗
      HW ∗ AAD ∗ (r 6#5 ↦ₛ t) ∗ R) := by
    rw [← hFR, frame_split (sp - 64#64) 368 3888 4256 rfl rfl (by omega) rfl (by omega), ← hCAP,
      ← hD]
    exact Satisfies.of_eq hpost (by ac_rfl)
  clear hpost
  have hHWR6 : Readable m6 (r 0#5 + 232#64) (lc ++ leBytes 8 (tableAddr pl)) := by
    refine readable_of_rw (F := FR ∗ (r 0#5 ↦ₛ pm) ∗ E2 ∗ IOp ∗ CAP ∗ D ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗
      ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗
      ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗
      AAD ∗ (r 6#5 ↦ₛ t) ∗ R) ?_
    rw [hHW]; exact Satisfies.of_eq hm10 (by ac_rfl)
  have hw10 : m6.read64 (r 0#5 + 0xf0#64) = tableAddr pl ∧ m6.canRead (r 0#5 + 0xf0#64) 8 = true := by
    have l : (lc ++ leBytes 8 (tableAddr pl)).length = 16 := by simp [hlc, leBytes_length]
    have h1 := read64_word hHWR6 8 (tableAddr pl) (by omega)
      (by rw [List.drop_left' hlc, List.take_of_length_le (by simp [leBytes_length])])
    have h2 := canRead_slice hHWR6 8 8 (by omega)
    rw [a240] at h1 h2
    exact ⟨h1, h2⟩
  have hD6 : m6 ⊨ opensslDebianAesGcmLib.dataInit pl ∗ (FR ∗ (r 0#5 ↦ₛ pm) ∗ E2 ∗ IOp ∗ CAP ∗
      ((sp - 16#64) ↦₆₄ r 23#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗
      ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗
      HW ∗ AAD ∗ (r 6#5 ↦ₛ t) ∗ R) := by
    rw [hD]; exact Satisfies.of_eq hm10 (by ac_rfl)
  have ts4 := table_slot hD6 32 (by omega) _ (slot 4 "ossl_gcm_cipher_final" 0x102e4 rfl
    (by decide +kernel))
  rw [show tableAddr pl + BitVec.ofNat 64 32 = tableAddr pl + 0x20#64 from rfl] at ts4
  refine stepS run2 hP hCL6 sl_os 23 0x103c8 0xf9407a62#32
    (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 19#5) 0xf0#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) _ (by rw [y19]; exact hw10.2), pc4]
  simp only [y19, hw10.1]
  refine stepS run2 hP hCL6 sl_os 24 0x103cc 0xd2800200#32
    (.moveWide .W64 .MOVZ (.gpr 0#5) 0x10#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 0#5 (by decide), pc4]
  refine stepS run2 hP hCL6 sl_os 25 0x103d0 0xaa1603e1#32
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 1#5 22#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, y22,
    show BitVec.zeroExtend 64 (16#16) = 16#64 from rfl]
  refine stepS run2 hP hCL6 sl_os 26 0x103d4 0xf9401042#32
    (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 2#5) 0x20#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldr64_gpr 2#5 2#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact ts4.2), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ts4.1]
  have hpm6 : m6 ⊨ (r 0#5 ↦ₛ pm) ∗ (FR ∗ E2 ∗ IOp ∗ CAP ∗ D ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗
      ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗
      ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗
      HW ∗ AAD ∗ (r 6#5 ↦ₛ t) ∗ R) := Satisfies.of_eq hm10 (by ac_rfl)
  have hs := sat_write64' hpm6 24 (by omega) 16#64
  rw [store_taglen] at hs
  have a18 : r 0#5 + 0x18#64 = r 0#5 + BitVec.ofNat 64 24 := rfl
  refine stepC run2 hP hCL6 sl_os 27 0x103d8 0xf9000e60#32
    (.str .X64 (.gpr 0#5) (.Offset (.gpr 19#5) 0x18#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_str64_gpr 0#5 19#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, y19, a18]; exact hs.1), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, y19, a18]
  intro hCL7
  rw [mkS_mem] at hCL7
  have hm11 := hs.2
  clear hs
  generalize m6.write64 (r 0#5 + BitVec.ofNat 64 24) 16#64 = m7 at hm11 hCL7 ⊢
  refine stepS run2 hP hCL7 sl_os 28 0x103dc 0xaa1303e0#32
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_mov 0#5 19#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, y19]
  refine stepS run2 hP hCL7 sl_os 29 0x103e0 0xd63f0040#32
    (.blr (.gpr 2#5)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  rw [← hEng2, ← hFR] at hm11
  have hfpre : (if encBit (setTaglen16 pm) = true then t.length = 16
      else t.length = taglenOf (setTaglen16 pm) ∧ taglenOf (setTaglen16 pm) ≤ 16) := by
    rw [taglenOf_set pm hpm]
    split <;> omega
  refine call_internal (name := "ossl_gcm_cipher_final")
    (x := (setTaglen16 pm, key, iv, A ++ a, some C, t)) hfin.2 hE (off := 0x102e4)
    (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (F := ((sp - 16#64) ↦₆₄ r 23#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗
      ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
      ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗ HW ∗ AAD ∗ IOp ∗ CAP ∗ R)
    run2 hal' hCL7 ?_ ?_
  · dsimp only [provFinalSpec]
    rw [region_frame _ 4256 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨setTaglen16_length pm hpm, h6, hfpre⟩, ?_⟩
    rw [hD]
    exact Satisfies.of_eq hm11 (by ac_rfl)
  intro sf3 hRet3 hpost
  dsimp only [provFinalSpec] at hpost
  rw [region_frame _ 4256 rfl (by omega) (by omega), encBit_set pm hpm] at hpost
  simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false,
    Option.getD_some] at hpost
  have hCL8 := hRet3.code
  have run3 : sf3.status = .Running := hRet3.running
  -- the verdict and the bytes at `tag`
  
  have hfinal : ∃ w : BitVec 32, ∃ tg : List (BitVec 8),
      sf3.readReg32 .x0 = w ∧
      (if encBit pm = true then w = 1#32 ∧ tg = (tagBlock key iv (A ++ a) C).take 16
        else w = (if t = (tagBlock key iv (A ++ a) C).take 16 then 1#32 else 0#32) ∧ tg = t) ∧
      (sf3.mem ⊨ (r 0#5 ↦ₛ setTaglen16 pm) ∗ (r 6#5 ↦ₛ tg) ∗
        provEng (provRepOf Rep) pl (r 0#5) (GcmAbs.keyed key) ∗ stackFrameAt (sp - 64#64) 4256 ∗
        opensslDebianAesGcmLib.dataInit pl ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗
        ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗
        ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
        ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗ HW ∗ AAD ∗ IOp ∗ CAP ∗ R) := by
    cases henc : encBit pm
    · rw [henc] at hpost
      simp only [Bool.false_eq_true, if_false, sepConj_assoc] at hpost
      rw [sat_pure_sep] at hpost
      obtain ⟨hv, hpost⟩ := hpost
      rw [hlt] at hv
      refine ⟨_, t, hv, by simp, ?_⟩
      exact Satisfies.of_eq hpost (by ac_rfl)
    · rw [henc] at hpost
      simp only [if_true, sepConj_assoc] at hpost
      rw [sat_pure_sep, setTaglen16_idem pm hpm] at hpost
      obtain ⟨hv, hpost⟩ := hpost
      refine ⟨_, (tagBlock key iv (A ++ a) C).take 16, hv, by simp, ?_⟩
      exact Satisfies.of_eq hpost (by ac_rfl)
  clear hpost
  obtain ⟨w, tg, hw3, hcase, hpost⟩ := hfinal
  have hw3' : (sf3.regs.regs 0#5).truncate 32 = w := hw3
  rw [← mkS_self sf3, hRet3.pc, hRet3.sp]
  simp only [upd_apply, if_true]
  generalize hm12 : sf3.mem = m8 at hpost hCL8 ⊢
  generalize hr3 : sf3.regs.regs = r3 at hw3' ⊢
  have k3 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r3 k = r2 k := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [← hr3, hRet3.kept k h1 h2]
    simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 2#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide))]
  generalize hv3 : sf3.vregs.regs = v3
  have kv3 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v3 k).truncate 64 = (v k).truncate 64 :=
    fun k h1 h2 => by rw [← hv3, hRet3.vkept k h1 h2]; exact kv2 k h1 h2
  generalize sf3.pstate = ps3
  generalize hQ : (r 0#5 ↦ₛ setTaglen16 pm) ∗ (r 6#5 ↦ₛ tg) ∗
        provEng (provRepOf Rep) pl (r 0#5) (GcmAbs.keyed key) ∗ stackFrameAt (sp - 64#64) 4256 ∗
        opensslDebianAesGcmLib.dataInit pl ∗ HW ∗ AAD ∗ IOp ∗ CAP ∗ ((sp - 8#64) ↦₆₄ o7) ∗ R = Q
  have hm13 : m8 ⊨ ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗
      ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q := by
    rw [← hQ]; exact Satisfies.of_eq hpost (by ac_rfl)
  clear hpost
  have g0 := sat64_read hm13
  have g1 := sat64_read (show m8 ⊨ ((sp - 56#64) ↦₆₄ r 30#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
      ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q) from Satisfies.of_eq hm13 (by ac_rfl))
  have g2 := sat64_read (show m8 ⊨ ((sp - 48#64) ↦₆₄ r 19#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
      ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q) from Satisfies.of_eq hm13 (by ac_rfl))
  have g3 := sat64_read (show m8 ⊨ ((sp - 40#64) ↦₆₄ r 20#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
      ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q) from Satisfies.of_eq hm13 (by ac_rfl))
  have g4 := sat64_read (show m8 ⊨ ((sp - 32#64) ↦₆₄ r 21#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
      ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗
      ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q) from Satisfies.of_eq hm13 (by ac_rfl))
  have g5 := sat64_read (show m8 ⊨ ((sp - 24#64) ↦₆₄ r 22#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
      ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗
      ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q) from Satisfies.of_eq hm13 (by ac_rfl))
  have g6 := sat64_read (show m8 ⊨ ((sp - 16#64) ↦₆₄ r 23#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
      ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗
      ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗ Q) from Satisfies.of_eq hm13 (by ac_rfl))
  refine stepS run3 hP hCL8 sl_os 30 0x103e4 0x7100001f#32
    (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_cmp32_imm 0#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 31 0x103e8 0xf9401bf7#32
    (.ldr .W64 .X64 false (.gpr 23#5) (.Offset .sp 0x30#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldr64_sp 23#5 (by decide) _ hal' (by rw [a48]; exact g6.2.1), pc4, a48, g6.1]
  refine stepS run3 hP hCL8 sl_os 32 0x103ec 0x1a9f07e0#32
    (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .EQ) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_csinc32 0#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 33 0x103f0 0xa94153f3#32
    (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact g2.2.1)
    (by rw [a16, a24]; exact g3.2.1), pc4, a16, a24, g2.1, g3.1]
  refine stepS run3 hP hCL8 sl_os 34 0x103f4 0xa9425bf5#32
    (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldp64_sp 21#5 22#5 (by decide) (by decide) _ hal' (by rw [a32]; exact g4.2.1)
    (by rw [a32, a40]; exact g5.2.1), pc4, a32, a40, g4.1, g5.1]
  refine stepS run3 hP hCL8 sl_os 35 0x103f8 0xa8c47bfd#32
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x40#64)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' g0.2.1 (by rw [a8]; exact g1.2.1),
    pc4, a8, g0.1, g1.1, show sp - 64#64 + 64#64 = sp by bv_omega]
  refine stepS run3 hP hCL8 sl_os 36 0x103fc 0xd50323bf#32
    (.hint 0x1d#7) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_hint, pc4]
  refine stepS run3 hP hCL8 sl_os 37 0x10400 0xd2800001#32
    (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 1#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 38 0x10404 0xd2800002#32
    (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 2#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 39 0x10408 0xd2800003#32
    (.moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 3#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 40 0x1040c 0xd2800004#32
    (.moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 4#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 41 0x10410 0xd2800005#32
    (.moveWide .W64 .MOVZ (.gpr 5#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 5#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 42 0x10414 0xd2800006#32
    (.moveWide .W64 .MOVZ (.gpr 6#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 6#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 43 0x10418 0xd2800010#32
    (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 16#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 44 0x1041c 0xd2800011#32
    (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_movz64 17#5 (by decide), pc4]
  refine stepS run3 hP hCL8 sl_os 45 0x10420 0xd65f03c0#32
    (.ret (.gpr 30#5)) (by rfl) (by decide) (by decide +kernel) (by rfl) ?_
  rw [ex_ret]
  refine Reach.done (done_of_mkS run3 ?_ rfl ?_ ?_ ?_)
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rfl
  · intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 → k ≠ j := fun j hj e => by subst e; omega
    have n30 : k ≠ 30#5 := fun e => by subst e; simp at h2
    show _ = r k
    simp only [upd_apply, if_neg (ne 17#5 (by decide)), if_neg (ne 16#5 (by decide)),
      if_neg (ne 6#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 4#5 (by decide)),
      if_neg (ne 3#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)),
      if_neg (ne 0#5 (by decide)), if_neg n30]
    by_cases c29 : k = 29#5
    · simp [c29]
    by_cases c22 : k = 22#5
    · simp [c22]
    by_cases c21 : k = 21#5
    · simp [c21]
    by_cases c20 : k = 20#5
    · simp [c20]
    by_cases c19 : k = 19#5
    · simp [c19]
    by_cases c23 : k = 23#5
    · simp [c23]
    simp only [if_neg c29, if_neg c22, if_neg c21, if_neg c20, if_neg c19, if_neg c23]
    rw [k3 k h1 h2, k2 k h1 h2, k1 k h1 h2]
    simp only [if_neg c23, if_neg c22, if_neg c21, if_neg c20, if_neg c19, if_neg c29]
  · intro k h1 h2
    exact kv3 k h1 h2
  · dsimp only [provOneShotSpecNoWrap, provOneShotSpec]
    rw [region_frame _ 4320 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, BitVec.reduceEq, if_false]
    rw [hC, hHW, hAAD, hCAP, hD, hIOp]
    have hz : (AddWithCarry32 ((r3 0#5).truncate 32) (~~~(0#32)) true).2.z = decide (w = 0#32) := by
      rw [cmp32_z, hw3']
    rw [show (~~~(0#32)) = 4294967295#32 from rfl] at hz
    have hfr : m8 ⊨ (r 6#5 ↦ₛ tg) ∗ ((r 0#5 ↦ₛ setTaglen16 pm) ∗ HW ∗
        provEng (provRepOf Rep) pl (r 0#5) (GcmAbs.keyed key) ∗ AAD ∗ IOp ∗ CAP ∗
        stackFrameAt sp 4320 ∗ D ∗ R) := by
      rw [frame_split sp 64 4256 4320 rfl rfl (by omega) rfl (by omega), frame64,
        show BitVec.ofNat 64 64 = 64#64 from rfl, ← hD]
      have : m8 ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
          ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
          ((sp - 64#64) ↦₆₄ v0) ∗ ((sp - 56#64) ↦₆₄ v1) ∗ ((sp - 48#64) ↦₆₄ v2) ∗
          ((sp - 40#64) ↦₆₄ v3) ∗ ((sp - 32#64) ↦₆₄ v4) ∗ ((sp - 24#64) ↦₆₄ v5) ∗
          ((sp - 16#64) ↦₆₄ v6) ∗ ((sp - 8#64) ↦₆₄ v7)) ∗
          ((r 0#5 ↦ₛ setTaglen16 pm) ∗ (r 6#5 ↦ₛ tg) ∗
          provEng (provRepOf Rep) pl (r 0#5) (GcmAbs.keyed key) ∗ stackFrameAt (sp - 64#64) 4256 ∗
          opensslDebianAesGcmLib.dataInit pl ∗ HW ∗ AAD ∗ IOp ∗ CAP ∗ R) := by
        simp only [sepExists_sepConj, sat_sepExists]
        refine ⟨r 29#5, r 30#5, r 19#5, r 20#5, r 21#5, r 22#5, r 23#5, o7, ?_⟩
        rw [← hQ] at hm13
        exact Satisfies.of_eq hm13 (by ac_rfl)
      exact Satisfies.of_eq this (by ac_rfl)
    cases henc : encBit pm
    · rw [henc, if_neg (by decide)] at hcase
      obtain ⟨hwv, htg⟩ := hcase
      subst htg
      simp only [Bool.false_eq_true, if_false, sepConj_assoc]
      rw [sat_pure_sep]
      refine ⟨?_, Satisfies.of_eq hfr (by ac_rfl)⟩
      have hCx : C = x := by rw [← hC, henc]; rfl
      rw [hCx] at hwv
      rw [hCx]
      by_cases h : tg = (tagBlock key iv (A ++ a) x).take 16
      · rw [if_pos h] at hwv
        rw [hwv] at hz
        rw [if_pos h]
        simp [mkS, State.readReg32, State.readReg64, RegFile.read, upd, ConditionHolds, hz]
      · rw [if_neg h] at hwv
        rw [hwv] at hz
        rw [if_neg h]
        simp [mkS, State.readReg32, State.readReg64, RegFile.read, upd, ConditionHolds, hz]
    · rw [henc, if_pos rfl] at hcase
      obtain ⟨hwv, htg⟩ := hcase
      simp only [if_true, sepConj_assoc]
      rw [sat_pure_sep, ← htg]
      refine ⟨?_, Satisfies.of_eq hfr (by ac_rfl)⟩
      rw [hwv] at hz
      simp [mkS, State.readReg32, State.readReg64, RegFile.read, upd, ConditionHolds, hz]

end AesGcmGoalV3
end

open AesGcmDebian Arm64 Arm64.Obj in
theorem solution (Rep : GcmRep)
    (haad : publicOk "ossl_gcm_aad_update" (provAadSpec (provRepOf Rep)))
    (hupd : internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      (provUpdateSpecNoWrap (provRepOf Rep)))
    (hfin : publicOk "ossl_gcm_cipher_final" (provFinalSpec (provRepOf Rep))) :
    publicOk "ossl_gcm_one_shot" (provOneShotSpecNoWrap (provRepOf Rep)) :=
  AesGcmGoalV3.oneShotNW_ok Rep haad hupd hfin
