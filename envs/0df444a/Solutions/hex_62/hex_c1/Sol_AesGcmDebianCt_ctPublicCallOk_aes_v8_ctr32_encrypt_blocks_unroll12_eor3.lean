-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_aes_v8_ctr32_encrypt_blocks_unroll12_eor3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T02:49:17.641775+00:00
-- url     : https://prove2.me/submissions/d2747869-9f8f-4695-858d-2a24b6637a7e

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Mathlib.Data.List.Induction
import Theorems.hex_ad.hex_22.Thm_AesGcmDebianCt_reaches_ret_aes_v8_ctr32_encrypt_blocks_unroll12_eor3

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

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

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

theorem read8_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (j : Nat) (hj : j < bs.length) : m.read8 (a + BitVec.ofNat 64 j) = bs[j] := (h j hj).1

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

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

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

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

theorem Run.running {p : Program} {Q : State → Prop} {s : State} (h : Run p Q s) :
    s.status = .Running := by cases h <;> assumption

/-- The walk continues after a known instruction. -/
theorem Run.inv {p : Program} {Q : State → Prop} {s : State} (h : Run p Q s) {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hn : isRet i = false) :
    Run p Q (execInstWithSvc (evalSvc p.svc) i s) := by
  cases h with
  | ret _ g _ => rw [hf] at g; cases g; simp [isRet] at hn
  | step _ g _ k => rw [hf] at g; cases g; exact k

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

end AesGcmCtAes
end

section
/-! `Reach p s Q` with the rules of the single-run framework, as `Run`: the walks ported from the
functional proofs end at the `ret` (`Reach.ret`). -/

set_option autoImplicit false

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw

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

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebianCt


end AesGcmCtAes
end

section
/-! # The counter-mode walk for arbitrary round keys

The constant-time contract allows any 244 `AES_KEY` bytes with a valid round count, so the walk's
"key" is the schedule itself: `encK ks` is the AES cipher with the round keys stored in `ks`. -/

set_option autoImplicit false

namespace AesGcmDebian.Ctr

open AesGcmDebianCt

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

end AesGcmPort
end

section
/-! # The lockstep check without list traversals

For a long function, `tblT` and `W[k]?` make the check quadratic. Here the annotation is looked up
by chunks of 32, and a range of words is checked by recursion over the words themselves. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw Leakage
open AesGcmDebianCt (opensslDebianAesGcmCtLib opensslDebianAesGcmCtText)

def tblC (F : Nat) (cs : List (List (Option Pt))) (off : Nat) : Option Pt :=
  if Nat.ble F off && (off % 4 == 0) then
    match cs[(off - F) / 4 / 32]? with
    | some c => (c[(off - F) / 4 % 32]?).join
    | none => none
  else none

/-- The words `ws` at `off`, `off + 4`, … pass the check. -/
def checkL (T : Nat → Option Pt) : Nat → List (BitVec 32) → Bool
  | _, [] => true
  | off, w :: ws =>
    (match T off with
      | none => true
      | some q => match decode w with
        | some i => okAt T off i q
        | none => false) && checkL T (off + 4) ws

theorem checkL_at (T : Nat → Option Pt) : ∀ (ws : List (BitVec 32)) (off : Nat),
    checkL T off ws = true → ∀ (j : Nat) (w : BitVec 32), ws[j]? = some w → ∀ q,
      T (off + 4 * j) = some q → ∃ i, decode w = some i ∧ okAt T (off + 4 * j) i q = true
  | [], _, _, j, _, h => by simp at h
  | w0 :: ws, off, h, j, w, hw => by
    intro q hq
    simp only [checkL, Bool.and_eq_true] at h
    obtain ⟨h0, hr⟩ := h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
      subst hw
      rw [Nat.mul_zero, Nat.add_zero] at hq ⊢
      rw [hq] at h0
      simp only at h0
      cases hd : decode w0 with
      | none => rw [hd] at h0; cases h0
      | some i => rw [hd] at h0; exact ⟨i, rfl, h0⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at hw
      have e : off + 4 * (j + 1) = off + 4 + 4 * j := by omega
      rw [e] at hq ⊢
      exact checkL_at T ws (off + 4) hr j w hw q hq

/-- The nodes of a slice without relocations, from a check of every word. -/
theorem nodesC {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (hF : F % 4 = 0 ∧ F + 4 * W.length ≤ 67272) (T : Nat → Option Pt)
    (hT : ∀ off q, T off = some q → F ≤ off ∧ off % 4 = 0 ∧ off < F + 4 * W.length)
    (hr : (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    (h : ∀ k, k < W.length → ∀ q, T (F + 4 * k) = some q → ∃ i, (W[k]?).bind decode = some i ∧
      okAt T (F + 4 * k) i q = true) :
    ∀ off q, T off = some q → Node pl ex T off q := by
  intro off q hq
  obtain ⟨g1, g2, g3⟩ := hT off q hq
  have e : off = F + 4 * ((off - F) / 4) := by omega
  generalize hk : (off - F) / 4 = k at e
  have kW : k < W.length := by omega
  obtain ⟨i, hd, hok⟩ := h k kW q (e ▸ hq)
  rw [List.getElem?_eq_getElem kW, Option.bind_some] at hd
  refine ⟨i, fun m hm => ?_, e ▸ hok⟩
  exact fetch_slice hP hm S k off (List.getElem?_eq_getElem kW) (by omega)
    (relocAt_none_of_range hr (by omega) (by omega)) hd

/-- One chunk's check gives the node conditions of its words. -/
theorem chunk_nodes {F : Nat} {W : List (BitVec 32)} {T : Nat → Option Pt} {a n k : Nat}
    (h : checkL T (F + 4 * a) ((W.drop a).take n) = true) (h1 : a ≤ k) (h2 : k < a + n)
    (hk : k < W.length) (q : Pt) (hq : T (F + 4 * k) = some q) :
    ∃ i, (W[k]?).bind decode = some i ∧ okAt T (F + 4 * k) i q = true := by
  have w : ((W.drop a).take n)[k - a]? = some W[k] := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      show a + (k - a) = k by omega, List.getElem?_eq_getElem hk]
  have e : F + 4 * a + 4 * (k - a) = F + 4 * k := by omega
  obtain ⟨i, hd, hok⟩ := checkL_at T _ _ h (k - a) _ w q (e ▸ hq)
  exact ⟨i, by rw [List.getElem?_eq_getElem hk]; exact hd, e ▸ hok⟩

theorem sub_tblC {F : Nat} {cs : List (List (Option Pt))} {off : Nat} {q : Pt}
    (h : tblC F cs off = some q) : F ≤ off ∧ off % 4 = 0 ∧ (off - F) / 4 / 32 < cs.length := by
  unfold tblC at h
  split at h
  case isFalse => cases h
  rename_i g
  rw [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at g
  refine ⟨g.1, g.2, ?_⟩
  by_contra c
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

end AesGcmCtAes
end

section
/-! The register annotation of `aes_v8_ctr32_encrypt_blocks_unroll12_eor3`, in chunks of 32 words
(generated by `Gen.analyze`). -/

set_option autoImplicit false

namespace AesGcmCtAes.Ctr32U12.Reg

def c0 : List (Option Pt) := [none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨63, false⟩,
  some ⟨63, false⟩,
  some ⟨63, false⟩,
  some ⟨63, false⟩,
  some ⟨63, false⟩,
  some ⟨63, true⟩,
  some ⟨191, true⟩,
  some ⟨191, true⟩,
  some ⟨191, true⟩,
  some ⟨191, true⟩,
  some ⟨191, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c1 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c2 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  none,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c3 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c4 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c5 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c6 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c7 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c8 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c9 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c10 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c11 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c12 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c13 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c14 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c15 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  none,
  none,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c16 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c17 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c18 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c19 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def c20 : List (Option Pt) := [some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩,
  some ⟨255, true⟩]

def cs : List (List (Option Pt)) := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20]

end AesGcmCtAes.Ctr32U12.Reg
end

section
/-! # One lockstep instruction, outside the annotated region -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes

open Arm64 Arm64.Obj AesGcmCtFw Leakage
open AesGcmDebianCt (arity opensslDebianAesGcmCtLib)

/-- What both runs know after one common instruction. -/
structure Next (pl : Placement) (ex : String → Option (State → State)) (Q : State → Prop)
    (i : Instr) (s n : State) : Prop where
  eq : n = execInstWithSvc (evalSvc (AesGcmCtFw.P pl ex).svc) i s
  walk : Run (AesGcmCtFw.P pl ex) Q n
  pc : n.pc = s.pc + 4#64
  run : n.status = .Running
  code : (AesGcmCtFw.P pl ex).CodeLoaded n.mem

theorem lock1 {pl : Placement} {ex : String → Option (State → State)}
    {stop₁ stop₂ : State → Prop} {Q₁ Q₂ : State → Prop} (hc : StopCompat stop₁ stop₂)
    {s₁ s₂ : State} {i : Instr} {q q' : Pt} (r1 : Run (AesGcmCtFw.P pl ex) Q₁ s₁)
    (r2 : Run (AesGcmCtFw.P pl ex) Q₂ s₂)
    (hf : ∀ m : Memory, (AesGcmCtFw.P pl ex).CodeLoaded m →
      (AesGcmCtFw.P pl ex).fetchMem m s₁.pc = some i)
    (c1 : (AesGcmCtFw.P pl ex).CodeLoaded s₁.mem) (c2 : (AesGcmCtFw.P pl ex).CodeLoaded s₂.mem)
    (hpc : s₁.pc = s₂.pc) (hn : isRet i = false) (ht : trans i q = some q') (ag : AgP q s₁ s₂)
    (k : ∀ n₁ n₂ : State, Next pl ex Q₁ i s₁ n₁ → Next pl ex Q₂ i s₂ n₂ → AgP q' n₁ n₂ →
      ObsEquiv (AesGcmCtFw.P pl ex) arity stop₁ stop₂ n₁ n₂) :
    ObsEquiv (AesGcmCtFw.P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  have f1 := hf _ c1
  have f2 : (AesGcmCtFw.P pl ex).fetchMem s₂.mem s₂.pc = some i := hpc ▸ hf _ c2
  have n1 := r1.inv f1 hn
  have n2 := r2.inv f2 hn
  obtain ⟨l, a, p1, p2⟩ := trans_ok i q q' ht (evalSvc (AesGcmCtFw.P pl ex).svc) s₁ s₂ hpc ag
    r1.running r2.running n1.running n2.running
  refine oe_exec (i := i) hc hpc ag.sp r1.running r2.running f1 f2 l (k _ _ ?_ ?_ a)
  · exact ⟨rfl, n1, p1, n1.running,
      codeLoaded_steps (Steps.step (Step.exec r1.running f1) (Steps.refl _)) c1⟩
  · exact ⟨rfl, n2, p2, n2.running,
      codeLoaded_steps (Steps.step (Step.exec r2.running f2) (Steps.refl _)) c2⟩

/-- Add a register to the public set. -/
theorem agP_add {m : Nat} {fl : Bool} {s t : State} (h : AgP ⟨m, fl⟩ s t) (n : BitVec 5)
    (e : s.regs.regs n = t.regs.regs n) : AgP ⟨m ||| 2 ^ n.toNat, fl⟩ s t := by
  refine ⟨h.sp, fun k hk => ?_, h.flags⟩
  have x : (m ||| 2 ^ n.toNat).testBit k.toNat = true := mem_regsOf.mp hk
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at x
  rcases x with x | x
  · exact h.regs k (mem_regsOf.mpr x)
  · rw [show k = n from BitVec.eq_of_toNat_eq x.symm]; exact e

end AesGcmCtAes
end

section
/-! `aes_v8_ctr32_encrypt_blocks_unroll12_eor3`: text offsets `0x1480`–`0x1ec0`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3 : List (BitVec 32) := [0xd503245f#32, 0xa9bb7bfd#32, 0x6d0127e8#32, 0x6d022fea#32, 0x6d0337ec#32, 0x6d043fee#32,
  0x910003fd#32, 0xb940f065#32, 0xb9400c88#32, 0x4c407898#32, 0x4c40a862#32, 0x510010a5#32,
  0xf100085f#32, 0x8b051067#32, 0x510008a5#32, 0x910100e7#32, 0x4c4078e1#32, 0x91008067#32,
  0x2a0503e6#32, 0x5ac00908#32, 0x4eb81f19#32, 0x1100050a#32, 0x4eb81f1a#32, 0x11000908#32,
  0x4eb81f00#32, 0x5ac0094a#32, 0x4e1c1d59#32, 0x54004509#32, 0xf100185f#32, 0x5ac0090c#32,
  0xd1000c42#32, 0x4e1c1d9a#32, 0x54003b03#32, 0xf100245f#32, 0x4eb81f1b#32, 0x1100050b#32,
  0x4eb81f1c#32, 0x1100090d#32, 0x5ac0096b#32, 0x4eb81f1d#32, 0x11000d08#32, 0x5ac009ad#32,
  0x4e1c1d7b#32, 0x5ac0090e#32, 0x4e1c1dbc#32, 0x4e1c1ddd#32, 0xd1000c42#32, 0x54002723#32,
  0xa9bf53f3#32, 0xa9bf5bf5#32, 0xa9bf63f7#32, 0x6dbe27e8#32, 0x6dbe2fea#32, 0x1100050f#32,
  0x11000913#32, 0x11000d14#32, 0x11001115#32, 0x11001516#32, 0x11001908#32, 0x4eb81f1e#32,
  0x5ac009ef#32, 0x4eb81f1f#32, 0x5ac00a73#32, 0x4eb81f08#32, 0x5ac00a94#32, 0x4eb81f09#32,
  0x5ac00ab5#32, 0x4eb81f0a#32, 0x5ac00ad6#32, 0x4eb81f0b#32, 0x5ac00917#32, 0xd1001842#32,
  0x4e1c1dfe#32, 0x4e1c1e7f#32, 0x4e1c1e88#32, 0x4e1c1ea9#32, 0x4e1c1eca#32, 0x4e1c1eeb#32,
  0x14000002#32, 0xd503201f#32, 0x4e284858#32, 0x4e286b18#32, 0x4e284859#32, 0x4e286b39#32,
  0x4e28485a#32, 0x4e286b5a#32, 0x4e28485b#32, 0x4e286b7b#32, 0x4e28485c#32, 0x4e286b9c#32,
  0x4e28485d#32, 0x4e286bbd#32, 0x4e28485e#32, 0x4e286bde#32, 0x4e28485f#32, 0x4e286bff#32,
  0x4e284848#32, 0x4e286908#32, 0x4e284849#32, 0x4e286929#32, 0x4e28484a#32, 0x4e28694a#32,
  0x4e28484b#32, 0x4e28696b#32, 0x4cdf78e2#32, 0x710008c6#32, 0x4e284878#32, 0x4e286b18#32,
  0x4e284879#32, 0x4e286b39#32, 0x4e28487a#32, 0x4e286b5a#32, 0x4e28487b#32, 0x4e286b7b#32,
  0x4e28487c#32, 0x4e286b9c#32, 0x4e28487d#32, 0x4e286bbd#32, 0x4e28487e#32, 0x4e286bde#32,
  0x4e28487f#32, 0x4e286bff#32, 0x4e284868#32, 0x4e286908#32, 0x4e284869#32, 0x4e286929#32,
  0x4e28486a#32, 0x4e28694a#32, 0x4e28486b#32, 0x4e28696b#32, 0x4cdf78e3#32, 0x54fff9ac#32,
  0x4e284858#32, 0x4e286b18#32, 0x4e284859#32, 0x4e286b39#32, 0x4e28485a#32, 0x4e286b5a#32,
  0x4e28485b#32, 0x4e286b7b#32, 0x4e28485c#32, 0x4e286b9c#32, 0x4e28485d#32, 0x4e286bbd#32,
  0x4e28485e#32, 0x4e286bde#32, 0x4e28485f#32, 0x4e286bff#32, 0x4e284848#32, 0x4e286908#32,
  0x4e284849#32, 0x4e286929#32, 0x4e28484a#32, 0x4e28694a#32, 0x4e28484b#32, 0x4e28696b#32,
  0x4cdf78e2#32, 0x4e284878#32, 0x4e286b18#32, 0x4e284879#32, 0x4e286b39#32, 0x4e28487a#32,
  0x4e286b5a#32, 0x4e28487b#32, 0x4e286b7b#32, 0x4e28487c#32, 0x4e286b9c#32, 0x4e28487d#32,
  0x4e286bbd#32, 0x4e28487e#32, 0x4e286bde#32, 0x4e28487f#32, 0x4e286bff#32, 0x4e284868#32,
  0x4e286908#32, 0x4e284869#32, 0x4e286929#32, 0x4e28486a#32, 0x4e28694a#32, 0x4e28486b#32,
  0x4e28696b#32, 0x4cdf78e3#32, 0x4e284858#32, 0x4e286b18#32, 0x11000509#32, 0x1100090a#32,
  0x4e284859#32, 0x4e286b39#32, 0x11000d0c#32, 0x1100110b#32, 0x4e28485a#32, 0x4e286b5a#32,
  0x1100150d#32, 0x1100190e#32, 0x5ac00929#32, 0x4e28485b#32, 0x4e286b7b#32, 0x11001d0f#32,
  0x11002113#32, 0x5ac0094a#32, 0x5ac0098c#32, 0x4e28485c#32, 0x4e286b9c#32, 0x11002514#32,
  0x11002915#32, 0x5ac0096b#32, 0x5ac009ad#32, 0x4e28485d#32, 0x4e286bbd#32, 0x11002d16#32,
  0x11003117#32, 0x5ac009ce#32, 0x5ac009ef#32, 0x4e28485e#32, 0x4e286bde#32, 0x5ac00a73#32,
  0x5ac00a94#32, 0x4e28485f#32, 0x4e286bff#32, 0x5ac00ab5#32, 0x5ac00ad6#32, 0x4e284848#32,
  0x4e286908#32, 0x5ac00af7#32, 0x4e284849#32, 0x4e286929#32, 0x4e28484a#32, 0x4e28694a#32,
  0x4e28484b#32, 0x4e28696b#32, 0x4cdf78e2#32, 0x4e284878#32, 0x4e286b18#32, 0x4e284879#32,
  0x4e286b39#32, 0x4e28487a#32, 0x4e286b5a#32, 0x4e28487b#32, 0x4e286b7b#32, 0x4cdf2004#32,
  0x4e28487c#32, 0x4e286b9c#32, 0x4e28487d#32, 0x4e286bbd#32, 0x4e28487e#32, 0x4e286bde#32,
  0x4e28487f#32, 0x4e286bff#32, 0x4cdf2010#32, 0x4e284868#32, 0x4e286908#32, 0x4e284869#32,
  0x4e286929#32, 0x4e28486a#32, 0x4e28694a#32, 0x4e28486b#32, 0x4e28696b#32, 0x4cdf2014#32,
  0x4cdf78e3#32, 0xaa0303e7#32, 0x4e284858#32, 0x4e286b18#32, 0x4e284859#32, 0x4e286b39#32,
  0x4e28485a#32, 0x4e286b5a#32, 0x4e28485b#32, 0x4e286b7b#32, 0x4e28485c#32, 0x4e286b9c#32,
  0x4e28485d#32, 0x4e286bbd#32, 0x4e28485e#32, 0x4e286bde#32, 0x4e28485f#32, 0x4e286bff#32,
  0x4e284848#32, 0x4e286908#32, 0x4e284849#32, 0x4e286929#32, 0x4e28484a#32, 0x4e28694a#32,
  0x4e28484b#32, 0x4e28696b#32, 0x4cdf78e2#32, 0x4e284878#32, 0xce016084#32, 0x4ea01c18#32,
  0x4e284879#32, 0xce0164a5#32, 0x4ea01c19#32, 0x4e28487a#32, 0xce0168c6#32, 0x4ea01c1a#32,
  0x4e28487b#32, 0xce016ce7#32, 0x4ea01c1b#32, 0x4e28487c#32, 0xce017210#32, 0x4ea01c1c#32,
  0x4e28487d#32, 0xce017631#32, 0x4ea01c1d#32, 0x4e28487e#32, 0xce017a52#32, 0x4ea01c1e#32,
  0x4e28487f#32, 0xce017e73#32, 0x4ea01c1f#32, 0x4e284868#32, 0xce012294#32, 0x4ea01c08#32,
  0x4e284869#32, 0xce0126b5#32, 0x4ea01c09#32, 0x4e28486a#32, 0xce012ad6#32, 0x4ea01c0a#32,
  0x4e28486b#32, 0xce012ef7#32, 0x4ea01c0b#32, 0x4cdf78e3#32, 0x4e1c1d38#32, 0x4e1c1d59#32,
  0x4e1c1d9a#32, 0x4e1c1d7b#32, 0x4c9f2024#32, 0x4e1c1dbc#32, 0x4e1c1ddd#32, 0x4e1c1dfe#32,
  0x4e1c1e7f#32, 0x4c9f2030#32, 0x4e1c1e88#32, 0x4e1c1ea9#32, 0x4e1c1eca#32, 0x4e1c1eeb#32,
  0x4c9f2034#32, 0x2a0503e6#32, 0x11003108#32, 0xf1003042#32, 0x54ffdf82#32, 0x6cc22fea#32,
  0x6cc227e8#32, 0xa8c163f7#32, 0xa8c15bf5#32, 0xa8c153f3#32, 0x91003042#32, 0xb40025e2#32,
  0x51003108#32, 0xf100085f#32, 0x54001ca9#32, 0xf100185f#32, 0xd1000c42#32, 0x11000d08#32,
  0x540012c3#32, 0xd1000c42#32, 0x11000d08#32, 0x54000063#32, 0xd503201f#32, 0xd503201f#32,
  0x4e284858#32, 0x4e286b18#32, 0x4e284859#32, 0x4e286b39#32, 0x4e28485a#32, 0x4e286b5a#32,
  0x4e28485b#32, 0x4e286b7b#32, 0x4e28485c#32, 0x4e286b9c#32, 0x4e28485d#32, 0x4e286bbd#32,
  0x4cdf78e2#32, 0x710008c6#32, 0x4e284878#32, 0x4e286b18#32, 0x4e284879#32, 0x4e286b39#32,
  0x4e28487a#32, 0x4e286b5a#32, 0x4e28487b#32, 0x4e286b7b#32, 0x4e28487c#32, 0x4e286b9c#32,
  0x4e28487d#32, 0x4e286bbd#32, 0x4cdf78e3#32, 0x54fffcac#32, 0x4e284858#32, 0x4e286b18#32,
  0x4e284859#32, 0x4e286b39#32, 0x4e28485a#32, 0x4e286b5a#32, 0x4e28485b#32, 0x4e286b7b#32,
  0x4e28485c#32, 0x4e286b9c#32, 0x4e28485d#32, 0x4e286bbd#32, 0x4cdf78e2#32, 0x4e284878#32,
  0x4e286b18#32, 0x4e284879#32, 0x4e286b39#32, 0x4e28487a#32, 0x4e286b5a#32, 0x4e28487b#32,
  0x4e286b7b#32, 0x4e28487c#32, 0x4e286b9c#32, 0x4e28487d#32, 0x4e286bbd#32, 0x4cdf78e3#32,
  0x4e284858#32, 0x4e286b18#32, 0x11000509#32, 0x1100090a#32, 0x4e284859#32, 0x4e286b39#32,
  0x11000d0c#32, 0x1100110b#32, 0x4e28485a#32, 0x4e286b5a#32, 0x1100150d#32, 0x1100190e#32,
  0x5ac00929#32, 0x4e28485b#32, 0x4e286b7b#32, 0x5ac0094a#32, 0x5ac0098c#32, 0x4e28485c#32,
  0x4e286b9c#32, 0x5ac0096b#32, 0x5ac009ad#32, 0x4e28485d#32, 0x4e286bbd#32, 0x5ac009ce#32,
  0x4cdf78e2#32, 0x4e284878#32, 0x4e286b18#32, 0x4e284879#32, 0x4e286b39#32, 0x4cdf2004#32,
  0x4e28487a#32, 0x4e286b5a#32, 0x4e28487b#32, 0x4e286b7b#32, 0x4cdfa010#32, 0x4e28487c#32,
  0x4e286b9c#32, 0x4e28487d#32, 0x4e286bbd#32, 0x4cdf78e3#32, 0xaa0303e7#32, 0x4e284858#32,
  0x4e286b18#32, 0x4e284859#32, 0x4e286b39#32, 0x4e28485a#32, 0x4e286b5a#32, 0x4e28485b#32,
  0x4e286b7b#32, 0x4e28485c#32, 0x4e286b9c#32, 0x4e28485d#32, 0x4e286bbd#32, 0x4cdf78e2#32,
  0x4e284878#32, 0xce016084#32, 0x4e284879#32, 0xce0164a5#32, 0x4e28487a#32, 0xce0168c6#32,
  0x4e28487b#32, 0xce016ce7#32, 0x4e28487c#32, 0xce017210#32, 0x4e28487d#32, 0xce017631#32,
  0x4cdf78e3#32, 0x4ea01c18#32, 0x4ea01c19#32, 0x4ea01c1a#32, 0x4ea01c1b#32, 0x4ea01c1c#32,
  0x4ea01c1d#32, 0x4e1c1d38#32, 0x4e1c1d59#32, 0x4c9f2024#32, 0x4e1c1d9a#32, 0x4e1c1d7b#32,
  0x4c9fa030#32, 0x4e1c1dbc#32, 0x4e1c1ddd#32, 0xb4001362#32, 0x2a0503e6#32, 0xf100085f#32,
  0x54000a29#32, 0xd1000c42#32, 0x11000d08#32, 0x14000003#32, 0xd503201f#32, 0xd503201f#32,
  0x4e284858#32, 0x4e286b18#32, 0x4e284859#32, 0x4e286b39#32, 0x4e28485a#32, 0x4e286b5a#32,
  0x4cdf78e2#32, 0x710008c6#32, 0x4e284878#32, 0x4e286b18#32, 0x4e284879#32, 0x4e286b39#32,
  0x4e28487a#32, 0x4e286b5a#32, 0x4cdf78e3#32, 0x54fffe2c#32, 0x4e284858#32, 0x4e286b09#32,
  0x4e284859#32, 0x4e286b2a#32, 0x4cdf6004#32, 0x4ea01c18#32, 0x4e28485a#32, 0x4e286b5a#32,
  0x4cdf78e2#32, 0x4ea01c19#32, 0x4e284869#32, 0x4e286929#32, 0x4e28486a#32, 0x4e28694a#32,
  0x4e28487a#32, 0x4e286b4b#32, 0x4cdf78e3#32, 0x4ea01c1a#32, 0x11000509#32, 0x4e284849#32,
  0x4e286929#32, 0x4e28484a#32, 0x4e28694a#32, 0x1100090a#32, 0x4e28484b#32, 0x4e28696b#32,
  0x4cdf78e2#32, 0x11000d08#32, 0x4e284869#32, 0x4e286929#32, 0x4e28486a#32, 0x4e28694a#32,
  0x5ac00929#32, 0x4e28486b#32, 0x4e28696b#32, 0x4cdf78e3#32, 0x4e1c1d38#32, 0xaa0303e7#32,
  0x5ac0094a#32, 0x4e284849#32, 0x4e286929#32, 0x4e28484a#32, 0x4e28694a#32, 0x4e1c1d59#32,
  0x5ac0090c#32, 0x4e28484b#32, 0x4e28696b#32, 0x4e1c1d9a#32, 0x4e284869#32, 0x4e28486a#32,
  0x4e28486b#32, 0xce012484#32, 0x4cdf78e2#32, 0xce0128a5#32, 0x2a0503e6#32, 0xce012cc6#32,
  0x4cdf78e3#32, 0x4c9f6024#32, 0xb4000902#32, 0xf100045f#32, 0x54000580#32, 0x4e284858#32,
  0x4e286b18#32, 0x4e284859#32, 0x4e286b39#32, 0x4cdf78e2#32, 0x710008c6#32, 0x4e284878#32,
  0x4e286b18#32, 0x4e284879#32, 0x4e286b39#32, 0x4cdf78e3#32, 0x54fffeac#32, 0x4e284858#32,
  0x4e286b18#32, 0x4e284859#32, 0x4e286b39#32, 0x4cdf78e2#32, 0x4e284878#32, 0x4e286b18#32,
  0x4e284879#32, 0x4e286b39#32, 0x4cdf78e3#32, 0x4cdfa004#32, 0x4e284858#32, 0x4e286b18#32,
  0x4e284859#32, 0x4e286b39#32, 0x4cdf78e2#32, 0x4e284878#32, 0x4e286b18#32, 0x4e284879#32,
  0x4e286b39#32, 0x4cdf78e3#32, 0x4e284858#32, 0x4e286b18#32, 0x4e284859#32, 0x4e286b39#32,
  0x4e284878#32, 0x4e284879#32, 0xce016084#32, 0xce0164a5#32, 0x4c9fa024#32, 0x1400001b#32,
  0x4e284858#32, 0x4e286b18#32, 0x4cdf78e2#32, 0x710008c6#32, 0x4e284878#32, 0x4e286b18#32,
  0x4cdf78e3#32, 0x54ffff2c#32, 0x4e284858#32, 0x4e286b18#32, 0x4cdf78e2#32, 0x4e284878#32,
  0x4e286b18#32, 0x4cdf78e3#32, 0x4c407004#32, 0x4e284858#32, 0x4e286b18#32, 0x4cdf78e2#32,
  0x4e284878#32, 0x4e286b18#32, 0x4cdf78e3#32, 0x4e284858#32, 0x4e286b18#32, 0x4e284878#32,
  0xce016084#32, 0x4c9f7024#32, 0x6d4127e8#32, 0x6d422fea#32, 0x6d4337ec#32, 0x6d443fee#32,
  0xf84507fd#32, 0xd65f03c0#32]

theorem s_aes_v8_ctr32_encrypt_blocks_unroll12_eor3 : Slice 0x1480 w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3 := by unfold Slice w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3; decide +kernel

end AesGcmCtFw
end

section
/-! # `aes_v8_ctr32_encrypt_blocks_unroll12_eor3` is constant-time at a call -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtAes.Ctr32U12

open AesGcmCtFw
open Arm64 Arm64.Obj AesGcmDebianCt Leakage
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost)
open AesGcmCtAes.Ctr (KeySchedOk keySched_of)

theorem nr0 : (opensslDebianAesGcmCtText.relocs.all fun r => decide (r.off < 5248 ∨ 5248 + 2624 ≤ r.off)) = true := by
  unfold opensslDebianAesGcmCtText; decide +kernel

theorem fx {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (h1 : off = F + 4 * i) (h2 : off % 4 = 0)
    (hr : (Nat.ble 5248 off && Nat.blt off 7872) = true) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
  exact fetch_slice hP hCL S i off hw ⟨h1, h2, by omega⟩
    (relocAt_none_of_range nr0 (by omega) (by omega)) hd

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

theorem sl0 : Slice 5248 words0 := by
  unfold Slice words0; decide +kernel

theorem f0 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5248) = some (Arm64.Instr.hint 0x22#7) :=
  fx hP hCL sl0 0 5248 (w := 0xd503245f#32) rfl rfl rfl rfl (by decide +kernel)

theorem f4 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5252) = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64)) :=
  fx hP hCL sl0 1 5252 (w := 0xa9bb7bfd#32) rfl rfl rfl rfl (by decide +kernel)

theorem f8 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5256) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fx hP hCL sl0 2 5256 (w := 0x6d0127e8#32) rfl rfl rfl rfl (by decide +kernel)

theorem f12 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5260) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fx hP hCL sl0 3 5260 (w := 0x6d022fea#32) rfl rfl rfl rfl (by decide +kernel)

theorem f16 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5264) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) :=
  fx hP hCL sl0 4 5264 (w := 0x6d0337ec#32) rfl rfl rfl rfl (by decide +kernel)

theorem f20 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5268) = some (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64)) :=
  fx hP hCL sl0 5 5268 (w := 0x6d043fee#32) rfl rfl rfl rfl (by decide +kernel)

theorem f24 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5272) = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) :=
  fx hP hCL sl0 6 5272 (w := 0x910003fd#32) rfl rfl rfl rfl (by decide +kernel)

theorem f28 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5276) = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000f0#64)) :=
  fx hP hCL sl0 7 5276 (w := 0xb940f065#32) rfl rfl rfl rfl (by decide +kernel)

open AesGcmDebianCt (KsOk roundsOf)
open AesGcmCtAes.Ctr (KeySchedOk keySched_of)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmCtAes.Ctr (KeySchedOk keySched_of)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmCtAes.Ctr (KeySchedOk keySched_of)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmCtAes.Ctr (KeySchedOk keySched_of)
open AesGcmDebianCt (KsOk roundsOf)
open AesGcmCtAes.Ctr (KeySchedOk keySched_of)

theorem checks_0 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 0) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 0).take 41) = true := by
  decide +kernel

theorem checks_1 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 41) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 41).take 41) = true := by
  decide +kernel

theorem checks_2 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 82) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 82).take 41) = true := by
  decide +kernel

theorem checks_3 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 123) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 123).take 41) = true := by
  decide +kernel

theorem checks_4 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 164) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 164).take 41) = true := by
  decide +kernel

theorem checks_5 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 205) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 205).take 41) = true := by
  decide +kernel

theorem checks_6 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 246) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 246).take 41) = true := by
  decide +kernel

theorem checks_7 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 287) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 287).take 41) = true := by
  decide +kernel

theorem checks_8 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 328) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 328).take 41) = true := by
  decide +kernel

theorem checks_9 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 369) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 369).take 41) = true := by
  decide +kernel

theorem checks_10 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 410) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 410).take 41) = true := by
  decide +kernel

theorem checks_11 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 451) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 451).take 41) = true := by
  decide +kernel

theorem checks_12 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 492) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 492).take 41) = true := by
  decide +kernel

theorem checks_13 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 533) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 533).take 41) = true := by
  decide +kernel

theorem checks_14 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 574) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 574).take 41) = true := by
  decide +kernel

theorem checks_15 : checkL (tblC 0x1480 Reg.cs) (0x1480 + 4 * 615) ((w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.drop 615).take 41) = true := by
  decide +kernel

theorem relocs_ok : (opensslDebianAesGcmCtText.relocs.all fun r =>
    decide (r.off < 0x1480 ∨ 0x1480 + 4 * w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.length ≤ r.off)) = true := by
  decide +kernel

theorem checks_ok (k : Nat) (hk : k < 656) (hw : k < w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.length) (q : Pt)
    (hq : (tblC 0x1480 Reg.cs) (0x1480 + 4 * k) = some q) :
    ∃ i, (w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3[k]?).bind decode = some i ∧ okAt (tblC 0x1480 Reg.cs) (0x1480 + 4 * k) i q = true := by
  by_cases h0 : k < 41
  · exact chunk_nodes checks_0 (by omega) (by omega) hw q hq
  by_cases h1 : k < 82
  · exact chunk_nodes checks_1 (by omega) (by omega) hw q hq
  by_cases h2 : k < 123
  · exact chunk_nodes checks_2 (by omega) (by omega) hw q hq
  by_cases h3 : k < 164
  · exact chunk_nodes checks_3 (by omega) (by omega) hw q hq
  by_cases h4 : k < 205
  · exact chunk_nodes checks_4 (by omega) (by omega) hw q hq
  by_cases h5 : k < 246
  · exact chunk_nodes checks_5 (by omega) (by omega) hw q hq
  by_cases h6 : k < 287
  · exact chunk_nodes checks_6 (by omega) (by omega) hw q hq
  by_cases h7 : k < 328
  · exact chunk_nodes checks_7 (by omega) (by omega) hw q hq
  by_cases h8 : k < 369
  · exact chunk_nodes checks_8 (by omega) (by omega) hw q hq
  by_cases h9 : k < 410
  · exact chunk_nodes checks_9 (by omega) (by omega) hw q hq
  by_cases h10 : k < 451
  · exact chunk_nodes checks_10 (by omega) (by omega) hw q hq
  by_cases h11 : k < 492
  · exact chunk_nodes checks_11 (by omega) (by omega) hw q hq
  by_cases h12 : k < 533
  · exact chunk_nodes checks_12 (by omega) (by omega) hw q hq
  by_cases h13 : k < 574
  · exact chunk_nodes checks_13 (by omega) (by omega) hw q hq
  by_cases h14 : k < 615
  · exact chunk_nodes checks_14 (by omega) (by omega) hw q hq
  exact chunk_nodes checks_15 (by omega) (by omega) hw q hq

theorem node_all {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    ∀ off q, (tblC 0x1480 Reg.cs) off = some q → Node pl ex (tblC 0x1480 Reg.cs) off q := by
  have wl : w_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.length = 656 := by decide +kernel
  have len : Reg.cs.length = 21 := by decide +kernel
  refine nodesC hP s_aes_v8_ctr32_encrypt_blocks_unroll12_eor3 (by rw [wl]; decide) (tblC 0x1480 Reg.cs) (fun off q h => ?_) relocs_ok
    (fun k hk q hq => checks_ok k (by omega) hk q hq)
  obtain ⟨g1, g2, g3⟩ := sub_tblC h
  refine ⟨g1, g2, ?_⟩
  rw [wl]
  rw [len] at g3
  by_contra c
  have big : 656 ≤ (off - 0x1480) / 4 := by omega
  have : tblC 0x1480 Reg.cs off = none := by
    have e : (off - 0x1480) / 4 / 32 = 20 := by omega
    unfold tblC
    split
    · rw [e]
      have c20 : Reg.cs[20]? = some Reg.c20 := rfl
      have l20 : Reg.c20.length = 16 := by decide +kernel
      simp only [c20]
      rw [List.getElem?_eq_none (by omega)]
      rfl
    · rfl
  rw [this] at h
  cases h

theorem read32_ks {m : Memory} {a : BitVec 64} {ks : List (BitVec 8)} {N : Nat}
    (h : Readable m a ks) (hl : ks.length = 244) (hn : ks.drop 240 = leBytes 4 (BitVec.ofNat 32 N)) :
    m.read32 (a + 240#64) = BitVec.ofNat 32 N := by
  refine AesGcmPort.eq_of_bytes fun j hj => ?_
  rw [AesGcmPort.read32_byte _ _ _ (by omega),
    show (240#64 : BitVec 64) = BitVec.ofNat 64 240 from rfl, add_add_ofNat, read8_of h _ (by omega)]
  have e := congrArg (fun l : List (BitVec 8) => l[j]?) hn
  simp only [List.getElem?_drop] at e
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp [leBytes]; omega)] at e
  rw [Option.some.inj e]
  simp [leBytes, AesGcmPort.byte]

/-- The key's address, the stack pointer and a frame beside the memory `G`. -/
structure J (c s : State) (G : SepProp) (sp : BitVec 64) : Prop where
  x3 : s.regs.regs 3#5 = c.regs.regs 3#5
  sp : s.sp = sp
  mem : ∃ fr : List (BitVec 8), fr.length = 192 ∧ s.mem ⊨ ((c.sp - 192#64) ↦ₛ fr) ∗ G

theorem two_writes {m : Memory} {F : BitVec 64} {G : SepProp}
    (h : ∃ fr : List (BitVec 8), fr.length = 192 ∧ m ⊨ (F ↦ₛ fr) ∗ G) (off : Nat)
    (ho : off + 16 ≤ 192) (a b : BitVec 64) (A B : BitVec 64) (hA : A = F + BitVec.ofNat 64 off)
    (hB : B = F + BitVec.ofNat 64 (off + 8)) :
    ∃ fr : List (BitVec 8), fr.length = 192 ∧ (m.write64 A a).write64 B b ⊨ (F ↦ₛ fr) ∗ G := by
  obtain ⟨fr, hl, hm⟩ := h
  subst hA hB
  have w1 := sat_write64' hm off (by omega) a
  have l1 : (splice fr off (unpack64 a)).length = 192 := by
    rw [splice_length _ _ _ (by simp; omega), hl]
  have w2 := sat_write64' w1.2 (off + 8) (by omega) b
  exact ⟨_, by rw [splice_length _ _ _ (by simp; omega), l1], w2.2⟩

theorem j_push {pl : Placement} {ex : String → Option (State → State)} {c s n : State}
    {G : SepProp} (j : J c s G c.sp) (hs : s.status = .Running)
    (e : n = execInstWithSvc (evalSvc (P pl ex).svc)
      (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffb0#64)) s)
    (hn : n.status = .Running) : J c n G (c.sp - 80#64) := by
  have g := gEff_of (i := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffb0#64))
    rfl (evalSvc (P pl ex).svc) s (e ▸ hn)
  rw [g] at e
  have es : s.sp + 0xffffffffffffffb0#64 = c.sp - 80#64 := by
    rw [j.sp, BitVec.sub_eq_add_neg]; rfl
  have ea : c.sp - 80#64 = c.sp - 192#64 + BitVec.ofNat 64 112 := by
    rw [show (192#64 : BitVec 64) = 80#64 + BitVec.ofNat 64 112 from rfl]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
    congr 1
  have f : gEff (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffb0#64)) s =
      (((s.setMem ((s.mem.write64 (s.sp + 0xffffffffffffffb0#64) (s.readReg64 (.gpr 29#5))).write64
        (s.sp + 0xffffffffffffffb0#64 + 8#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp
        (s.sp + 0xffffffffffffffb0#64)).advancePC) := by
    generalize (0xffffffffffffffb0#64 : BitVec 64) = off
    rfl
  rw [f] at e
  generalize (0xffffffffffffffb0#64 : BitVec 64) = off at e es
  subst e
  refine ⟨?_, ?_, ?_⟩
  · exact j.x3
  · exact es
  · exact two_writes j.mem 112 (by omega) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5))
      (s.sp + off) (s.sp + off + 8#64) (es.trans ea) (by rw [es, ea, BitVec.add_assoc]; rfl)

theorem j_stpd {pl : Placement} {ex : String → Option (State → State)} {c s n : State}
    {G : SepProp} (j : J c s G (c.sp - 80#64)) (hs : s.status = .Running) (a b : BitVec 5)
    (off : BitVec 64) (k : Nat) (hk : k + 16 ≤ 192) (hoff : off = BitVec.ofNat 64 k - 112#64)
    (hal : (c.sp - 80#64 &&& 0b1111#64) = 0#64)
    (e : n = execInstWithSvc (evalSvc (P pl ex).svc) (.stpSimd .D64 a b (.Offset .sp off)) s)
    (hn : n.status = .Running) : J c n G (c.sp - 80#64) := by
  have ok := good_of_running (i := .stpSimd .D64 a b (.Offset .sp off)) rfl
    (evalSvc (P pl ex).svc) s hs (e ▸ hn)
  rw [(good_stp _ _ _ _ (evalSvc (P pl ex).svc) s ok).1] at e
  have es : s.sp + off = c.sp - 192#64 + BitVec.ofNat 64 k := by
    rw [j.sp, hoff, show (192#64 : BitVec 64) = 80#64 + 112#64 from rfl]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  subst e
  refine ⟨j.x3, j.sp, ?_⟩
  exact two_writes j.mem k hk ((s.readVReg128 a).truncate 64) ((s.readVReg128 b).truncate 64)
    (s.sp + off) (s.sp + off + 8#64) es (by rw [es, BitVec.add_assoc, BitVec.ofNat_add])

/-- The eight instructions before the annotated region put the round count into `w5`. -/
theorem eight {pl : Placement} {ex : String → Option (State → State)}
    (c s1 s2 s3 s4 s5 s6 s7 s8 : State) (g : Ctr32Ghost) (F : SepProp) (hrun : c.status = .Running)
    (hal : (c.sp &&& 0b1111#64) = 0#64)
    (hm : c.mem ⊨ ctr32Pre 192 pl g c ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F)
    (e1 : s1 = execInstWithSvc (evalSvc (P pl ex).svc) (.hint 0x22#7) c)
    (e2 : s2 = execInstWithSvc (evalSvc (P pl ex).svc)
      (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffb0#64)) s1)
    (e3 : s3 = execInstWithSvc (evalSvc (P pl ex).svc)
      (.stpSimd .D64 0x08#5 0x09#5 (.Offset .sp 0x10#64)) s2)
    (e4 : s4 = execInstWithSvc (evalSvc (P pl ex).svc)
      (.stpSimd .D64 0x0a#5 0x0b#5 (.Offset .sp 0x20#64)) s3)
    (e5 : s5 = execInstWithSvc (evalSvc (P pl ex).svc)
      (.stpSimd .D64 0x0c#5 0x0d#5 (.Offset .sp 0x30#64)) s4)
    (e6 : s6 = execInstWithSvc (evalSvc (P pl ex).svc)
      (.stpSimd .D64 0x0e#5 0x0f#5 (.Offset .sp 0x40#64)) s5)
    (e7 : s7 = execInstWithSvc (evalSvc (P pl ex).svc)
      (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) s6)
    (e8 : s8 = execInstWithSvc (evalSvc (P pl ex).svc)
      (.ldr .W32 .W32 false (.gpr 5#5) (.Offset (.gpr 3#5) 240#64)) s7)
    (r1 : s1.status = .Running) (r2 : s2.status = .Running) (r3 : s3.status = .Running)
    (r4 : s4.status = .Running) (r5 : s5.status = .Running) (r6 : s6.status = .Running)
    (r7 : s7.status = .Running) (r8 : s8.status = .Running) :
    s8.regs.regs 5#5 = (BitVec.ofNat 32 (roundsOf g.2.2.2.1)).zeroExtend 64 := by
  obtain ⟨io, roK, roV, ks, x, o, ivb⟩ := g
  simp only [ctr32Pre] at hm
  have hm' : c.mem ⊨ ⌜KsOk ks ∧ 1 ≤ (c.readReg64 .x2).toNat ∧
        x.length = 16 * (c.readReg64 .x2).toNat ∧ x.length ≤ 2 ^ 36 ∧ o.length = x.length ∧
        ivb.length = 16⌝ ∗
      (memRegion (c.sp - 192#64) 192 ∗ (bytesIn roK (c.readReg64 .x3) ks ∗
        ioPre io (c.readReg64 .x0) (c.readReg64 .x1) x o ∗ bytesIn roV (c.readReg64 .x4) ivb ∗
        opensslDebianAesGcmCtLib.dataInit pl ∗ F)) :=
    Satisfies.of_eq hm (by
      rw [show stackFrame c 192 = memRegion (c.sp - 192#64) 192 from rfl]
      simp only [sepConj_assoc]
      congr 1
      ac_rfl)
  obtain ⟨⟨hks, -⟩, hm2⟩ := sat_pure_sep.mp hm'
  have r3' : c.readReg64 .x3 = c.regs.regs 3#5 := readGpr_eq c 3#5 (by decide)
  rw [r3'] at hm2
  have fo : ∃ fr : List (BitVec 8), fr.length = 192 ∧ c.mem ⊨ ((c.sp - 192#64) ↦ₛ fr) ∗
      (bytesIn roK (c.regs.regs 3#5) ks ∗ ioPre io (c.readReg64 .x0) (c.readReg64 .x1) x o ∗
        bytesIn roV (c.readReg64 .x4) ivb ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F) := by
    have h' := sat_sep_mono hm2 (memRegion_entails_bytes (c.sp - 192#64) 192 (by decide))
    rw [sepExists_sepConj] at h'
    obtain ⟨bs, hb⟩ := sat_sepExists.mp h'
    rw [sepConj_assoc] at hb
    exact ⟨bs, (sat_pure_sep.mp hb).1, (sat_pure_sep.mp hb).2⟩
  have h1 : s1 = c.advancePC := by rw [e1]; rfl
  have j1 : J c s1 (bytesIn roK (c.regs.regs 3#5) ks ∗
      ioPre io (c.readReg64 .x0) (c.readReg64 .x1) x o ∗ bytesIn roV (c.readReg64 .x4) ivb ∗
      opensslDebianAesGcmCtLib.dataInit pl ∗ F) c.sp := by
    rw [h1]; exact ⟨rfl, rfl, fo⟩
  have j2 := j_push j1 r1 e2 r2
  have al80 : (c.sp - 80#64 &&& 0b1111#64) = 0#64 := al16_sub c.sp 80 rfl (by decide) hal
  have j3 := j_stpd j2 r2 _ _ _ 128 (by omega) (by decide) al80 e3 r3
  have j4 := j_stpd j3 r3 _ _ _ 144 (by omega) (by decide) al80 e4 r4
  have j5 := j_stpd j4 r4 _ _ _ 160 (by omega) (by decide) al80 e5 r5
  have j6 := j_stpd j5 r5 _ _ _ 176 (by omega) (by decide) al80 e6 r6
  obtain ⟨v29, h7⟩ : ∃ v, s7 = (s6.writeReg64 (.gpr 29#5) v).advancePC := ⟨_, by rw [e7]; rfl⟩
  have x37 : s7.regs.regs 3#5 = c.regs.regs 3#5 := by
    rw [h7]
    refine Eq.trans ?_ j6.x3
    exact (writeReg64_fr s6 (.gpr 29#5) v29).2.2 3#5 (by decide)
  have m7 : s7.mem = s6.mem := by rw [h7]; exact (writeReg64_fr s6 (.gpr 29#5) v29).1
  obtain ⟨fr, -, hf⟩ := j6.mem
  have rks : Readable s7.mem (c.regs.regs 3#5) ks := by
    rw [m7]
    exact readable_of_bytesIn (ro := roK) (F := ((c.sp - 192#64) ↦ₛ fr) ∗
      ioPre io (c.readReg64 .x0) (c.readReg64 .x1) x o ∗ bytesIn roV (c.readReg64 .x4) ivb ∗
      opensslDebianAesGcmCtLib.dataInit pl ∗ F) (Satisfies.of_eq hf (by ac_rfl))
  have hv : s7.mem.read32 (c.regs.regs 3#5 + 240#64) = BitVec.ofNat 32 (roundsOf ks) :=
    read32_ks rks hks.1 (keySched_of hks).2.2.2
  have g8 := gEff_of (i := .ldr .W32 .W32 false (.gpr 5#5) (.Offset (.gpr 3#5) 240#64)) rfl
    (evalSvc (P pl ex).svc) s7 (e8 ▸ r8)
  rw [e8, g8]
  have ea : (evalAddrMode s7 (.Offset (.gpr 3#5) 240#64)).1 = c.regs.regs 3#5 + 240#64 := by
    show s7.readReg64 (.gpr 3#5) + 240#64 = _
    rw [readGpr_eq s7 3#5 (by decide), x37]
  show (State.writeReg _ .W32 (.gpr 5#5) (s7.mem.readSized .W32 false
    (evalAddrMode s7 (.Offset (.gpr 3#5) 240#64)).1)).regs.regs 5#5 = _
  rw [ea]
  have rs : s7.mem.readSized .W32 false (c.regs.regs 3#5 + 240#64) =
      (s7.mem.read32 (c.regs.regs 3#5 + 240#64)).zeroExtend 64 := rfl
  rw [rs, hv]
  have wr : ∀ (s : State) (v : BitVec 64), (s.writeReg .W32 (.gpr 5#5) v).regs.regs 5#5 =
      (v.truncate 32).zeroExtend 64 := fun s v => by
    show (s.regs.write 5#5 _).regs 5#5 = _
    exact upd_same s.regs.regs 5#5 _
  rw [wr]
  rcases hks.2 with k | k | k <;> rw [k] <;> decide

/-- What one run gives back at its return. -/
def Out1 (pl : Placement) (g : Ctr32Ghost) (c : State) (F : SepProp) (f : State) : Prop :=
  Returned c f ∧ CallingConventionPreserved c f ∧ ctr32Ret 192 pl g c F f

/-- One run, from the published walk. -/
theorem one {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    (c : State) (g : Ctr32Ghost) (F : SepProp)
    (hpc : c.pc = pl.base + BitVec.ofNat 64 5248)
    (hrun : c.status = .Running) (hal : (c.sp &&& 0b1111#64) = 0#64)
    (hc : (P pl ex).CodeLoaded c.mem)
    (hm : c.mem ⊨ ctr32Pre 192 pl g c ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F) :
    Run (P pl ex) (Out1 pl g c F) c := by
  have fa : opensslDebianAesGcmCtLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" =
      pl.base + BitVec.ofNat 64 5248 :=
    fnAddr_of (by unfold opensslDebianAesGcmCtText; decide +kernel)
  exact AesGcmDebianCt.reaches_ret_aes_v8_ctr32_encrypt_blocks_unroll12_eor3 pl ex hE g F c
    (hpc.trans fa.symm) hrun hal hc hm (Run (P pl ex) (Out1 pl g c F))
    (fun _ r h1 h2 a b d => Run.ret (r := r) h1 h2 ⟨a, b, d⟩)
    (fun s i h1 h2 n k => Run.step h1 h2 (by
      cases i <;> first | rfl | exact absurd rfl (n _)) k)

theorem ct : ctPublicCallOk "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" 5 (ctr32Pre 192) ctr32Pub
    (ctr32Post 192) := by
  refine publicCallOk_intro 5248 (by unfold AesGcmDebianCt.lib opensslDebianAesGcmCtLib; decide +kernel)
    (by unfold opensslDebianAesGcmCtText; decide +kernel) (fun pl ex hE => ?_)
  intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hpub hp₁ hp₂ hk
  have hP : opensslDebianAesGcmCtLib.Placeable pl := hE.1
  have r1 := one hE c₁ x₁ F₁ he.pc₁ he.run₁ he.al he.code₁ hp₁
  have r2 := one hE c₂ x₂ F₂ he.pc₂ he.run₂ (he.sp ▸ he.al) he.code₂ hp₂
  have ag : AgP ⟨31, false⟩ c₁ c₂ := agP_args (n := 5) (by decide) he.sp ha
  refine lock1 (i := .hint 0x22#7) hc r1 r2 (fun m hm => by rw [he.pc₁]; exact f0 hP hm) he.code₁ he.code₂
    (he.pc₁.trans he.pc₂.symm) rfl rfl ag (fun s1a s1b n1 m1 g1 => ?_)
  have p1a : s1a.pc = pl.base + BitVec.ofNat 64 5252 := by rw [n1.pc, he.pc₁, pc4]
  have p1b : s1b.pc = pl.base + BitVec.ofNat 64 5252 := by rw [m1.pc, he.pc₂, pc4]
  refine lock1 hc n1.walk m1.walk (fun m hm => by rw [p1a]; exact f4 hP hm) n1.code m1.code
    (p1a.trans p1b.symm) rfl rfl g1 (fun s2a s2b n2 m2 g2 => ?_)
  have p2a : s2a.pc = pl.base + BitVec.ofNat 64 5256 := by rw [n2.pc, p1a, pc4]
  have p2b : s2b.pc = pl.base + BitVec.ofNat 64 5256 := by rw [m2.pc, p1b, pc4]
  refine lock1 hc n2.walk m2.walk (fun m hm => by rw [p2a]; exact f8 hP hm) n2.code m2.code
    (p2a.trans p2b.symm) rfl rfl g2 (fun s3a s3b n3 m3 g3 => ?_)
  have p3a : s3a.pc = pl.base + BitVec.ofNat 64 5260 := by rw [n3.pc, p2a, pc4]
  have p3b : s3b.pc = pl.base + BitVec.ofNat 64 5260 := by rw [m3.pc, p2b, pc4]
  refine lock1 hc n3.walk m3.walk (fun m hm => by rw [p3a]; exact f12 hP hm) n3.code m3.code
    (p3a.trans p3b.symm) rfl rfl g3 (fun s4a s4b n4 m4 g4 => ?_)
  have p4a : s4a.pc = pl.base + BitVec.ofNat 64 5264 := by rw [n4.pc, p3a, pc4]
  have p4b : s4b.pc = pl.base + BitVec.ofNat 64 5264 := by rw [m4.pc, p3b, pc4]
  refine lock1 hc n4.walk m4.walk (fun m hm => by rw [p4a]; exact f16 hP hm) n4.code m4.code
    (p4a.trans p4b.symm) rfl rfl g4 (fun s5a s5b n5 m5 g5 => ?_)
  have p5a : s5a.pc = pl.base + BitVec.ofNat 64 5268 := by rw [n5.pc, p4a, pc4]
  have p5b : s5b.pc = pl.base + BitVec.ofNat 64 5268 := by rw [m5.pc, p4b, pc4]
  refine lock1 hc n5.walk m5.walk (fun m hm => by rw [p5a]; exact f20 hP hm) n5.code m5.code
    (p5a.trans p5b.symm) rfl rfl g5 (fun s6a s6b n6 m6 g6 => ?_)
  have p6a : s6a.pc = pl.base + BitVec.ofNat 64 5272 := by rw [n6.pc, p5a, pc4]
  have p6b : s6b.pc = pl.base + BitVec.ofNat 64 5272 := by rw [m6.pc, p5b, pc4]
  refine lock1 hc n6.walk m6.walk (fun m hm => by rw [p6a]; exact f24 hP hm) n6.code m6.code
    (p6a.trans p6b.symm) rfl rfl g6 (fun s7a s7b n7 m7 g7 => ?_)
  have p7a : s7a.pc = pl.base + BitVec.ofNat 64 5276 := by rw [n7.pc, p6a, pc4]
  have p7b : s7b.pc = pl.base + BitVec.ofNat 64 5276 := by rw [m7.pc, p6b, pc4]
  refine lock1 hc n7.walk m7.walk (fun m hm => by rw [p7a]; exact f28 hP hm) n7.code m7.code
    (p7a.trans p7b.symm) rfl rfl g7 (fun s8a s8b n8 m8 g8 => ?_)
  have p8a : s8a.pc = pl.base + BitVec.ofNat 64 5280 := by rw [n8.pc, p7a, pc4]
  have p8b : s8b.pc = pl.base + BitVec.ofNat 64 5280 := by rw [m8.pc, p7b, pc4]
  have v1 := eight c₁ s1a s2a s3a s4a s5a s6a s7a s8a x₁ F₁ he.run₁ he.al hp₁
    n1.eq n2.eq n3.eq n4.eq n5.eq n6.eq n7.eq n8.eq
    n1.run n2.run n3.run n4.run n5.run n6.run n7.run n8.run
  have v2 := eight c₂ s1b s2b s3b s4b s5b s6b s7b s8b x₂ F₂ he.run₂ (he.sp ▸ he.al) hp₂
    m1.eq m2.eq m3.eq m4.eq m5.eq m6.eq m7.eq m8.eq
    m1.run m2.run m3.run m4.run m5.run m6.run m7.run m8.run
  have er : roundsOf x₁.2.2.2.1 = roundsOf x₂.2.2.2.1 := hpub.2.2.2
  have g9 := agP_add g8 5#5 (by rw [v1, v2, er])
  have t5 : tblC 0x1480 Reg.cs 5280 = some ⟨63, false⟩ := by decide +kernel
  have into : ∀ q : Pt, sub (tblC 0x1480 Reg.cs) 5280 q = true → AgP q s8a s8b →
      AgP ⟨63, false⟩ s8a s8b := fun q hs g => by
    obtain ⟨r, hr, f⟩ := sub_ag hs
    exact (Option.some.inj (hr.symm.trans t5)) ▸ f _ _ g
  have g10 : AgP ⟨63, false⟩ s8a s8b := by
    refine into _ ?_ g9
    decide +kernel
  refine lock hc (node_all hP) (fun f₁ f₂ q1 q2 l1 l2 => ?_) s8a n8.walk s8b m8.walk 5280 _ t5 p8a p8b
    g10 n8.code m8.code
  exact hk f₁ f₂ (ret_of_walk q1.1 q1.2.1 l1) (ret_of_walk q2.1 q2.2.1 l2) ⟨q1.2.2, q2.2.2⟩

end AesGcmCtAes.Ctr32U12
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" 5 (ctr32Pre 192) ctr32Pub
      (ctr32Post 192) :=
  AesGcmCtAes.Ctr32U12.ct
