-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_finish
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T03:14:24.221769+00:00
-- url     : https://prove2.me/submissions/a791f817-0bfe-4f67-8503-1d0d23f5876a

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Theorems.hex_e9.hex_e0.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_memcmp
import Theorems.hex_35.hex_ed.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_ghash_v8
import Theorems.hex_35.hex_56.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_gmult_v8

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

theorem text_externs : opensslDebianAesGcmCtText.externs =
    ["AES_set_encrypt_key", "CRYPTO_clear_free", "CRYPTO_malloc", "memcpy", "memset"] := by unfold opensslDebianAesGcmCtText; rfl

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
theorem memsetOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    MemsetOk ex := h.2.2.2.2.1
theorem linkOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    Link.PlacedLib.LinkOk opensslDebianAesGcmCtLib pl ex := h.2.2.2.2.2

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

/-- The stub lookup returns the hook of `e` when hooks agree at equal addresses. -/
theorem findSome_stub {pl : Placement} {ex : String → Option (State → State)} {fns : List String}
    (hag : Link.HooksAgree fns pl.ρ ex) (e : String) (he : e ∈ fns) :
    ∀ L : List String, (∀ x ∈ L, x ∈ fns) →
      (L.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (pl.ρ e - pl.base).toNat then ex n else none) =
      if L.any (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) then ex e else none
  | [], _ => by simp
  | a :: L, hL => by
    have ih := findSome_stub hag e he L (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.findSome?_cons, List.any_cons]
    by_cases hc : (pl.ρ a - pl.base).toNat = (pl.ρ e - pl.base).toNat
    · have hρ : pl.ρ a = pl.ρ e := by
        have := BitVec.eq_of_toNat_eq hc
        simpa using this
      have hx : ex a = ex e := hag a (hL a (by simp)) e he hρ
      simp only [hc, beq_self_eq_true, if_true, Bool.true_or, hx]
      cases h : ex e with
      | none => simp only [ih]; split <;> simp [h]
      | some f => rfl
    · have hc' : ((pl.ρ a - pl.base).toNat == (pl.ρ e - pl.base).toNat) = false := by
        simpa using hc
      simp only [hc', Bool.false_eq_true, if_false, Bool.false_or, ih]

theorem externFns_eq : Link.PlacedLib.externFns opensslDebianAesGcmCtLib =
    opensslDebianAesGcmCtText.externs := by
  unfold Link.PlacedLib.externFns
  rw [lib_text, text_externs]
  unfold opensslDebianAesGcmCtLib opensslDebianAesGcmCtData
  decide

/-- Under `LinkOk`, the hook found at an external function's address is its own. -/
theorem hook_extern {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk opensslDebianAesGcmCtLib pl ex) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) :
    (P pl ex).externAt? (pl.ρ e) = ex e := by
  have h := findSome_stub hL.1 e (externFns_eq ▸ he) opensslDebianAesGcmCtText.externs
    (fun x hx => externFns_eq ▸ hx)
  have hany : opensslDebianAesGcmCtText.externs.any
      (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) = true := by
    rw [List.any_eq_true]; exact ⟨e, he, by simp⟩
  rw [hany, if_pos rfl] at h
  rw [prog_externAt, h]
  cases ex e with
  | some f => rfl
  | none =>
    rw [Option.none_or, findSome_none]; intro x _; exact ite_self _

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

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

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

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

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

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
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

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

/-! ## Page arithmetic -/

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

/-! ## The patched words decode -/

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

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 67272 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmCtPlacedCode from text_code, code_length] at this
  exact this

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hw (by decide)]; rfl

/-- `b sym` (`jump26`), a tail call. -/
theorem fetch_b {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .jump26)
    (hb : T.b2bNext? r = none) (hw : T.wordAt off = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inr hk) hb hw (by decide)]; rfl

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

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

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

/-- `EOR Vd.16B, Vn.16B, Vm.16B`. -/
theorem ex_veor (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 k 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n ^^^ v k)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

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

/-! ## Stores and loads of single cells -/

theorem cell_read {m : Memory} {a v : BitVec 64} {P F : SepProp} (hs : m ⊨ P)
    (e : P = (a ↦₆₄ v) ∗ F) : m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  subst e; exact sat64_read hs

/-! ## Words inside readable bytes -/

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

theorem fetch_none_of_extern {p : Program} {m : Memory} {pc : BitVec 64} {f : State → State}
    (h : p.externAt? pc = some f) : p.fetchMem m pc = none := by
  unfold Program.fetchMem; simp [h]

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

theorem step_hook_eq {p : Program} {s s' : State} {f : State → State}
    (he : p.externAt? s.pc = some f) (hk : s.mem.KeepsFrozen (f s).mem)
    (hy : (f s).symtab = s.symtab) (hs : Step p s s') : s' = f s := by
  cases hs with
  | exec _ h_fetch => rw [fetch_none_of_extern he] at h_fetch; cases h_fetch
  | halt_unmapped _ _ h_ext => rw [he] at h_ext; cases h_ext
  | externHook _ h_ext => rw [he] at h_ext; cases h_ext; rfl
  | extern_fault _ h_ext h_nkeep => rw [he] at h_ext; cases h_ext; exact absurd ⟨hk, hy⟩ h_nkeep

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

theorem stepObs_hook_eq {p : Program} {ar : String → Nat} {s₁ s₂ : State} {f : State → State}
    (hpc : s₁.pc = s₂.pc) (he : p.externAt? s₁.pc = some f)
    (hargs : ∀ n, args (ar n) s₁ = args (ar n) s₂) : stepObs p ar s₁ = stepObs p ar s₂ := by
  have he2 : p.externAt? s₂.pc = some f := hpc ▸ he
  unfold stepObs
  rw [← hpc]
  cases hn : hookName? p s₁.pc with
  | some n => simp only [hargs n]
  | none => simp only [fetch_none_of_extern he, fetch_none_of_extern (m := s₂.mem) he]

/-- `args k` reads `x0 … x(k-1)`; equal argument registers below `K` and arities at most `K`
give equal revealed arguments. -/
theorem args_eq_of {ar : String → Nat} {K : Nat} (hK : ∀ n, ar n ≤ K) {s₁ s₂ : State}
    (h : ∀ i < K, s₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = s₂.readReg64 (.gpr (BitVec.ofNat 5 i))) :
    ∀ n, args (ar n) s₁ = args (ar n) s₂ := by
  intro n
  unfold args
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact h i (by have := hK n; omega)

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

/-- Both runs enter the hooked function `f` at the same `pc` with the same revealed arguments;
the hook keeps frozen memory and the symbol table in both. -/
theorem oe_hook (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {f : State → State}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (he : p.externAt? s₁.pc = some f)
    (hargs : ∀ n, args (ar n) s₁ = args (ar n) s₂)
    (hk1 : s₁.mem.KeepsFrozen (f s₁).mem) (hy1 : (f s₁).symtab = s₁.symtab)
    (hk2 : s₂.mem.KeepsFrozen (f s₂).mem) (hy2 : (f s₂).symtab = s₂.symtab)
    (h : ObsEquiv p ar stop₁ stop₂ (f s₁) (f s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have he2 : p.externAt? s₂.pc = some f := hpc ▸ he
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := stepObs_hook_eq hpc he hargs
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_hook_eq he hk1 hy1 hs]
    exact ⟨_, Step.externHook hr2 he2 hk2 hy2, h.1⟩
  · intro s₂' hs
    rw [step_hook_eq he2 hk2 hy2 hs]
    exact ⟨_, Step.externHook hr1 he hk1 hy1, h.2⟩

/-- A hook meeting a contract: both runs satisfy its precondition (with their own frames); the
continuation gets both outcomes. -/
theorem oe_hookOk {α : Type} {spec : Spec α} (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State}
    {f : State → State} (hok : HookOk f spec)
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (ha1 : s₁.spAligned = true) (ha2 : s₂.spAligned = true)
    (he : p.externAt? s₁.pc = some f)
    (hargs : ∀ n, args (ar n) s₁ = args (ar n) s₂)
    (x₁ x₂ : α) (R₁ R₂ : SepProp)
    (hpre1 : s₁.mem ⊨ spec.pre x₁ s₁ ∗ R₁) (hpre2 : s₂.mem ⊨ spec.pre x₂ s₂ ∗ R₂)
    (h : SubroutineOutcome spec x₁ R₁ s₁ (f s₁) → SubroutineOutcome spec x₂ R₂ s₂ (f s₂) →
      ObsEquiv p ar stop₁ stop₂ (f s₁) (f s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  obtain ⟨hk1, hy1, ho1⟩ := hok x₁ R₁ s₁ hr1 hpre1 ha1
  obtain ⟨hk2, hy2, ho2⟩ := hok x₂ R₂ s₂ hr2 hpre2 ha2
  exact oe_hook hc hpc hsp hr1 hr2 he hargs hk1 hy1 hk2 hy2 (h ho1 ho2)

theorem oe_congr {s₁ s₂ t₁ t₂ : State} (e1 : s₁ = t₁) (e2 : s₂ = t₂)
    (h : ObsEquiv p ar stop₁ stop₂ t₁ t₂) : ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  subst e1 e2; exact h

end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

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

/-- A published contract, as `CallCT` at the function's offset in the text block. -/
theorem call_of {α : Type} {name : String} {n : Nat} {pre : Placement → α → State → SepProp}
    {Pub : α → α → Prop} {Post : Placement → CallPost α} (h : ctCallOk name n pre Pub Post)
    (off : Nat) (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex) :
    CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl) := by
  have := h.2 pl ex hE
  rwa [show lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off from fnAddr_of hsym] at this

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

/-- Both runs execute instruction `i` at the same `pc`, revealing the same values. -/
theorem rstep (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {pc sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hf1 : (P pl ex).fetchMem m1 pc = some i) (hf2 : (P pl ex).fetchMem m2 pc = some i)
    (hl : leakedValues i (mkS s1 pc r1 sp ps1 m1 v1) = leakedValues i (mkS s2 pc r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s1 pc r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s2 pc r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ (mkS s1 pc r1 sp ps1 m1 v1) (mkS s2 pc r2 sp ps2 m2 v2) :=
  oe_exec (i := i) hc rfl rfl h1 h2 hf1 hf2 hl h

/-- `rstepS` for a store: the continuation also gets the code still loaded in both memories. -/
theorem rstepC (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL1 : (P pl ex).CodeLoaded m1)
    (hCL2 : (P pl ex).CodeLoaded m2)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[k]? = some w) (hoff : off = F + 4 * k ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)).mem →
      (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2)).mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  have f1 := fetch_slice hP hCL1 S k off hw hoff hr hd
  have f2 := fetch_slice hP hCL2 S k off hw hoff hr hd
  refine rstep hc h1 h2 f1 f2 hl (h ?_ ?_)
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s1 _ r1 sp ps1 m1 v1) h1 f1)
      (Steps.refl _)) hCL1
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s2 _ r2 sp ps2 m2 v2) h2 f2)
      (Steps.refl _)) hCL2

/-! ## Hooked external functions -/

/-- Both runs are at the stub of the external function `e`, with equal `sp` and equal `x0`–`x2`
(all a hook reveals: `arity` is at most 3), each meeting the precondition of a contract the hook
satisfies. The continuation gets the hook and both outcomes. -/
theorem oe_extern {α : Type} {spec : Spec α} (hE : EnvOk pl ex) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) (hs : HookSat ex e spec)
    (hc : StopCompat stop₁ stop₂) {c1 c2 : State}
    (pc1 : c1.pc = pl.ρ e) (pc2 : c2.pc = pl.ρ e)
    (run1 : c1.status = .Running) (run2 : c2.status = .Running) (sp : c1.sp = c2.sp)
    (al1 : c1.spAligned = true) (al2 : c2.spAligned = true) (args : ArgsEq 3 c1 c2)
    (x1 x2 : α) (R1 R2 : SepProp)
    (pre1 : c1.mem ⊨ spec.pre x1 c1 ∗ R1) (pre2 : c2.mem ⊨ spec.pre x2 c2 ∗ R2)
    (k : ∀ f : State → State, ex e = some f →
      SubroutineOutcome spec x1 R1 c1 (f c1) → SubroutineOutcome spec x2 R2 c2 (f c2) →
      ObsEquiv (P pl ex) arity stop₁ stop₂ (f c1) (f c2)) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ c1 c2 := by
  obtain ⟨f, hf, hok⟩ := hs
  have hext : (P pl ex).externAt? c1.pc = some f := by
    rw [pc1, hook_extern (linkOk hE) e he, hf]
  refine oe_hookOk hc hok (pc1.trans pc2.symm) sp run1 run2 al1 al2 hext ?_ x1 x2 R1 R2 pre1 pre2
    (k f hf)
  refine args_eq_of (K := 3) (fun n => ?_) (fun i hi => ?_)
  · unfold arity; split <;> [omega; split <;> omega]
  · have h31 : BitVec.ofNat 5 i ≠ 31#5 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [readGpr_eq c1 _ h31, readGpr_eq c2 _ h31]
    exact args _ (by simp only [BitVec.toNat_ofNat]; omega)

end step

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

/-- `m'` permits every access that `m` permits. -/
def Mono (m m' : Memory) : Prop :=
  ∀ a n, (m.canRead a n = true → m'.canRead a n = true) ∧
    (m.canWrite a n = true → m'.canWrite a n = true)

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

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
/-! # Shared lemmas of the `gcm128.c` constant-time proofs (`init`, `setiv`, `aad`, `finish`, `tag`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.A

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- Three argument registers. -/
theorem argsEq3 {c₁ c₂ : State} (h0 : c₁.regs.regs 0#5 = c₂.regs.regs 0#5)
    (h1 : c₁.regs.regs 1#5 = c₂.regs.regs 1#5) (h2 : c₁.regs.regs 2#5 = c₂.regs.regs 2#5) :
    ArgsEq 3 c₁ c₂ := by
  intro k hk
  have : k = 0#5 ∨ k = 1#5 ∨ k = 2#5 := by
    have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 := by omega
    rcases this with h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
  rcases this with rfl | rfl | rfl <;> assumption

/-- What a hook with an ordinary-return contract leaves: the machine is back at `x30` with the same
stack pointer, `x19`–`x29` kept, the code loaded and the postcondition in memory. -/
theorem extern_ret {pl : Placement} {ex : String → Option (State → State)} {α : Type}
    {spec : Spec α} {x : α} {R : SepProp} {c : State} {f : State → State} {e : String}
    (hs : HookSat ex e spec) (hf : ex e = some f)
    (hat : (P pl ex).externAt? c.pc = some f)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x k s s', spec.onExit x k s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    (hrun : c.status = .Running) (hpre : c.mem ⊨ spec.pre x c ∗ R) (hal : c.spAligned = true)
    (hCL : (P pl ex).CodeLoaded c.mem)
    (hout : SubroutineOutcome spec x R c (f c)) :
    (f c).pc = c.regs.regs 30#5 ∧ (f c).sp = c.sp ∧ (f c).status = .Running ∧
    (P pl ex).CodeLoaded (f c).mem ∧
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → (f c).regs.regs k = c.regs.regs k) ∧
    ((f c).mem ⊨ spec.post x c (f c) ∗ R) := by
  obtain ⟨g, hg, hok⟩ := hs
  rw [hf] at hg
  cases hg
  obtain ⟨hkf, hsym, _⟩ := hok x R c hrun hpre hal
  have hst : Steps (P pl ex) c (f c) :=
    Steps.step (Step.externHook hrun hat hkf hsym) (Steps.refl _)
  have hC := codeLoaded_steps hst hCL
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hp⟩ | ⟨code, _, hx⟩ | ⟨_, ho⟩
  rotate_left
  · rw [hpan] at hp; exact (sat_false hp).elim
  · rw [hexit] at hx; exact (sat_false hx).elim
  · rw [hoom] at ho; exact (sat_false ho).elim
  refine ⟨?_, hspf, hrunf, hC, ?_, hpost⟩
  · rw [hpcf]; rfl
  · intro k h1 h2
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, _⟩ := hcs
    have g : ∀ i : BitVec 5, i ≠ 31#5 → (f c).readReg64 (.gpr i) = c.readReg64 (.gpr i) →
        (f c).regs.regs i = c.regs.regs i := by
      intro i hi h
      rwa [readGpr_eq _ i hi, readGpr_eq _ i hi] at h
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    have : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨
        j = 28 ∨ j = 29 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [g _ (by decide) c19, g _ (by decide) c20, g _ (by decide) c21, g _ (by decide) c22,
      g _ (by decide) c23, g _ (by decide) c24, g _ (by decide) c25, g _ (by decide) c26,
      g _ (by decide) c27, g _ (by decide) c28, g _ (by decide) c29]

/-! ## Instructions and memory (ported from mission B) -/

theorem read32_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) :
    (m.read32 (a + BitVec.ofNat 64 off)).toNat = uAt 4 bs off := by
  have e : ∀ j < 4, (bs.getD (off + j) 0).toNat =
      (m.read32 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read32_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read32 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

/-! ## Carving a slice out of owned bytes -/

/-! ## Extra instructions -/

variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbzW (nz : Bool) (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 nz (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (decide ((r t).truncate 32 = 0#32) != nz) = true then pc + off else pc + 4#64)
        r sp ps m v := by
  have e : (BitVec.setWidth 64 (BitVec.setWidth 32 (r t)) = 0#64) ↔ (r t).truncate 32 = 0#32 := by
    simp only [← BitVec.toNat_inj, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  by_cases h : (r t).truncate 32 = 0#32 <;> cases nz <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, e, h]

theorem ex_movn32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVN (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((~~~(imm.zeroExtend 64)).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_mov32 (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hk]

theorem ex_add_imm32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + imm.zeroExtend 32).zeroExtend 64)) sp ps m v := by
  have e : ∀ x y : BitVec 32, (AddWithCarry32 x y false).1 = x + y := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_setWidth]
    omega
  have e2 : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, e, hd, hn]
  try rw [← e2]; rfl

theorem ex_add_uxtw (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .UXTW 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + ((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, extendVal, awc_false_fst, hd,
    hn, hk]

end exec

/-! ## One instruction in both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-- The instruction at text offset `off` of a slice, in both runs: its two evaluations are given as
equations to abstract states. The continuation gets the code still loaded. -/
theorem st (hc : StopCompat stop₁ stop₂) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (off : Nat) {w : BitVec 32} {ins : Instr} {s1 s2 t1 t2 : State}
    {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128}
    (hw : W[(off - F) / 4]? = some w) (hoff : F ≤ off ∧ (off - F) % 4 = 0 ∧ off % 4 = 0 ∧
      off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (h1 : s1.status = .Running)
    (h2 : s2.status = .Running) (hC1 : (P pl ex).CodeLoaded m1) (hC2 : (P pl ex).CodeLoaded m2)
    (e1 : execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) = t1)
    (e2 : execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) = t2)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : (P pl ex).CodeLoaded t1.mem → (P pl ex).CodeLoaded t2.mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂ t1 t2) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  subst e1 e2
  exact rstepC hc h1 h2 hP hC1 hC2 S ((off - F) / 4) off w ins hw
    ⟨by omega, hoff.2.2.1, hoff.2.2.2⟩ hr hd hl h

end step


/-! ## `GCM128_CONTEXT` field by field -/

/-- The fields of a context: the words the code loads are words. -/
structure CV where
  Y : List (BitVec 8)
  EKi : List (BitVec 8)
  EK0 : List (BitVec 8)
  L : BitVec 64
  M : BitVec 64
  X : List (BitVec 8)
  H : List (BitVec 8)
  HT : List (BitVec 8)
  HR : List (BitVec 8)
  gi : List (BitVec 8)
  gh : BitVec 64
  gm : BitVec 64
  mres : List (BitVec 8)
  ares : List (BitVec 8)
  blk : BitVec 64
  key : BitVec 64
  Xn : List (BitVec 8)

structure CV.WF (v : CV) : Prop where
  Y : v.Y.length = 16
  EKi : v.EKi.length = 16
  EK0 : v.EK0.length = 16
  X : v.X.length = 16
  H : v.H.length = 16
  HT : v.HT.length = 192
  HR : v.HR.length = 64
  gi : v.gi.length = 8
  mres : v.mres.length = 4
  ares : v.ares.length = 4
  Xn : v.Xn.length = 48

def CV.list (v : CV) : List (BitVec 8) :=
  v.Y ++ (v.EKi ++ (v.EK0 ++ (unpack64 v.L ++ (unpack64 v.M ++ (v.X ++ (v.H ++ (v.HT ++
  (v.HR ++ (v.gi ++ (unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++ (v.ares ++
  (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn)))))))))))))))

def CV.mem (v : CV) (c : BitVec 64) : SepProp :=
  (c ↦ₛ v.Y) ∗ ((c + 16#64) ↦ₛ v.EKi) ∗ ((c + 32#64) ↦ₛ v.EK0) ∗ ((c + 48#64) ↦₆₄ v.L) ∗
  ((c + 56#64) ↦₆₄ v.M) ∗ ((c + 64#64) ↦ₛ v.X) ∗ ((c + 80#64) ↦ₛ v.H) ∗
  ((c + 96#64) ↦ₛ v.HT) ∗ ((c + 288#64) ↦ₛ v.HR) ∗ ((c + 352#64) ↦ₛ v.gi) ∗
  ((c + 360#64) ↦₆₄ v.gh) ∗ ((c + 368#64) ↦₆₄ v.gm) ∗ ((c + 376#64) ↦ₛ v.mres) ∗
  ((c + 380#64) ↦ₛ v.ares) ∗ ((c + 384#64) ↦₆₄ v.blk) ∗ ((c + 392#64) ↦₆₄ v.key) ∗
  ((c + 400#64) ↦ₛ v.Xn)

theorem CV.length {v : CV} (h : v.WF) : v.list.length = 448 := by
  simp only [CV.list, List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT,
    h.HR, h.gi, h.mres, h.ares, h.Xn]

theorem CV.mem_eq {v : CV} (h : v.WF) (c : BitVec 64) : (c ↦ₛ v.list) = v.mem c := by
  have a : ∀ (x y : Nat), c + BitVec.ofNat 64 x + BitVec.ofNat 64 y = c + BitVec.ofNat 64 (x + y) :=
    fun x y => add_add_ofNat c x y
  simp only [CV.list, CV.mem, pointsToBytes_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H,
    h.HT, h.HR, h.gi, h.mres, h.ares, pointsTo64_eq_bytes, a, Nat.reduceAdd]

theorem chunk (l : List (BitVec 8)) (k n : Nat) (h : l.length = n) (hk : k ≤ n) :
    ∃ a b : List (BitVec 8), l = a ++ b ∧ a.length = k ∧ b.length = n - k :=
  ⟨l.take k, l.drop k, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩

theorem CV.split (cb : List (BitVec 8)) (h : cb.length = 448) :
    ∃ v : CV, v.WF ∧ cb = v.list := by
  obtain ⟨Y, c1, rfl, hY, h1⟩ := chunk cb 16 448 h (by omega)
  obtain ⟨EKi, c2, rfl, hEKi, h2⟩ := chunk c1 16 _ h1 (by omega)
  obtain ⟨EK0, c3, rfl, hEK0, h3⟩ := chunk c2 16 _ h2 (by omega)
  obtain ⟨L, c4, rfl, hL, h4⟩ := chunk c3 8 _ h3 (by omega)
  obtain ⟨M, c5, rfl, hM, h5⟩ := chunk c4 8 _ h4 (by omega)
  obtain ⟨X, c6, rfl, hX, h6⟩ := chunk c5 16 _ h5 (by omega)
  obtain ⟨H, c7, rfl, hH, h7⟩ := chunk c6 16 _ h6 (by omega)
  obtain ⟨HT, c8, rfl, hHT, h8⟩ := chunk c7 192 _ h7 (by omega)
  obtain ⟨HR, c9, rfl, hHR, h9⟩ := chunk c8 64 _ h8 (by omega)
  obtain ⟨gi, c10, rfl, hgi, h10⟩ := chunk c9 8 _ h9 (by omega)
  obtain ⟨gh, c11, rfl, hgh, h11⟩ := chunk c10 8 _ h10 (by omega)
  obtain ⟨gm, c12, rfl, hgm, h12⟩ := chunk c11 8 _ h11 (by omega)
  obtain ⟨mres, c13, rfl, hmres, h13⟩ := chunk c12 4 _ h12 (by omega)
  obtain ⟨ares, c14, rfl, hares, h14⟩ := chunk c13 4 _ h13 (by omega)
  obtain ⟨blk, c15, rfl, hblk, h15⟩ := chunk c14 8 _ h14 (by omega)
  obtain ⟨key, Xn, rfl, hkey, h16⟩ := chunk c15 8 _ h15 (by omega)
  obtain ⟨wL, rfl⟩ := bytes8_word L hL
  obtain ⟨wM, rfl⟩ := bytes8_word M hM
  obtain ⟨wgh, rfl⟩ := bytes8_word gh hgh
  obtain ⟨wgm, rfl⟩ := bytes8_word gm hgm
  obtain ⟨wblk, rfl⟩ := bytes8_word blk hblk
  obtain ⟨wkey, rfl⟩ := bytes8_word key hkey
  exact ⟨⟨Y, EKi, EK0, wL, wM, X, H, HT, HR, gi, wgh, wgm, mres, ares, wblk, wkey, Xn⟩,
    ⟨hY, hEKi, hEK0, hX, hH, hHT, hHR, hgi, hmres, hares, by simpa using h16⟩, rfl⟩

theorem uAt_mid (n off : Nat) (pre w post : List (BitVec 8)) (h : pre.length = off)
    (hw : w.length = n) : uAt n (pre ++ (w ++ post)) off = uAt n w 0 := by
  refine uAt_congr n _ _ _ _ ?_
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
    show off + k - pre.length = 0 + k by omega]

theorem CV.at360 {v : CV} (h : v.WF) : uAt 8 v.list 360 = v.gh.toNat := by
  have := uAt_mid 8 360 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi) (unpack64 v.gh) (unpack64 v.gm ++ (v.mres ++ (v.ares ++
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn))))) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at368 {v : CV} (h : v.WF) : uAt 8 v.list 368 = v.gm.toNat := by
  have := uAt_mid 8 368 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh) (unpack64 v.gm) (v.mres ++ (v.ares ++
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn)))) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at376 {v : CV} (h : v.WF) : uAt 4 v.list 376 = uAt 4 v.mres 0 := by
  have := uAt_mid 4 376 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm) v.mres (v.ares ++
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn))) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi]) h.mres
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at380 {v : CV} (h : v.WF) : uAt 4 v.list 380 = uAt 4 v.ares 0 := by
  have := uAt_mid 4 380 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm ++ v.mres) v.ares
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn)) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi, h.mres]) h.ares
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at384 {v : CV} (h : v.WF) : uAt 8 v.list 384 = v.blk.toNat := by
  have := uAt_mid 8 384 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm ++ v.mres ++ v.ares) (unpack64 v.blk)
    (unpack64 v.key ++ v.Xn) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi, h.mres, h.ares]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at392 {v : CV} (h : v.WF) : uAt 8 v.list 392 = v.key.toNat := by
  have := uAt_mid 8 392 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm ++ v.mres ++ v.ares ++ unpack64 v.blk)
    (unpack64 v.key) v.Xn (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi, h.mres, h.ares]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

/-- The fields of a context that meets `CtxOk`. -/
structure CV.Ok (v : CV) (pl : Placement) (kp : BitVec 64) : Prop where
  wf : v.WF
  gh : v.gh = lib.fnAddr pl "gcm_ghash_v8"
  gm : v.gm = lib.fnAddr pl "gcm_gmult_v8"
  blk : v.blk = lib.fnAddr pl "aes_v8_encrypt"
  key : v.key = kp
  mres : uAt 4 v.mres 0 < 48
  ares : uAt 4 v.ares 0 < 16

theorem CV.Ok.ctx {v : CV} {pl : Placement} {kp : BitVec 64} (h : v.Ok pl kp) :
    CtxOk pl kp v.list :=
  ⟨CV.length h.wf, by rw [CV.at360 h.wf, h.gh], by rw [CV.at368 h.wf, h.gm],
    by rw [CV.at384 h.wf, h.blk], by rw [CV.at392 h.wf, h.key],
    by rw [CV.at376 h.wf]; exact h.mres, by rw [CV.at380 h.wf]; exact h.ares⟩

theorem CV.of_ctx {pl : Placement} {kp : BitVec 64} {cb : List (BitVec 8)} (h : CtxOk pl kp cb) :
    ∃ v : CV, v.Ok pl kp ∧ cb = v.list := by
  obtain ⟨v, hv, rfl⟩ := CV.split cb h.1
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := h
  rw [CV.at360 hv] at h1
  rw [CV.at368 hv] at h2
  rw [CV.at384 hv] at h3
  rw [CV.at392 hv] at h4
  rw [CV.at376 hv] at h5
  rw [CV.at380 hv] at h6
  exact ⟨v, ⟨hv, BitVec.eq_of_toNat_eq h1, BitVec.eq_of_toNat_eq h2, BitVec.eq_of_toNat_eq h3,
    BitVec.eq_of_toNat_eq h4, h5, h6⟩, rfl⟩

theorem CV.pub_eq {v : CV} (h : v.WF) : ctxPubBytes v.list =
    (unpack64 v.L ++ unpack64 v.M) ++ (unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++ (v.ares ++
      (unpack64 v.blk ++ unpack64 v.key))))) := by
  have e1 : v.list = (v.Y ++ v.EKi ++ v.EK0) ++ ((unpack64 v.L ++ unpack64 v.M) ++
      ((v.X ++ v.H ++ v.HT ++ v.HR ++ v.gi) ++ ((unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++
      (v.ares ++ (unpack64 v.blk ++ unpack64 v.key))))) ++ v.Xn))) := by
    simp only [CV.list, List.append_assoc]
  have e2 : v.list = (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
      v.HT ++ v.HR ++ v.gi) ++ ((unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++
      (v.ares ++ (unpack64 v.blk ++ unpack64 v.key))))) ++ v.Xn) := by
    simp only [CV.list, List.append_assoc]
  unfold ctxPubBytes
  congr 1
  · rw [e1, List.drop_left' (by simp only [List.length_append, h.Y, h.EKi, h.EK0]),
      List.take_left' (by simp only [List.length_append, unpack64_length])]
  · rw [e2, List.drop_left' (by
        simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
          h.gi]),
      List.take_left' (by
        simp only [List.length_append, unpack64_length, h.mres, h.ares])]

/-- Equal public bytes: equal public fields. -/
theorem CV.pub_inj {v w : CV} (h : v.WF) (k : w.WF)
    (e : ctxPubBytes v.list = ctxPubBytes w.list) :
    v.L = w.L ∧ v.M = w.M ∧ v.gh = w.gh ∧ v.gm = w.gm ∧ v.mres = w.mres ∧ v.ares = w.ares ∧
      v.blk = w.blk ∧ v.key = w.key := by
  rw [CV.pub_eq h, CV.pub_eq k] at e
  have inj : ∀ x y : BitVec 64, unpack64 x = unpack64 y → x = y := fun x y h => by
    have := congrArg (fun l => uAt 8 l 0) h
    simp only [uAt_unpack] at this
    exact BitVec.eq_of_toNat_eq this
  obtain ⟨a, e⟩ := List.append_inj e (by simp only [List.length_append, unpack64_length])
  obtain ⟨a1, a2⟩ := List.append_inj a (by simp only [unpack64_length])
  obtain ⟨b1, e⟩ := List.append_inj e (by simp only [unpack64_length])
  obtain ⟨b2, e⟩ := List.append_inj e (by simp only [unpack64_length])
  obtain ⟨b3, e⟩ := List.append_inj e (by rw [h.mres, k.mres])
  obtain ⟨b4, e⟩ := List.append_inj e (by rw [h.ares, k.ares])
  obtain ⟨b5, b6⟩ := List.append_inj e (by simp only [unpack64_length])
  exact ⟨inj _ _ a1, inj _ _ a2, inj _ _ b1, inj _ _ b2, b3, b4, inj _ _ b5, inj _ _ b6⟩

theorem CV.pub_of {v w : CV} (h : v.WF) (k : w.WF) (e : v.L = w.L ∧ v.M = w.M ∧ v.gh = w.gh ∧
    v.gm = w.gm ∧ v.mres = w.mres ∧ v.ares = w.ares ∧ v.blk = w.blk ∧ v.key = w.key) :
    ctxPubBytes v.list = ctxPubBytes w.list := by
  rw [CV.pub_eq h, CV.pub_eq k]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

end AesGcmCtGcm.A
end

section
/-! `CRYPTO_gcm128_finish`: text offsets `0xf72c`–`0xf8a4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_CRYPTO_gcm128_finish : List (BitVec 32) := [0xd503233f#32, 0xa9bb7bfd#32, 0x910003fd#32, 0xa90153f3#32, 0xaa0003f3#32, 0xa9025bf5#32,
  0xaa0103f6#32, 0xa90363f7#32, 0xaa0203f7#32, 0xa9046bf9#32, 0xa9435015#32, 0xb9417802#32,
  0xd37df2b5#32, 0xd37df294#32, 0x35000562#32, 0xb9417c00#32, 0x35000420#32, 0x91064279#32,
  0x9101827a#32, 0x91010278#32, 0xd2800203#32, 0xd2800004#32, 0x8b040320#32, 0xaa1903e2#32,
  0xdac00eb5#32, 0xf8246b35#32, 0xaa1a03e1#32, 0xdac00e94#32, 0xf9000414#32, 0xaa1803e0#32,
  0xf940b664#32, 0xd63f0080#32, 0x3dc00a7f#32, 0xf10002df#32, 0x3dc0127e#32, 0xfa501ae2#32,
  0x6e3e1ffe#32, 0x3d80127e#32, 0x54000548#32, 0xa94153f3#32, 0xaa1703e2#32, 0xa9446bf9#32,
  0xaa1603e1#32, 0xaa1803e0#32, 0xa9425bf5#32, 0xa94363f7#32, 0xa8c57bfd#32, 0xd50323bf#32,
  0x14000000#32, 0xf940ba62#32, 0x9101827a#32, 0x91010278#32, 0xaa1a03e1#32, 0xaa1803e0#32,
  0x91064279#32, 0xd63f0040#32, 0x17ffffdc#32, 0x11003c44#32, 0x91064019#32, 0x121c6c98#32,
  0x8b224320#32, 0x52800001#32, 0x4b020302#32, 0x94000000#32, 0x7100c31f#32, 0x540000c0#32,
  0x11004303#32, 0x2a1803e4#32, 0x9101827a#32, 0x91010278#32, 0x17ffffd0#32, 0xf940b664#32,
  0x9101827a#32, 0x91010278#32, 0xaa1a03e1#32, 0xaa1803e0#32, 0xaa1903e2#32, 0xd2800603#32,
  0xd63f0080#32, 0x17ffffc5#32, 0xa94153f3#32, 0x12800000#32, 0xa9425bf5#32, 0xa94363f7#32,
  0xa9446bf9#32, 0xa8c57bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32,
  0xd2800004#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32]

theorem s_CRYPTO_gcm128_finish : Slice 0xf72c w_CRYPTO_gcm128_finish := by unfold Slice w_CRYPTO_gcm128_finish; decide +kernel

end AesGcmCtFw
end

section
/-! # `CRYPTO_gcm128_finish`: the memory of one run -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Finish

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Further instructions (ported from mission B) -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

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

theorem ex_str_regx (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + r k) (r t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

theorem ex_ccmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 5) (nzcv : BitVec 4) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) imm nzcv .NE)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds .NE ps then (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2
          else PState.ofBits4 nzcv) m v := by
  cases h : ConditionHolds .NE ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_and32i (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn,
    BitVec.setWidth_and]

theorem awc32_sub (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

theorem ex_sub32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 - (r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, awc32_sub, hd, hn, hk]

end exec

/-! ## The data of the runs -/

structure G where
  pl : Placement
  ex : String → Option (State → State)
  stop1 : State → Prop
  stop2 : State → Prop
  c : BitVec 64
  tp : BitVec 64
  len : BitVec 64
  sp : BitVec 64
  n : Nat
  kp : BitVec 64
  roK : Bool
  ro : Bool

structure Q where
  c0 : State
  v : CV
  t : List (BitVec 8)
  ks : List (BitVec 8)
  F : SepProp

abbrev G.T (g : G) : BitVec 64 := g.sp - 80#64
abbrev Q.r0 (q : Q) : BitVec 5 → BitVec 64 := q.c0.regs.regs

/-- The tag bytes, owned when the code compares them. -/
def Tg (g : G) (q : Q) : SepProp :=
  if g.tp ≠ 0 ∧ g.len.toNat ≤ 16 then bytesIn g.ro g.tp q.t else emp

def Slots (g : G) (q : Q) : SepProp :=
  (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
  ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
  ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗
  ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
  ((g.T + 72#64) ↦₆₄ q.r0 26#5)

def Rest (g : G) (q : Q) : SepProp :=
  Slots g q ∗ stackFrameAt g.T 4096 ∗ bytesIn g.roK g.kp q.ks ∗ Tg g q ∗ q.F

def Mem (g : G) (q : Q) (m : Memory) (w : CV) : Prop :=
  m ⊨ w.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q

/-- The function changes `Xi` and `Xn` only. -/
structure Wv (q : Q) (w : CV) : Prop where
  wf : w.WF
  L : w.L = q.v.L
  M : w.M = q.v.M
  gh : w.gh = q.v.gh
  gm : w.gm = q.v.gm
  mres : w.mres = q.v.mres
  ares : w.ares = q.v.ares
  blk : w.blk = q.v.blk
  key : w.key = q.v.key

theorem Wv.setX {q : Q} {w : CV} (W : Wv q w) (x : List (BitVec 8)) (hx : x.length = 16) :
    Wv q { w with X := x } :=
  ⟨⟨W.wf.Y, W.wf.EKi, W.wf.EK0, hx, W.wf.H, W.wf.HT, W.wf.HR, W.wf.gi, W.wf.mres, W.wf.ares,
    W.wf.Xn⟩, W.L, W.M, W.gh, W.gm, W.mres, W.ares, W.blk, W.key⟩

theorem Wv.setXn {q : Q} {w : CV} (W : Wv q w) (x : List (BitVec 8)) (hx : x.length = 48) :
    Wv q { w with Xn := x } :=
  ⟨⟨W.wf.Y, W.wf.EKi, W.wf.EK0, W.wf.X, W.wf.H, W.wf.HT, W.wf.HR, W.wf.gi, W.wf.mres,
    W.wf.ares, hx⟩, W.L, W.M, W.gh, W.gm, W.mres, W.ares, W.blk, W.key⟩

structure HQ (g : G) (q : Q) : Prop where
  ok : q.v.Ok g.pl g.kp
  ks : KsOk q.ks
  tlen : g.tp ≠ 0 ∧ g.len.toNat ≤ 16 → q.t.length = g.len.toNat
  n : uAt 4 q.v.mres 0 = g.n
  sp : q.c0.sp = g.sp
  x0 : q.c0.regs.regs 0#5 = g.c
  x1 : q.c0.regs.regs 1#5 = g.tp
  x2 : q.c0.regs.regs 2#5 = g.len

def Fin (g : G) (q1 q2 : Q) : Prop :=
  ∀ (f1 f2 : State) (cb1 cb2 : List (BitVec 8)),
    Ret g.pl g.ex q1.c0 f1 → Ret g.pl g.ex q2.c0 f2 →
    CtxOk g.pl g.kp cb1 → CtxOk g.pl g.kp cb2 → ctxPubBytes cb1 = ctxPubBytes cb2 →
    Returns g.pl (gcmCtx g.pl g.c (g.kp, cb1, g.roK, q1.ks) ∗ Tg g q1 ∗
      stackFrame q1.c0 4176) q1.F f1 →
    Returns g.pl (gcmCtx g.pl g.c (g.kp, cb2, g.roK, q2.ks) ∗ Tg g q2 ∗
      stackFrame q2.c0 4176) q2.F f2 →
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2 f1 f2

structure Hyp (g : G) (q1 q2 : Q) : Prop where
  env : EnvOk g.pl g.ex
  stop : StopCompat g.stop1 g.stop2
  h1 : HQ g q1
  h2 : HQ g q2
  al : g.sp &&& 0b1111#64 = 0#64
  lr : q1.r0 30#5 = q2.r0 30#5
  pub : q1.v.L = q2.v.L ∧ q1.v.M = q2.v.M ∧ q1.v.mres = q2.v.mres ∧ q1.v.ares = q2.v.ares
  fin : Fin g q1 q2

theorem Hyp.Tal {g : G} {q1 q2 : Q} (h : Hyp g q1 q2) : g.T &&& 0b1111#64 = 0#64 :=
  al16_sub _ 80 (by decide) (by decide) h.al

/-- One instruction of the function, in both runs. -/
theorem ga {g : G} {q1 q2 : Q} (H : Hyp g q1 q2) (off : Nat) {ins : Instr} {s1 s2 t1 t2 : State}
    {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hC1 : (P g.pl g.ex).CodeLoaded m1) (hC2 : (P g.pl g.ex).CodeLoaded m2)
    (e1 : execInstWithSvc (evalSvc (P g.pl g.ex).svc) ins
      (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) = t1)
    (e2 : execInstWithSvc (evalSvc (P g.pl g.ex).svc) ins
      (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) = t2)
    (hl : leakedValues ins (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : (P g.pl g.ex).CodeLoaded t1.mem → (P g.pl g.ex).CodeLoaded t2.mem →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2 t1 t2)
    (hd : (w_CRYPTO_gcm128_finish[(off - 0xf72c) / 4]?).bind decode = some ins := by rfl)
    (hoff : 0xf72c ≤ off ∧ (off - 0xf72c) % 4 = 0 ∧ off % 4 = 0 ∧ off + 4 ≤ 67272 := by decide)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none := by decide +kernel) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  obtain ⟨w, hw, hd⟩ := Option.bind_eq_some_iff.mp hd
  exact st H.stop s_CRYPTO_gcm128_finish off hw hoff hr hd (placeable H.env) h1 h2 hC1 hC2 e1 e2
    hl h

/-! ## Memory accesses -/

section mem
variable {g : G} {q : Q} {m : Memory} {w : CV}

theorem cell (h : Mem g q m w) (a v : BitVec 64) (R : SepProp)
    (e : (w.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q) = ((a ↦₆₄ v) ∗ R)) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true :=
  cell_read h e

theorem rd_len (h : Mem g q m w) :
    (m.read64 (g.c + 48#64) = w.L ∧ m.canRead (g.c + 48#64) 8 = true) ∧
    (m.read64 (g.c + 56#64) = w.M ∧ m.canRead (g.c + 56#64) 8 = true) := by
  have a := cell h (g.c + 48#64) w.L ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
    ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
    ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
    ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
    ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
    ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗
    lib.dataInit g.pl ∗ Rest g q) (by unfold CV.mem; simp only [sepConj_assoc]; ac_rfl)
  have b := cell h (g.c + 56#64) w.M ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
    ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
    ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
    ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
    ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
    ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗
    lib.dataInit g.pl ∗ Rest g q) (by unfold CV.mem; simp only [sepConj_assoc]; ac_rfl)
  exact ⟨⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩⟩

theorem rd_fns (h : Mem g q m w) :
    (m.read64 (g.c + 360#64) = w.gh ∧ m.canRead (g.c + 360#64) 8 = true) ∧
    (m.read64 (g.c + 368#64) = w.gm ∧ m.canRead (g.c + 368#64) 8 = true) := by
  have a := cell h (g.c + 360#64) w.gh ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
    ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
    ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
    ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
    ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
    ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗
    lib.dataInit g.pl ∗ Rest g q) (by unfold CV.mem; simp only [sepConj_assoc]; ac_rfl)
  have b := cell h (g.c + 368#64) w.gm ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
    ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
    ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
    ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
    ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
    ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗
    lib.dataInit g.pl ∗ Rest g q) (by unfold CV.mem; simp only [sepConj_assoc]; ac_rfl)
  exact ⟨⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩⟩

/-- `mres` and `ares`. -/
theorem rd_res (h : Mem g q m w) (hm : w.mres.length = 4) (ha : w.ares.length = 4) :
    (m.canRead (g.c + 376#64) 4 = true ∧ (m.read32 (g.c + 376#64)).toNat = uAt 4 w.mres 0) ∧
    (m.canRead (g.c + 380#64) 4 = true ∧ (m.read32 (g.c + 380#64)).toNat = uAt 4 w.ares 0) := by
  unfold Mem CV.mem at h
  simp only [sepConj_assoc] at h
  have a : m ⊨ ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
      ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
      ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
      ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
      ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
      ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗
      lib.dataInit g.pl ∗ Rest g q) := Satisfies.of_eq h (by ac_rfl)
  have b : m ⊨ ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
      ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
      ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
      ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
      ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
      ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗
      lib.dataInit g.pl ∗ Rest g q) := Satisfies.of_eq h (by ac_rfl)
  have ra := readable_of_rw a
  have rb := readable_of_rw b
  have za : g.c + 376#64 + BitVec.ofNat 64 0 = g.c + 376#64 := BitVec.add_zero _
  have zb : g.c + 380#64 + BitVec.ofNat 64 0 = g.c + 380#64 := BitVec.add_zero _
  have c1 := canRead_slice ra 0 4 (by omega)
  have c2 := canRead_slice rb 0 4 (by omega)
  have v1 := read32_uAt ra 0 (by omega)
  have v2 := read32_uAt rb 0 (by omega)
  rw [za] at c1 v1
  rw [zb] at c2 v2
  exact ⟨⟨c1, v1⟩, ⟨c2, v2⟩⟩

/-- `EK0` and `Xi` as vectors. -/
theorem rd_q (h : Mem g q m w) (he : w.EK0.length = 16) (hx : w.X.length = 16) :
    m.canRead (g.c + 32#64) 16 = true ∧ m.canRead (g.c + 64#64) 16 = true ∧
    m.canWrite (g.c + 64#64) 16 = true ∧
    ∀ z : BitVec 128, Mem g q (m.write128 (g.c + 64#64) z) { w with X := leBytes 16 z } := by
  unfold Mem CV.mem at h
  simp only [sepConj_assoc] at h
  have a : m ⊨ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
      ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
      ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
      ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
      ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
      ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗
      lib.dataInit g.pl ∗ Rest g q) := Satisfies.of_eq h (by ac_rfl)
  have b : m ⊨ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
      ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
      ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
      ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
      ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
      ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗
      lib.dataInit g.pl ∗ Rest g q) := Satisfies.of_eq h (by ac_rfl)
  have za : g.c + 32#64 + BitVec.ofNat 64 0 = g.c + 32#64 := BitVec.add_zero _
  have zb : g.c + 64#64 + BitVec.ofNat 64 0 = g.c + 64#64 := BitVec.add_zero _
  have c1 := canRead_slice (readable_of_rw a) 0 16 (by omega)
  have c2 := canRead_slice (readable_of_rw b) 0 16 (by omega)
  rw [za] at c1
  rw [zb] at c2
  have w0 := (sat_write128 b 0 (by omega) 0#128).1
  rw [zb] at w0
  refine ⟨c1, c2, w0, fun z => ?_⟩
  have W := (sat_write128 b 0 (by omega) z).2
  rw [zb] at W
  have es : splice w.X 0 (leBytes 16 z) = leBytes 16 z := by
    unfold splice
    rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by simp [leBytes_length, hx]),
      List.append_nil]
  rw [es] at W
  unfold Mem CV.mem
  simp only [sepConj_assoc]
  exact Satisfies.of_eq W (by ac_rfl)

theorem split_Xn : Mem g q m w ↔ m ⊨ ((g.c + 400#64) ↦ₛ w.Xn) ∗ (((g.c ↦ₛ w.Y) ∗
    ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
    ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
    ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
    ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
    ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
    ((g.c + 392#64) ↦₆₄ w.key)) ∗ lib.dataInit g.pl ∗ Rest g q) := by
  have e : (w.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q) = (((g.c + 400#64) ↦ₛ w.Xn) ∗
      (((g.c ↦ₛ w.Y) ∗
      ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
      ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
      ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
      ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
      ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
      ((g.c + 392#64) ↦₆₄ w.key)) ∗ lib.dataInit g.pl ∗ Rest g q)) := by
    unfold CV.mem; simp only [sepConj_assoc]; ac_rfl
  unfold Mem; rw [e]

/-- A 64-bit store into `Xn`. -/
theorem wr_Xn (h : Mem g q m w) (hx : w.Xn.length = 48) (off : Nat) (ho : off + 8 ≤ 48)
    (x : BitVec 64) :
    m.canWrite (g.c + 400#64 + BitVec.ofNat 64 off) 8 = true ∧
    ∃ y : List (BitVec 8), y.length = 48 ∧
      Mem g q (m.write64 (g.c + 400#64 + BitVec.ofNat 64 off) x) { w with Xn := y } := by
  have h' := split_Xn.mp h
  have W := sat_write64' h' off (by omega) x
  exact ⟨W.1, splice w.Xn off (unpack64 x),
    (splice_length _ _ _ (by rw [unpack64_length]; omega)).trans hx, split_Xn.mpr W.2⟩

theorem rd_slots (h : Mem g q m w) :
    (m.read64 g.T = q.r0 29#5 ∧ m.canRead g.T 8 = true) ∧
    (m.read64 (g.T + 8#64) = q.r0 30#5 ∧ m.canRead (g.T + 8#64) 8 = true) ∧
    (m.read64 (g.T + 16#64) = q.r0 19#5 ∧ m.canRead (g.T + 16#64) 8 = true) ∧
    (m.read64 (g.T + 24#64) = q.r0 20#5 ∧ m.canRead (g.T + 24#64) 8 = true) ∧
    (m.read64 (g.T + 32#64) = q.r0 21#5 ∧ m.canRead (g.T + 32#64) 8 = true) ∧
    (m.read64 (g.T + 40#64) = q.r0 22#5 ∧ m.canRead (g.T + 40#64) 8 = true) ∧
    (m.read64 (g.T + 48#64) = q.r0 23#5 ∧ m.canRead (g.T + 48#64) 8 = true) ∧
    (m.read64 (g.T + 56#64) = q.r0 24#5 ∧ m.canRead (g.T + 56#64) 8 = true) ∧
    (m.read64 (g.T + 64#64) = q.r0 25#5 ∧ m.canRead (g.T + 64#64) 8 = true) ∧
    (m.read64 (g.T + 72#64) = q.r0 26#5 ∧ m.canRead (g.T + 72#64) 8 = true) := by
  unfold Mem Rest Slots at h
  simp only [sepConj_assoc] at h
  generalize w.mem g.c = C, lib.dataInit g.pl = D, stackFrameAt g.T 4096 = S,
    bytesIn g.roK g.kp q.ks = K, Tg g q = U, q.F = F at h
  have r : ∀ (a v : BitVec 64) (R : SepProp), m ⊨ (a ↦₆₄ v) ∗ R →
      m.read64 a = v ∧ m.canRead a 8 = true := fun a v R h => ⟨(sat64_read h).1, (sat64_read h).2.1⟩
  refine ⟨r _ _ (C ∗ D ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗
      ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗
      ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗
      ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗
      ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗
      ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗
      ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗
      ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗
      ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗
      ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗ ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗
      ((g.T + 48#64) ↦₆₄ q.r0 23#5) ∗ ((g.T + 56#64) ↦₆₄ q.r0 24#5) ∗
      ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗ S ∗ K ∗ U ∗ F) (Satisfies.of_eq h (by ac_rfl))⟩

end mem

end AesGcmCtGcm.Finish
end

section
/-! # `CRYPTO_gcm128_finish`: the two returns and the calls of GHASH -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Finish

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable {g : G} {q1 q2 : Q}

theorem br_to (b off : BitVec 64) (k t : Nat) (h : BitVec.ofNat 64 k + off = BitVec.ofNat 64 t) :
    b + BitVec.ofNat 64 k + off = b + BitVec.ofNat 64 t := by
  rw [BitVec.add_assoc, h]

/-- The registers kept through the body. -/
structure Regs (g : G) (q : Q) (r : BitVec 5 → BitVec 64) : Prop where
  r19 : r 19#5 = g.c
  r22 : r 22#5 = g.tp
  r23 : r 23#5 = g.len
  hi : ∀ j : BitVec 5, 27 ≤ j.toNat → j.toNat < 29 → r j = q.r0 j

theorem Regs.upd {q : Q} {r : BitVec 5 → BitVec 64} (h : Regs g q r) (j : BitVec 5)
    (y : BitVec 64) (hj : j.toNat < 19 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5 ∨
      j = 30#5) : Regs g q (AesGcmCtFw.upd r j y) := by
  have ne : ∀ k : BitVec 5, k = 19#5 ∨ k = 22#5 ∨ k = 23#5 ∨ (27 ≤ k.toNat ∧ k.toNat < 29) →
      k ≠ j := by
    intro k hk e
    subst e
    rcases hj with h | h | h | h | h | h | h
    · rcases hk with e | e | e | e
      · subst e; simp at h
      · subst e; simp at h
      · subst e; simp at h
      · omega
    all_goals subst h; simp at hk
  refine ⟨?_, ?_, ?_, fun k a b => ?_⟩
  · rw [upd_ne _ _ (ne _ (Or.inl rfl))]; exact h.r19
  · rw [upd_ne _ _ (ne _ (Or.inr (Or.inl rfl)))]; exact h.r22
  · rw [upd_ne _ _ (ne _ (Or.inr (Or.inr (Or.inl rfl))))]; exact h.r23
  · rw [upd_ne _ _ (ne _ (Or.inr (Or.inr (Or.inr ⟨a, b⟩))))]; exact h.hi k a b

theorem Regs.kept {q : Q} {r f : BitVec 5 → BitVec 64} (h : Regs g q r)
    (k : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f j = r j) : Regs g q f :=
  ⟨by rw [k _ (by decide) (by decide)]; exact h.r19,
    by rw [k _ (by decide) (by decide)]; exact h.r22,
    by rw [k _ (by decide) (by decide)]; exact h.r23,
    fun j a b => by rw [k j (by omega) (by omega)]; exact h.hi j a b⟩

theorem Wv.ok {q : Q} {w : CV} (W : Wv q w) (h : HQ g q) : w.Ok g.pl g.kp :=
  ⟨W.wf, W.gh.trans h.ok.gh, W.gm.trans h.ok.gm, W.blk.trans h.ok.blk, W.key.trans h.ok.key,
    by rw [W.mres]; exact h.ok.mres, by rw [W.ares]; exact h.ok.ares⟩

theorem frame80 (sp : BitVec 64) :
    stackFrameAt sp 80 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64,
      ∃∗ v3 : BitVec 64, ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64,
      ∃∗ v7 : BitVec 64, ∃∗ v8 : BitVec 64, ∃∗ v9 : BitVec 64,
      ((sp - 80#64) ↦₆₄ v0) ∗ ((sp - 72#64) ↦₆₄ v1) ∗ ((sp - 64#64) ↦₆₄ v2) ∗
      ((sp - 56#64) ↦₆₄ v3) ∗ ((sp - 48#64) ↦₆₄ v4) ∗ ((sp - 40#64) ↦₆₄ v5) ∗
      ((sp - 32#64) ↦₆₄ v6) ∗ ((sp - 24#64) ↦₆₄ v7) ∗ ((sp - 16#64) ↦₆₄ v8) ∗
      ((sp - 8#64) ↦₆₄ v9) := rfl

theorem sub_add_off (x a b c : BitVec 64) (h : c + b = a) : x - a + b = x - c := by
  subst h; bv_omega

/-- The memory of a run is what its return owes. -/
theorem back {q : Q} {m : Memory} {w : CV} (hq : HQ g q) (W : Wv q w) (M : Mem g q m w)
    (f : State) (e : f.mem = m) :
    Returns g.pl (gcmCtx g.pl g.c (g.kp, w.list, g.roK, q.ks) ∗ Tg g q ∗
      stackFrame q.c0 4176) q.F f := by
  have O := W.ok hq
  unfold Returns gcmCtx
  rw [e]
  simp only [sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨⟨O.ctx, hq.ks⟩, ?_⟩
  rw [CV.mem_eq W.wf, region_frame q.c0 4176 rfl (by omega) (by omega), hq.sp,
    frame_split g.sp 80 4096 4176 rfl rfl (by omega) rfl (by omega), frame80,
    show BitVec.ofNat 64 80 = 80#64 from rfl]
  unfold Mem Rest Slots at M
  have t : ∀ (a b : BitVec 64), a + b = 80#64 → g.sp - a = g.T + b :=
    fun a b h => (sub_add_off g.sp 80#64 b a h).symm
  have : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ∃∗ v8 : BitVec 64, ∃∗ v9 : BitVec 64,
      ((g.sp - 80#64) ↦₆₄ v0) ∗ ((g.sp - 72#64) ↦₆₄ v1) ∗ ((g.sp - 64#64) ↦₆₄ v2) ∗
      ((g.sp - 56#64) ↦₆₄ v3) ∗ ((g.sp - 48#64) ↦₆₄ v4) ∗ ((g.sp - 40#64) ↦₆₄ v5) ∗
      ((g.sp - 32#64) ↦₆₄ v6) ∗ ((g.sp - 24#64) ↦₆₄ v7) ∗ ((g.sp - 16#64) ↦₆₄ v8) ∗
      ((g.sp - 8#64) ↦₆₄ v9)) ∗
      (w.mem g.c ∗ lib.dataInit g.pl ∗ bytesIn g.roK g.kp q.ks ∗ Tg g q ∗
        stackFrameAt g.T 4096 ∗ q.F) := by
    simp only [sepExists_sepConj, sat_sepExists]
    refine ⟨q.r0 29#5, q.r0 30#5, q.r0 19#5, q.r0 20#5, q.r0 21#5, q.r0 22#5, q.r0 23#5,
      q.r0 24#5, q.r0 25#5, q.r0 26#5, Satisfies.of_eq M ?_⟩
    rw [show g.sp - 80#64 = g.T from rfl,
      t 72#64 8#64 (by decide), t 64#64 16#64 (by decide), t 56#64 24#64 (by decide),
      t 48#64 32#64 (by decide), t 40#64 40#64 (by decide), t 32#64 48#64 (by decide),
      t 24#64 56#64 (by decide), t 16#64 64#64 (by decide), t 8#64 72#64 (by decide)]
    ac_rfl
  exact Satisfies.of_eq this (by ac_rfl)

/-- The return values are as at entry: from a register file whose `x19`–`x26` and `x29` are
restored and whose `x27`, `x28` were never touched. -/
theorem keptAll {q : Q} {r f : BitVec 5 → BitVec 64} (G : Regs g q r)
    (hf : ∀ j : BitVec 5, 27 ≤ j.toNat → j.toNat < 29 → f j = r j)
    (hs : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨
      j = 25#5 ∨ j = 26#5 ∨ j = 29#5 → f j = q.r0 j) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f k = q.c0.regs.regs k := by
  intro k a b
  by_cases h : 27 ≤ k.toNat ∧ k.toNat < 29
  · rw [hf k h.1 h.2]; exact G.hi k h.1 h.2
  · refine hs k ?_
    have : k.toNat = 19 ∨ k.toNat = 20 ∨ k.toNat = 21 ∨ k.toNat = 22 ∨ k.toNat = 23 ∨
        k.toNat = 24 ∨ k.toNat = 25 ∨ k.toNat = 26 ∨ k.toNat = 29 := by omega
    have e : ∀ n : Nat, n < 32 → k.toNat = n → k = BitVec.ofNat 5 n := fun n hn h =>
      BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat]; omega)
    rcases this with h | h | h | h | h | h | h | h | h
    · exact Or.inl (e _ (by decide) h)
    · exact Or.inr (Or.inl (e _ (by decide) h))
    · exact Or.inr (Or.inr (Or.inl (e _ (by decide) h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e _ (by decide) h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e _ (by decide) h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e _ (by decide) h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e _ (by decide) h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (e _ (by decide) h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (e _ (by decide) h))))))))

theorem slot8 (g : G) (a b : BitVec 64) (h : a + 8#64 = b) : g.T + a + 8#64 = g.T + b := by
  rw [BitVec.add_assoc, h]

/-- Offset `0xf86c`: `tag` is null or `len > 16`; restore and return `-1`. -/
theorem refuse (H : Hyp g q1 q2) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xf86c) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xf86c) r2 g.T ps2 m2 v2) := by
  have S1 := rd_slots M1
  have S2 := rd_slots M2
  have e1 := slot8 g 16#64 24#64 rfl
  have e2 := slot8 g 32#64 40#64 rfl
  have e3 := slot8 g 48#64 56#64 rfl
  have e4 := slot8 g 64#64 72#64 rfl
  refine ga H 0xf86c run1 run2 C1 C2
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal S1.2.2.1.2
      (by rw [e1]; exact S1.2.2.2.1.2))
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal S2.2.2.1.2
      (by rw [e1]; exact S2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e1, S1.2.2.1.1, S1.2.2.2.1.1, S2.2.2.1.1, S2.2.2.2.1.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf870 run1 run2 C1 C2 (ex_movn32 0#5 (by decide) 0#16)
    (ex_movn32 0#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf874 run1 run2 C1 C2
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S1.2.2.2.2.1.2
      (by rw [e2]; exact S1.2.2.2.2.2.1.2))
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S2.2.2.2.2.1.2
      (by rw [e2]; exact S2.2.2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e2, S1.2.2.2.2.1.1, S1.2.2.2.2.2.1.1, S2.2.2.2.2.1.1, S2.2.2.2.2.2.1.1,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xf878 run1 run2 C1 C2
    (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal S1.2.2.2.2.2.2.1.2
      (by rw [e3]; exact S1.2.2.2.2.2.2.2.1.2))
    (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal S2.2.2.2.2.2.2.1.2
      (by rw [e3]; exact S2.2.2.2.2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e3, S1.2.2.2.2.2.2.1.1, S1.2.2.2.2.2.2.2.1.1, S2.2.2.2.2.2.2.1.1,
    S2.2.2.2.2.2.2.2.1.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf87c run1 run2 C1 C2
    (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal S1.2.2.2.2.2.2.2.2.1.2
      (by rw [e4]; exact S1.2.2.2.2.2.2.2.2.2.2))
    (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal S2.2.2.2.2.2.2.2.2.1.2
      (by rw [e4]; exact S2.2.2.2.2.2.2.2.2.2.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e4, S1.2.2.2.2.2.2.2.2.1.1, S1.2.2.2.2.2.2.2.2.2.1,
    S2.2.2.2.2.2.2.2.2.1.1, S2.2.2.2.2.2.2.2.2.2.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf880 run1 run2 C1 C2
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x50#64 H.Tal S1.1.2 S1.2.1.2)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x50#64 H.Tal S2.1.2 S2.2.1.2)
    rfl fun C1 C2 => ?_
  simp only [pc4, S1.1.1, S1.2.1.1, S2.1.1, S2.2.1.1,
    show g.T + 0x50#64 = g.sp from BitVec.sub_add_cancel _ _, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf884 run1 run2 C1 C2 (ex_hint _) (ex_hint _) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xf888 run1 run2 C1 C2 (ex_movz64 1#5 (by decide) 0#16)
    (ex_movz64 1#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xf88c run1 run2 C1 C2 (ex_movz64 2#5 (by decide) 0#16)
    (ex_movz64 2#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xf890 run1 run2 C1 C2 (ex_movz64 3#5 (by decide) 0#16)
    (ex_movz64 3#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xf894 run1 run2 C1 C2 (ex_movz64 4#5 (by decide) 0#16)
    (ex_movz64 4#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xf898 run1 run2 C1 C2 (ex_movz64 16#5 (by decide) 0#16)
    (ex_movz64 16#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xf89c run1 run2 C1 C2 (ex_movz64 17#5 (by decide) 0#16)
    (ex_movz64 17#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xf8a0 run1 run2 C1 C2 ex_ret ex_ret rfl fun C1 C2 => ?_
  rw [mkS_mem] at C1 C2
  have pub : ctxPubBytes w1.list = ctxPubBytes w2.list := by
    have O1 := W1.ok H.h1
    have O2 := W2.ok H.h2
    refine CV.pub_of W1.wf W2.wf ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [W1.L, W2.L]; exact H.pub.1
    · rw [W1.M, W2.M]; exact H.pub.2.1
    · rw [O1.gh, O2.gh]
    · rw [O1.gm, O2.gm]
    · rw [W1.mres, W2.mres]; exact H.pub.2.2.1
    · rw [W1.ares, W2.ares]; exact H.pub.2.2.2
    · rw [O1.blk, O2.blk]
    · rw [O1.key, O2.key]
  have lk : ∀ j : BitVec 5, 27 ≤ j.toNat → j.toNat < 29 → ∀ i : BitVec 5,
      i.toNat < 27 ∨ 29 ≤ i.toNat → j ≠ i := fun j a b i hi e => by subst e; omega
  have K : ∀ (q : Q) (r : BitVec 5 → BitVec 64), Regs g q r →
      ∀ f : BitVec 5 → BitVec 64, (∀ j : BitVec 5, 27 ≤ j.toNat → j.toNat < 29 → f j = r j) →
      (∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨
      j = 25#5 ∨ j = 26#5 ∨ j = 29#5 → f j = q.r0 j) →
      ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f k = q.c0.regs.regs k :=
    fun q r G f a b => keptAll G a b
  refine H.fin _ _ _ _ ⟨?_, H.h1.sp.symm, run1, C1, ?_⟩ ⟨?_, H.h2.sp.symm, run2, C2, ?_⟩
    (W1.ok H.h1).ctx (W2.ok H.h2).ctx pub (back H.h1 W1 M1 _ rfl) (back H.h2 W2 M2 _ rfl)
  · simp [mkS, upd]
  · refine K q1 r1 g1 _ (fun j a b => ?_) (fun j hj => ?_)
    · have n := lk j a b
      simp [mkS, upd, n 0#5 (by decide), n 1#5 (by decide), n 2#5 (by decide),
        n 3#5 (by decide), n 4#5 (by decide), n 16#5 (by decide), n 17#5 (by decide),
        n 19#5 (by decide), n 20#5 (by decide), n 21#5 (by decide), n 22#5 (by decide),
        n 23#5 (by decide), n 24#5 (by decide), n 25#5 (by decide), n 26#5 (by decide),
        n 29#5 (by decide), n 30#5 (by decide)]
    · rcases hj with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [mkS, upd]
  · simp [mkS, upd]
  · refine K q2 r2 g2 _ (fun j a b => ?_) (fun j hj => ?_)
    · have n := lk j a b
      simp [mkS, upd, n 0#5 (by decide), n 1#5 (by decide), n 2#5 (by decide),
        n 3#5 (by decide), n 4#5 (by decide), n 16#5 (by decide), n 17#5 (by decide),
        n 19#5 (by decide), n 20#5 (by decide), n 21#5 (by decide), n 22#5 (by decide),
        n 23#5 (by decide), n 24#5 (by decide), n 25#5 (by decide), n 26#5 (by decide),
        n 29#5 (by decide), n 30#5 (by decide)]
    · rcases hj with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [mkS, upd]

/-- Offset `0xf7c8`: restore and tail-call `CRYPTO_memcmp(Xi, tag, len)`. -/
theorem compare (H : Hyp g q1 q2) (hc0 : g.tp ≠ 0 ∧ g.len.toNat ≤ 16)
    (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (a1 : r1 24#5 = g.c + 64#64) (a2 : r2 24#5 = g.c + 64#64) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xf7c8) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xf7c8) r2 g.T ps2 m2 v2) := by
  have hP := placeable H.env
  have S1 := rd_slots M1
  have S2 := rd_slots M2
  have e1 := slot8 g 16#64 24#64 rfl
  have e2 := slot8 g 32#64 40#64 rfl
  have e3 := slot8 g 48#64 56#64 rfl
  have e4 := slot8 g 64#64 72#64 rfl
  refine ga H 0xf7c8 run1 run2 C1 C2
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal S1.2.2.1.2
      (by rw [e1]; exact S1.2.2.2.1.2))
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal S2.2.2.1.2
      (by rw [e1]; exact S2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e1, S1.2.2.1.1, S1.2.2.2.1.1, S2.2.2.1.1, S2.2.2.2.1.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7cc run1 run2 C1 C2 (ex_mov 2#5 23#5 (by decide) (by decide))
    (ex_mov 2#5 23#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r23, g2.r23, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7d0 run1 run2 C1 C2
    (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal S1.2.2.2.2.2.2.2.2.1.2
      (by rw [e4]; exact S1.2.2.2.2.2.2.2.2.2.2))
    (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal S2.2.2.2.2.2.2.2.2.1.2
      (by rw [e4]; exact S2.2.2.2.2.2.2.2.2.2.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e4, S1.2.2.2.2.2.2.2.2.1.1, S1.2.2.2.2.2.2.2.2.2.1,
    S2.2.2.2.2.2.2.2.2.1.1, S2.2.2.2.2.2.2.2.2.2.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7d4 run1 run2 C1 C2 (ex_mov 1#5 22#5 (by decide) (by decide))
    (ex_mov 1#5 22#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r22, g2.r22, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7d8 run1 run2 C1 C2 (ex_mov 0#5 24#5 (by decide) (by decide))
    (ex_mov 0#5 24#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a1, a2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7dc run1 run2 C1 C2
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S1.2.2.2.2.1.2
      (by rw [e2]; exact S1.2.2.2.2.2.1.2))
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S2.2.2.2.2.1.2
      (by rw [e2]; exact S2.2.2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e2, S1.2.2.2.2.1.1, S1.2.2.2.2.2.1.1, S2.2.2.2.2.1.1, S2.2.2.2.2.2.1.1,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7e0 run1 run2 C1 C2
    (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal S1.2.2.2.2.2.2.1.2
      (by rw [e3]; exact S1.2.2.2.2.2.2.2.1.2))
    (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal S2.2.2.2.2.2.2.1.2
      (by rw [e3]; exact S2.2.2.2.2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e3, S1.2.2.2.2.2.2.1.1, S1.2.2.2.2.2.2.2.1.1, S2.2.2.2.2.2.2.1.1,
    S2.2.2.2.2.2.2.2.1.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7e4 run1 run2 C1 C2
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x50#64 H.Tal S1.1.2 S1.2.1.2)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x50#64 H.Tal S2.1.2 S2.2.1.2)
    rfl fun C1 C2 => ?_
  simp only [pc4, S1.1.1, S1.2.1.1, S2.1.1, S2.2.1.1,
    show g.T + 0x50#64 = g.sp from BitVec.sub_add_cancel _ _, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7e8 run1 run2 C1 C2 (ex_hint _) (ex_hint _) rfl fun C1 C2 => ?_
  rw [pc4]
  rw [mkS_mem] at C1 C2
  -- b CRYPTO_memcmp
  have hrel : T.relocAt? 0xf7ec =
      some { off := 0xf7ec, kind := .jump26, sym := "CRYPTO_memcmp" } := by decide +kernel
  have hsym : ∃ o, lookup "CRYPTO_memcmp" opensslDebianAesGcmCtText.symbols = some o :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨o, ho⟩ := hsym
  have htgt : T.target g.pl { off := 0xf7ec, kind := .jump26, sym := "CRYPTO_memcmp" } =
      g.pl.base + BitVec.ofNat 64 o := target_symbol rfl rfl ho
  have hw : T.wordAt 0xf7ec = 0x14000000#32 := by
    rw [show T.wordAt 0xf7ec = w_CRYPTO_gcm128_finish[48] from
      wordAt_of_slice s_CRYPTO_gcm128_finish 48 (by decide)]
    rfl
  have fm : ∀ m : Memory, (P g.pl g.ex).CodeLoaded m → (P g.pl g.ex).fetchMem m
      (g.pl.base + BitVec.ofNat 64 0xf7ec) = some (.b (T.target g.pl
        { off := 0xf7ec, kind := .jump26, sym := "CRYPTO_memcmp" } -
        (g.pl.base + BitVec.ofNat 64 0xf7ec))) := fun m h =>
    fetch_b hP h hrel rfl (by decide +kernel) hw
  refine rstep H.stop run1 run2 (fm _ C1) (fm _ C2) rfl ?_
  rw [ex_b, ex_b, htgt, add_sub_self']
  have hf := call_of ctPublicCallOk_CRYPTO_memcmp.2 o ho H.env
  have n16 : g.len.toNat ≤ 16 := hc0.2
  have tl1 := H.h1.tlen hc0
  have tl2 := H.h2.tlen hc0
  have tg : ∀ q : Q, Tg g q = bytesIn g.ro g.tp q.t := fun q => by
    unfold Tg; rw [if_pos hc0]
  have split : ∀ (q : Q) (m : Memory) (w : CV), w.X.length = 16 →
      (Mem g q m w ↔ m ⊨ (bytesIn false (g.c + 64#64) (w.X.take g.len.toNat) ∗
        bytesIn g.ro g.tp q.t) ∗ lib.dataInit g.pl ∗
        (((g.c + 64#64 + BitVec.ofNat 64 g.len.toNat) ↦ₛ w.X.drop g.len.toNat) ∗
        (g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗
        ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
        ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
        ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
        ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q ∗
        stackFrameAt g.T 4096 ∗ bytesIn g.roK g.kp q.ks ∗ q.F)) := by
    intro q m w hx
    have e : (w.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q) =
        ((bytesIn false (g.c + 64#64) (w.X.take g.len.toNat) ∗
        bytesIn g.ro g.tp q.t) ∗ lib.dataInit g.pl ∗
        (((g.c + 64#64 + BitVec.ofNat 64 g.len.toNat) ↦ₛ w.X.drop g.len.toNat) ∗
        (g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗
        ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
        ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
        ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
        ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q ∗
        stackFrameAt g.T 4096 ∗ bytesIn g.roK g.kp q.ks ∗ q.F)) := by
      unfold CV.mem Rest
      rw [tg, bytesIn_false, pointsToBytes_split (g.c + 64#64) w.X g.len.toNat (by omega)]
      simp only [sepConj_assoc]; ac_rfl
    unfold Mem; rw [e]
  have pre : ∀ (q : Q) (w : CV) (c : State) (R : SepProp), w.X.length = 16 →
      q.t.length = g.len.toNat → c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.tp →
      c.readReg64 .x2 = g.len →
      (c.mem ⊨ (bytesIn false (g.c + 64#64) (w.X.take g.len.toNat) ∗
        bytesIn g.ro g.tp q.t) ∗ R) →
      c.mem ⊨ memcmpPre g.pl (false, g.ro, w.X.take g.len.toNat, q.t) c ∗ R := by
    intro q w c R hx ht h0 h1 h2 h
    simp only [memcmpPre, h0, h1, h2, sepConj_assoc]
    rw [sat_pure_sep]
    have l : (w.X.take g.len.toNat).length = g.len.toNat := by rw [List.length_take]; omega
    exact ⟨⟨l, ht.trans l.symm⟩, Satisfies.of_eq h (by simp only [sepConj_assoc])⟩
  have s1 := (split q1 m1 w1 W1.wf.X).mp M1
  have s2 := (split q2 m2 w2 W2.wf.X).mp M2
  refine hf g.stop1 g.stop2 H.stop _ _ (false, g.ro, w1.X.take g.len.toNat, q1.t)
    (false, g.ro, w2.X.take g.len.toNat, q2.t) _ _
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, H.al, by simp [mkS, upd, H.lr]⟩ ?_ ⟨rfl, rfl⟩
    (pre q1 w1 _ _ W1.wf.X tl1 (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) s1)
    (pre q2 w2 _ _ W2.wf.X tl2 (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) s2) ?_
  · intro j hj
    have : j = 0#5 ∨ j = 1#5 ∨ j = 2#5 := by
      have : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
    rcases this with rfl | rfl | rfl <;> simp [mkS, upd]
  intro f1 f2 R1 R2 hpost
  simp only [memcmpPost] at hpost
  obtain ⟨P1, P2⟩ := hpost
  have mb : ∀ (q : Q) (w : CV) (c f : State), w.X.length = 16 →
      c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.tp →
      Returns g.pl (bytesIn false (c.readReg64 .x0) (w.X.take g.len.toNat) ∗
        bytesIn g.ro (c.readReg64 .x1) q.t)
        (((g.c + 64#64 + BitVec.ofNat 64 g.len.toNat) ↦ₛ w.X.drop g.len.toNat) ∗
        (g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗
        ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
        ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
        ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
        ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q ∗
        stackFrameAt g.T 4096 ∗ bytesIn g.roK g.kp q.ks ∗ q.F) f →
      Mem g q f.mem w := by
    intro q w c f hx h0 h1 h
    rw [split q _ w hx]
    unfold Returns at h
    rwa [h0, h1] at h
  have B1 := mb q1 w1 _ f1 W1.wf.X (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) P1
  have B2 := mb q2 w2 _ f2 W2.wf.X (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) P2
  have pub : ctxPubBytes w1.list = ctxPubBytes w2.list := by
    have O1 := W1.ok H.h1
    have O2 := W2.ok H.h2
    refine CV.pub_of W1.wf W2.wf ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [W1.L, W2.L]; exact H.pub.1
    · rw [W1.M, W2.M]; exact H.pub.2.1
    · rw [O1.gh, O2.gh]
    · rw [O1.gm, O2.gm]
    · rw [W1.mres, W2.mres]; exact H.pub.2.2.1
    · rw [W1.ares, W2.ares]; exact H.pub.2.2.2
    · rw [O1.blk, O2.blk]
    · rw [O1.key, O2.key]
  have lk : ∀ j : BitVec 5, 27 ≤ j.toNat → j.toNat < 29 → ∀ i : BitVec 5,
      i.toNat < 27 ∨ 29 ≤ i.toNat → j ≠ i := fun j a b i hi e => by subst e; omega
  refine H.fin _ _ _ _ ⟨?_, R1.sp.trans H.h1.sp.symm, R1.run, R1.code, ?_⟩
    ⟨?_, R2.sp.trans H.h2.sp.symm, R2.run, R2.code, ?_⟩
    (W1.ok H.h1).ctx (W2.ok H.h2).ctx pub (back H.h1 W1 B1 _ rfl) (back H.h2 W2 B2 _ rfl)
  · rw [R1.pc]; simp [mkS, upd, Q.r0]
  · intro k a b
    rw [R1.kept k a b]
    refine keptAll g1 (fun j a b => ?_) (fun j hj => ?_) k a b
    · have n := lk j a b
      simp [mkS, upd, n 0#5 (by decide), n 1#5 (by decide), n 2#5 (by decide),
        n 19#5 (by decide), n 20#5 (by decide), n 21#5 (by decide), n 22#5 (by decide),
        n 23#5 (by decide), n 24#5 (by decide), n 25#5 (by decide), n 26#5 (by decide),
        n 29#5 (by decide), n 30#5 (by decide)]
    · rcases hj with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [mkS, upd]
  · rw [R2.pc]; simp [mkS, upd, Q.r0]
  · intro k a b
    rw [R2.kept k a b]
    refine keptAll g2 (fun j a b => ?_) (fun j hj => ?_) k a b
    · have n := lk j a b
      simp [mkS, upd, n 0#5 (by decide), n 1#5 (by decide), n 2#5 (by decide),
        n 19#5 (by decide), n 20#5 (by decide), n 21#5 (by decide), n 22#5 (by decide),
        n 23#5 (by decide), n 24#5 (by decide), n 25#5 (by decide), n 26#5 (by decide),
        n 29#5 (by decide), n 30#5 (by decide)]
    · rcases hj with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [mkS, upd]

/-- Offset `0xf7ac`: mask `Xi` with `EK0`, then compare or refuse. -/
theorem finale (H : Hyp g q1 q2) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (a1 : r1 24#5 = g.c + 64#64) (a2 : r2 24#5 = g.c + 64#64) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xf7ac) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xf7ac) r2 g.T ps2 m2 v2) := by
  have c20 : (0x20#64 : BitVec 64) = 32#64 := rfl
  have c40 : (0x40#64 : BitVec 64) = 64#64 := rfl
  have Q1 := rd_q M1 W1.wf.EK0 W1.wf.X
  have Q2 := rd_q M2 W2.wf.EK0 W2.wf.X
  refine ga H 0xf7ac run1 run2 C1 C2
    (ex_ldrq_off 31#5 19#5 (by decide) 0x20#64 (by rw [g1.r19, c20]; exact Q1.1))
    (ex_ldrq_off 31#5 19#5 (by decide) 0x20#64 (by rw [g2.r19, c20]; exact Q2.1))
    (by simp [leakedValues, evalAddrMode, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, g1.r19, g2.r19, c20, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7b0 run1 run2 C1 C2 (ex_cmp_imm 22#5 (by decide) 0x000#12)
    (ex_cmp_imm 22#5 (by decide) 0x000#12) rfl fun C1 C2 => ?_
  simp only [pc4, g1.r22, g2.r22, show (0x000#12).zeroExtend 64 = 0#64 from rfl,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7b4 run1 run2 C1 C2
    (ex_ldrq_off 30#5 19#5 (by decide) 0x40#64 (by rw [g1.r19, c40]; exact Q1.2.1))
    (ex_ldrq_off 30#5 19#5 (by decide) 0x40#64 (by rw [g2.r19, c40]; exact Q2.2.1))
    (by simp [leakedValues, evalAddrMode, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, g1.r19, g2.r19, c40, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7b8 run1 run2 C1 C2 (ex_ccmp_imm 23#5 (by decide) 0x10#5 0x2#4)
    (ex_ccmp_imm 23#5 (by decide) 0x10#5 0x2#4) rfl fun C1 C2 => ?_
  simp only [pc4, g1.r23, g2.r23, show (0x10#5).zeroExtend 64 = 16#64 from rfl,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7bc run1 run2 C1 C2 (ex_veor 30#5 31#5 30#5) (ex_veor 30#5 31#5 30#5) rfl
    fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7c0 run1 run2 C1 C2
    (ex_strq_off 30#5 19#5 (by decide) 0x40#64 (by rw [g1.r19, c40]; exact Q1.2.2.1))
    (ex_strq_off 30#5 19#5 (by decide) 0x40#64 (by rw [g2.r19, c40]; exact Q2.2.2.1))
    (by simp [leakedValues, evalAddrMode, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, g1.r19, g2.r19, c40, upd_apply, BitVec.reduceEq, if_true, if_false, mkS_mem]
    at C1 C2 ⊢
  generalize m1.read128 (g.c + 32#64) ^^^ m1.read128 (g.c + 64#64) = z1 at C1 ⊢
  generalize m2.read128 (g.c + 32#64) ^^^ m2.read128 (g.c + 64#64) = z2 at C2 ⊢
  have N1 := Q1.2.2.2 z1
  have N2 := Q2.2.2.2 z2
  generalize m1.write128 (g.c + 64#64) z1 = n1 at N1 C1 ⊢
  generalize m2.write128 (g.c + 64#64) z2 = n2 at N2 C2 ⊢
  replace W1 := W1.setX (leBytes 16 z1) (leBytes_length _ _)
  replace W2 := W2.setX (leBytes 16 z2) (leBytes_length _ _)
  generalize ({ w1 with X := leBytes 16 z1 } : CV) = u1 at N1 W1
  generalize ({ w2 with X := leBytes 16 z2 } : CV) = u2 at N2 W2
  refine ga H 0xf7c4 run1 run2 C1 C2 (ex_bcond .HI 0xa8#64) (ex_bcond .HI 0xa8#64) rfl
    fun C1 C2 => ?_
  have hc : (ConditionHolds .HI
      (if ConditionHolds .NE (AddWithCarry64 g.tp (~~~(0#64)) true).2 = true then
        (AddWithCarry64 g.len (~~~(16#64)) true).2 else PState.ofBits4 0x2#4) = true) ↔
      ¬ (g.tp ≠ 0 ∧ g.len.toNat ≤ 16) := by
    have ne : ConditionHolds .NE (AddWithCarry64 g.tp (~~~(0#64)) true).2 =
        decide (g.tp ≠ 0#64) := ne_cmp _ _
    rw [ne]
    by_cases h : g.tp = 0#64
    · rw [if_neg (by simp [h])]
      exact ⟨fun _ c => c.1 h, fun _ => by decide⟩
    · rw [if_pos (by simp [h])]
      have hi : ConditionHolds .HI (AddWithCarry64 g.len (~~~(16#64)) true).2 =
          decide (16 < g.len.toNat) := by
        simp only [ConditionHolds, c_eq, res_eq]
        have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
        by_cases e : g.len = 16#64
        · rw [e]; decide
        · have : g.len.toNat ≠ 16 := fun x => e (BitVec.eq_of_toNat_eq (by rw [x, h16]))
          by_cases h2 : 16 < g.len.toNat
          · simp [e, h16, h2, show 16 ≤ g.len.toNat by omega]
          · simp [e, h16, h2, show ¬ 16 ≤ g.len.toNat by omega]
      rw [hi, decide_eq_true_eq]
      constructor
      · intro a c; omega
      · intro a
        have : ¬ g.len.toNat ≤ 16 := fun x => a ⟨h, x⟩
        omega
  simp only [hc, mkS_mem] at C1 C2 ⊢
  by_cases hcmp : g.tp ≠ 0 ∧ g.len.toNat ≤ 16
  · rw [if_neg (not_not_intro hcmp), pc4]
    exact compare H hcmp u1 u2 W1 W2 sb1 sb2 run1 run2 _ _ _ _ n1 n2 _ _ C1 C2 N1 N2 g1 g2
      a1 a2
  rw [if_pos hcmp, br_to _ 0xa8#64 0xf7c4 0xf86c (by decide)]
  exact refuse H u1 u2 W1 W2 sb1 sb2 run1 run2 _ _ _ _ n1 n2 _ _ C1 C2 N1 N2 g1 g2

/-! ## The calls of GHASH -/

/-- At `gcm_gmult_v8` with the return address at text offset `ret`. -/
theorem gmult_at (H : Hyp g q1 q2) (ret : Nat) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (a01 : r1 0#5 = g.c + 64#64) (a02 : r2 0#5 = g.c + 64#64)
    (a11 : r1 1#5 = g.c + 96#64) (a12 : r2 1#5 = g.c + 96#64)
    (l1 : r1 30#5 = g.pl.base + BitVec.ofNat 64 ret)
    (l2 : r2 30#5 = g.pl.base + BitVec.ofNat 64 ret)
    (cont : ∀ (f1 f2 : State) (y1 y2 : List (BitVec 8)), y1.length = 16 → y2.length = 16 →
      f1.status = .Running → f2.status = .Running → (P g.pl g.ex).CodeLoaded f1.mem →
      (P g.pl g.ex).CodeLoaded f2.mem → Mem g q1 f1.mem { w1 with X := y1 } →
      Mem g q2 f2.mem { w2 with X := y2 } →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f1.regs.regs j = r1 j) →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f2.regs.regs j = r2 j) →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS f1 (g.pl.base + BitVec.ofNat 64 ret) f1.regs.regs g.T f1.pstate f1.mem
          f1.vregs.regs)
        (mkS f2 (g.pl.base + BitVec.ofNat 64 ret) f2.regs.regs g.T f2.pstate f2.mem
          f2.vregs.regs)) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (lib.fnAddr g.pl "gcm_gmult_v8") r1 g.T ps1 m1 v1)
      (mkS sb2 (lib.fnAddr g.pl "gcm_gmult_v8") r2 g.T ps2 m2 v2) := by
  have hf := ctPublicCallOk_gcm_gmult_v8.2.2 g.pl g.ex H.env
  have split : ∀ (q : Q) (m : Memory) (w : CV) (x : List (BitVec 8)),
      Mem g q m { w with X := x } ↔ m ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ w.HT)) ∗
        lib.dataInit g.pl ∗ ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
        ((g.c + 400#64) ↦ₛ w.Xn) ∗ Rest g q) := by
    intro q m w x
    have e : ({ w with X := x }.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q) =
        ((((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ w.HT)) ∗
        lib.dataInit g.pl ∗ ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
        ((g.c + 400#64) ↦ₛ w.Xn) ∗ Rest g q)) := by
      unfold CV.mem; simp only [sepConj_assoc]; ac_rfl
    unfold Mem; rw [e]
  have pre : ∀ (x ht : List (BitVec 8)) (c : State) (R : SepProp), x.length = 16 →
      ht.length = 192 → c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.c + 96#64 →
      (c.mem ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ ht)) ∗ R) →
      c.mem ⊨ gmultPre g.pl (false, x, ht) c ∗ R := by
    intro x ht c R hx hh h0 h1 h
    simp only [gmultPre, h0, h1, bytesIn_false, sepConj_assoc]
    rw [sat_pure_sep]
    exact ⟨⟨hx, hh⟩, Satisfies.of_eq h (by simp only [sepConj_assoc])⟩
  have s1 := (split q1 m1 w1 w1.X).mp M1
  have s2 := (split q2 m2 w2 w2.X).mp M2
  refine hf g.stop1 g.stop2 H.stop _ _ (false, w1.X, w1.HT) (false, w2.X, w2.HT) _ _
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, H.Tal, by simp [mkS, l1, l2]⟩ ?_ rfl
    (pre _ _ _ _ W1.wf.X W1.wf.HT (by simp [mkS_readGpr, a01]) (by simp [mkS_readGpr, a11]) s1)
    (pre _ _ _ _ W2.wf.X W2.wf.HT (by simp [mkS_readGpr, a02]) (by simp [mkS_readGpr, a12]) s2)
    ?_
  · intro j hj
    have : j = 0#5 ∨ j = 1#5 := by
      have : j.toNat = 0 ∨ j.toNat = 1 := by omega
      rcases this with h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (BitVec.eq_of_toNat_eq h)
    rcases this with rfl | rfl <;> simp [mkS, a01, a02, a11, a12]
  intro f1 f2 R1 R2 hpost
  simp only [gmultPost] at hpost
  obtain ⟨⟨y1, ly1, P1⟩, ⟨y2, ly2, P2⟩⟩ := hpost
  have bk : ∀ (q : Q) (y : List (BitVec 8)) (w : CV) (c f : State),
      c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.c + 96#64 →
      Returns g.pl ((c.readReg64 .x0 ↦ₛ y) ∗ bytesIn false (c.readReg64 .x1) w.HT)
        ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
        ((g.c + 400#64) ↦ₛ w.Xn) ∗ Rest g q) f →
      Mem g q f.mem { w with X := y } := by
    intro q y w c f h0 h1 h
    rw [split]
    unfold Returns at h
    rwa [h0, h1, bytesIn_false] at h
  have B1 := bk q1 y1 w1 _ f1 (by simp [mkS_readGpr, a01]) (by simp [mkS_readGpr, a11]) P1
  have B2 := bk q2 y2 w2 _ f2 (by simp [mkS_readGpr, a02]) (by simp [mkS_readGpr, a12]) P2
  have p1 : f1.pc = g.pl.base + BitVec.ofNat 64 ret := by rw [R1.pc]; simp [mkS, l1]
  have p2 : f2.pc = g.pl.base + BitVec.ofNat 64 ret := by rw [R2.pc]; simp [mkS, l2]
  have t1 : f1.sp = g.T := R1.sp
  have t2 : f2.sp = g.T := R2.sp
  have K := cont f1 f2 y1 y2 ly1 ly2 R1.run R2.run R1.code R2.code B1 B2
    (fun j a b => R1.kept j a b) (fun j a b => R2.kept j a b)
  exact oe_congr (by rw [← p1, ← t1]; exact (mkS_self f1).symm)
    (by rw [← p2, ← t2]; exact (mkS_self f2).symm) K

/-- At `gcm_ghash_v8` on the first `l` bytes of `Xn`, returning to text offset `ret`. -/
theorem ghash_at (H : Hyp g q1 q2) (ret l : Nat) (hl : 16 ≤ l) (hl2 : l ≤ 48) (hm : l % 16 = 0)
    (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (a01 : r1 0#5 = g.c + 64#64) (a02 : r2 0#5 = g.c + 64#64)
    (a11 : r1 1#5 = g.c + 96#64) (a12 : r2 1#5 = g.c + 96#64)
    (a21 : r1 2#5 = g.c + 400#64) (a22 : r2 2#5 = g.c + 400#64)
    (a31 : r1 3#5 = BitVec.ofNat 64 l) (a32 : r2 3#5 = BitVec.ofNat 64 l)
    (l1 : r1 30#5 = g.pl.base + BitVec.ofNat 64 ret)
    (l2 : r2 30#5 = g.pl.base + BitVec.ofNat 64 ret)
    (cont : ∀ (f1 f2 : State) (y1 y2 : List (BitVec 8)), y1.length = 16 → y2.length = 16 →
      f1.status = .Running → f2.status = .Running → (P g.pl g.ex).CodeLoaded f1.mem →
      (P g.pl g.ex).CodeLoaded f2.mem → Mem g q1 f1.mem { w1 with X := y1 } →
      Mem g q2 f2.mem { w2 with X := y2 } →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f1.regs.regs j = r1 j) →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f2.regs.regs j = r2 j) →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS f1 (g.pl.base + BitVec.ofNat 64 ret) f1.regs.regs g.T f1.pstate f1.mem
          f1.vregs.regs)
        (mkS f2 (g.pl.base + BitVec.ofNat 64 ret) f2.regs.regs g.T f2.pstate f2.mem
          f2.vregs.regs)) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (lib.fnAddr g.pl "gcm_ghash_v8") r1 g.T ps1 m1 v1)
      (mkS sb2 (lib.fnAddr g.pl "gcm_ghash_v8") r2 g.T ps2 m2 v2) := by
  have hf := ctPublicCallOk_gcm_ghash_v8.2.2 g.pl g.ex H.env
  have split : ∀ (q : Q) (m : Memory) (w : CV) (x : List (BitVec 8)), w.Xn.length = 48 →
      (Mem g q m { w with X := x } ↔ m ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
        ((g.c + 400#64) ↦ₛ w.Xn.take l)) ∗
        lib.dataInit g.pl ∗ (((g.c + 400#64 + BitVec.ofNat 64 l) ↦ₛ w.Xn.drop l) ∗
        (g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ Rest g q)) := by
    intro q m w x hx
    have e : ({ w with X := x }.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q) =
        ((((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
        ((g.c + 400#64) ↦ₛ w.Xn.take l)) ∗
        lib.dataInit g.pl ∗ (((g.c + 400#64 + BitVec.ofNat 64 l) ↦ₛ w.Xn.drop l) ∗
        (g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ Rest g q)) := by
      unfold CV.mem
      simp only []
      rw [pointsToBytes_split (g.c + 400#64) w.Xn l (by omega)]
      simp only [sepConj_assoc]; ac_rfl
    unfold Mem; rw [e]
  have pre : ∀ (x ht mm : List (BitVec 8)) (c : State) (R : SepProp), x.length = 16 →
      ht.length = 192 → mm.length = l → c.readReg64 .x0 = g.c + 64#64 →
      c.readReg64 .x1 = g.c + 96#64 → c.readReg64 .x2 = g.c + 400#64 →
      c.readReg64 .x3 = BitVec.ofNat 64 l →
      (c.mem ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ ht) ∗ ((g.c + 400#64) ↦ₛ mm)) ∗ R) →
      c.mem ⊨ ghashPre g.pl (false, false, x, ht, mm) c ∗ R := by
    intro x ht mm c R hx hh hlen h0 h1 h2 h3 h
    simp only [ghashPre, h0, h1, h2, h3, bytesIn_false, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨hx, hh, ?_, by rw [hlen]; exact hl, by rw [hlen]; exact hm⟩,
      Satisfies.of_eq h (by simp only [sepConj_assoc])⟩
    rw [hlen, BitVec.toNat_ofNat]; omega
  have len1 : (w1.Xn.take l).length = l := by rw [List.length_take, W1.wf.Xn]; omega
  have len2 : (w2.Xn.take l).length = l := by rw [List.length_take, W2.wf.Xn]; omega
  have s1 := (split q1 m1 w1 w1.X W1.wf.Xn).mp M1
  have s2 := (split q2 m2 w2 w2.X W2.wf.Xn).mp M2
  refine hf g.stop1 g.stop2 H.stop _ _ (false, false, w1.X, w1.HT, w1.Xn.take l)
    (false, false, w2.X, w2.HT, w2.Xn.take l) _ _
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, H.Tal, by simp [mkS, l1, l2]⟩ ?_ ⟨rfl, rfl⟩
    (pre _ _ _ _ _ W1.wf.X W1.wf.HT len1 (by simp [mkS_readGpr, a01])
      (by simp [mkS_readGpr, a11]) (by simp [mkS_readGpr, a21]) (by simp [mkS_readGpr, a31]) s1)
    (pre _ _ _ _ _ W2.wf.X W2.wf.HT len2 (by simp [mkS_readGpr, a02])
      (by simp [mkS_readGpr, a12]) (by simp [mkS_readGpr, a22]) (by simp [mkS_readGpr, a32]) s2)
    ?_
  · intro j hj
    have : j = 0#5 ∨ j = 1#5 ∨ j = 2#5 ∨ j = 3#5 := by
      have : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases this with rfl | rfl | rfl | rfl <;>
      simp [mkS, a01, a02, a11, a12, a21, a22, a31, a32]
  intro f1 f2 R1 R2 hpost
  simp only [ghashPost] at hpost
  obtain ⟨⟨y1, ly1, P1⟩, ⟨y2, ly2, P2⟩⟩ := hpost
  have bk : ∀ (q : Q) (y : List (BitVec 8)) (w : CV) (c f : State), w.Xn.length = 48 →
      c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.c + 96#64 →
      c.readReg64 .x2 = g.c + 400#64 →
      Returns g.pl ((c.readReg64 .x0 ↦ₛ y) ∗ bytesIn false (c.readReg64 .x1) w.HT ∗
        bytesIn false (c.readReg64 .x2) (w.Xn.take l))
        (((g.c + 400#64 + BitVec.ofNat 64 l) ↦ₛ w.Xn.drop l) ∗
        (g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗ Rest g q) f →
      Mem g q f.mem { w with X := y } := by
    intro q y w c f hx h0 h1 h2 h
    rw [split q _ w y hx]
    unfold Returns at h
    rwa [h0, h1, h2, bytesIn_false, bytesIn_false] at h
  have B1 := bk q1 y1 w1 _ f1 W1.wf.Xn (by simp [mkS_readGpr, a01]) (by simp [mkS_readGpr, a11])
    (by simp [mkS_readGpr, a21]) P1
  have B2 := bk q2 y2 w2 _ f2 W2.wf.Xn (by simp [mkS_readGpr, a02]) (by simp [mkS_readGpr, a12])
    (by simp [mkS_readGpr, a22]) P2
  have p1 : f1.pc = g.pl.base + BitVec.ofNat 64 ret := by rw [R1.pc]; simp [mkS, l1]
  have p2 : f2.pc = g.pl.base + BitVec.ofNat 64 ret := by rw [R2.pc]; simp [mkS, l2]
  have t1 : f1.sp = g.T := R1.sp
  have t2 : f2.sp = g.T := R2.sp
  have K := cont f1 f2 y1 y2 ly1 ly2 R1.run R2.run R1.code R2.code B1 B2
    (fun j a b => R1.kept j a b) (fun j a b => R2.kept j a b)
  exact oe_congr (by rw [← p1, ← t1]; exact (mkS_self f1).symm)
    (by rw [← p2, ← t2]; exact (mkS_self f2).symm) K

end AesGcmCtGcm.Finish
end

section
/-! # `CRYPTO_gcm128_finish`: the last blocks, the entry and the theorem -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Finish

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable {g : G} {q1 q2 : Q}

theorem ex_cmp32_w (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, hn]

theorem rd32 (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) :
    (mkS s0 pc r sp ps m v).readReg32 .x1 = (r 1#5).truncate 32 := rfl

/-- Offset `0xf784`: write the length block at `Xn + k` and hash `k + 16` bytes. -/
theorem hash (H : Hyp g q1 q2) (k : Nat) (hk : k = 0 ∨ k = 16 ∨ k = 32)
    (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (a1 : r1 24#5 = g.c + 64#64) (a2 : r2 24#5 = g.c + 64#64)
    (b1 : r1 25#5 = g.c + 400#64) (b2 : r2 25#5 = g.c + 400#64)
    (c1 : r1 26#5 = g.c + 96#64) (c2 : r2 26#5 = g.c + 96#64)
    (d1 : r1 4#5 = BitVec.ofNat 64 k) (d2 : r2 4#5 = BitVec.ofNat 64 k)
    (e1 : r1 3#5 = BitVec.ofNat 64 (k + 16)) (e2 : r2 3#5 = BitVec.ofNat 64 (k + 16)) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xf784) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xf784) r2 g.T ps2 m2 v2) := by
  have c0 : ∀ x : BitVec 64, x + 0x8#64 = x + 8#64 := fun _ => rfl
  have e8 : g.c + 400#64 + BitVec.ofNat 64 k + 8#64 =
      g.c + 400#64 + BitVec.ofNat 64 (k + 8) := by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add]
  refine ga H 0xf784 run1 run2 C1 C2
    (ex_add_shift0 0#5 25#5 4#5 (by decide) (by decide) (by decide))
    (ex_add_shift0 0#5 25#5 4#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, b1, b2, d1, d2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf788 run1 run2 C1 C2 (ex_mov 2#5 25#5 (by decide) (by decide))
    (ex_mov 2#5 25#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, b1, b2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf78c run1 run2 C1 C2 (ex_rev 21#5 21#5 (by decide) (by decide))
    (ex_rev 21#5 21#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  generalize Arm64.rev64 (r1 21#5) = y1
  generalize Arm64.rev64 (r2 21#5) = y2
  have A1 := wr_Xn M1 W1.wf.Xn k (by omega) y1
  have A2 := wr_Xn M2 W2.wf.Xn k (by omega) y2
  refine ga H 0xf790 run1 run2 C1 C2
    (ex_str_regx 21#5 25#5 4#5 (by decide) (by decide) (by decide) (by
      simp only [upd_apply, BitVec.reduceEq, if_false, b1, d1]; exact A1.1))
    (ex_str_regx 21#5 25#5 4#5 (by decide) (by decide) (by decide) (by
      simp only [upd_apply, BitVec.reduceEq, if_false, b2, d2]; exact A2.1))
    (by simp [leakedValues, evalAddrMode, extendVal, upd, b1, b2, d1, d2]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, b1, b2, d1, d2,
    mkS_mem] at C1 C2 ⊢
  obtain ⟨_, z1, lz1, N1⟩ := A1
  obtain ⟨_, z2, lz2, N2⟩ := A2
  generalize m1.write64 (g.c + 400#64 + BitVec.ofNat 64 k) y1 = n1 at N1 C1 ⊢
  generalize m2.write64 (g.c + 400#64 + BitVec.ofNat 64 k) y2 = n2 at N2 C2 ⊢
  replace W1 := W1.setXn z1 lz1
  replace W2 := W2.setXn z2 lz2
  generalize ({ w1 with Xn := z1 } : CV) = u1 at N1 W1
  generalize ({ w2 with Xn := z2 } : CV) = u2 at N2 W2
  refine ga H 0xf794 run1 run2 C1 C2 (ex_mov 1#5 26#5 (by decide) (by decide))
    (ex_mov 1#5 26#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, c1, c2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf798 run1 run2 C1 C2 (ex_rev 20#5 20#5 (by decide) (by decide))
    (ex_rev 20#5 20#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  generalize Arm64.rev64 (r1 20#5) = t1
  generalize Arm64.rev64 (r2 20#5) = t2
  have B1 := wr_Xn N1 W1.wf.Xn (k + 8) (by omega) t1
  have B2 := wr_Xn N2 W2.wf.Xn (k + 8) (by omega) t2
  refine ga H 0xf79c run1 run2 C1 C2
    (ex_str64_gpr 20#5 0#5 (by decide) (by decide) 0x8#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c0, e8]; exact B1.1))
    (ex_str64_gpr 20#5 0#5 (by decide) (by decide) 0x8#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c0, e8]; exact B2.1))
    (by simp [leakedValues, evalAddrMode, upd]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, c0, e8, mkS_mem] at C1 C2 ⊢
  obtain ⟨_, p1, lp1, O1⟩ := B1
  obtain ⟨_, p2, lp2, O2⟩ := B2
  generalize n1.write64 (g.c + 400#64 + BitVec.ofNat 64 (k + 8)) t1 = o1 at O1 C1 ⊢
  generalize n2.write64 (g.c + 400#64 + BitVec.ofNat 64 (k + 8)) t2 = o2 at O2 C2 ⊢
  replace W1 := W1.setXn p1 lp1
  replace W2 := W2.setXn p2 lp2
  generalize ({ u1 with Xn := p1 } : CV) = x1 at O1 W1
  generalize ({ u2 with Xn := p2 } : CV) = x2 at O2 W2
  refine ga H 0xf7a0 run1 run2 C1 C2 (ex_mov 0#5 24#5 (by decide) (by decide))
    (ex_mov 0#5 24#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a1, a2, mkS_mem] at C1 C2 ⊢
  have F1 := rd_fns O1
  have F2 := rd_fns O2
  have gh1 := W1.gh.trans H.h1.ok.gh
  have gh2 := W2.gh.trans H.h2.ok.gh
  have c168 : (0x168#64 : BitVec 64) = 360#64 := rfl
  refine ga H 0xf7a4 run1 run2 C1 C2
    (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 0x168#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r19, c168]; exact F1.1.2))
    (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 0x168#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r19, c168]; exact F2.1.2))
    (by simp [leakedValues, evalAddrMode, upd, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19, c168, F1.1.1, F2.1.1,
    gh1, gh2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7a8 run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 4#5 (by decide))
    (ex_blr _ _ _ _ _ _ _ _ 4#5 (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ghash_at H 0xf7ac (k + 16) (by omega) (by omega) (by omega) x1 x2 W1 W2 sb1 sb2 run1
    run2 _ _ _ _ o1 o2 v1 v2 C1 C2 O1 O2 (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd, e1]) (by simp [upd, e2])
    (by simp [upd]) (by simp [upd]) ?_
  intro f1 f2 s1 s2 ls1 ls2 h1 h2 D1 D2 R1 R2 K1 K2
  have G1 : Regs g q1 f1.regs.regs := Regs.kept (by
    repeat' first
      | exact g1
      | refine Regs.upd ?_ _ _ (by decide)) K1
  have G2 : Regs g q2 f2.regs.regs := Regs.kept (by
    repeat' first
      | exact g2
      | refine Regs.upd ?_ _ _ (by decide)) K2
  exact finale H _ _ (W1.setX s1 ls1) (W2.setX s2 ls2) f1 f2 h1 h2 _ _ _ _ _ _ _ _ D1 D2 R1 R2
    G1 G2 (by rw [K1 _ (by decide) (by decide)]; simp [upd, a1])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd, a2])

/-- Offset `0xf77c`: the length block is the first block of `Xn`. -/
theorem fresh (H : Hyp g q1 q2) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (a1 : r1 24#5 = g.c + 64#64) (a2 : r2 24#5 = g.c + 64#64)
    (b1 : r1 25#5 = g.c + 400#64) (b2 : r2 25#5 = g.c + 400#64)
    (c1 : r1 26#5 = g.c + 96#64) (c2 : r2 26#5 = g.c + 96#64) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xf77c) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xf77c) r2 g.T ps2 m2 v2) := by
  refine ga H 0xf77c run1 run2 C1 C2 (ex_movz64 3#5 (by decide) 0x10#16)
    (ex_movz64 3#5 (by decide) 0x10#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf780 run1 run2 C1 C2 (ex_movz64 4#5 (by decide) 0#16)
    (ex_movz64 4#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  exact hash H 0 (Or.inl rfl) w1 w2 W1 W2 sb1 sb2 run1 run2 _ _ _ _ m1 m2 v1 v2 C1 C2 M1 M2
    (by repeat' first
          | exact g1
          | refine Regs.upd ?_ _ _ (by decide))
    (by repeat' first
          | exact g2
          | refine Regs.upd ?_ _ _ (by decide))
    (by simp [upd, a1]) (by simp [upd, a2]) (by simp [upd, b1]) (by simp [upd, b2])
    (by simp [upd, c1]) (by simp [upd, c2]) (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd])

/-- Offset `0xf768`: no partial message block. -/
theorem noMres (H : Hyp g q1 q2) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (a1 : r1 0#5 = g.c) (a2 : r2 0#5 = g.c) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xf768) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xf768) r2 g.T ps2 m2 v2) := by
  have R1 := (rd_res M1 W1.wf.mres W1.wf.ares).2
  have R2 := (rd_res M2 W2.wf.mres W2.wf.ares).2
  have ear : w1.ares = w2.ares := by rw [W1.ares, W2.ares]; exact H.pub.2.2.2
  have e32 : m2.read32 (g.c + 380#64) = m1.read32 (g.c + 380#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [R1.2, R2.2, ear]
  have c17c : (0x17c#64 : BitVec 64) = 380#64 := rfl
  refine ga H 0xf768 run1 run2 C1 C2
    (ex_ldrw 0#5 0#5 (by decide) (by decide) 0x17c#64 (by rw [a1, c17c]; exact R1.1))
    (ex_ldrw 0#5 0#5 (by decide) (by decide) 0x17c#64 (by rw [a2, c17c]; exact R2.1))
    (by simp [leakedValues, evalAddrMode, a1, a2]) fun C1 C2 => ?_
  simp only [pc4, a1, a2, c17c, e32, mkS_mem] at C1 C2 ⊢
  generalize m1.read32 (g.c + 380#64) = x
  refine ga H 0xf76c run1 run2 C1 C2 (ex_cbzW true 0#5 (by decide) 0x84#64)
    (ex_cbzW true 0#5 (by decide) 0x84#64) rfl fun C1 C2 => ?_
  simp only [upd_apply, if_true, mkS_mem] at C1 C2 ⊢
  by_cases h : ((decide ((x.zeroExtend 64).truncate 32 = 0#32) != true) = true)
  rotate_left
  · rw [if_neg h, pc4]
    refine ga H 0xf770 run1 run2 C1 C2
      (ex_add_imm 25#5 19#5 (by decide) (by decide) 0x190#12)
      (ex_add_imm 25#5 19#5 (by decide) (by decide) 0x190#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
      show (0x190#12).zeroExtend 64 = 400#64 from rfl, mkS_mem] at C1 C2 ⊢
    refine ga H 0xf774 run1 run2 C1 C2
      (ex_add_imm 26#5 19#5 (by decide) (by decide) 0x060#12)
      (ex_add_imm 26#5 19#5 (by decide) (by decide) 0x060#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
      show (0x060#12).zeroExtend 64 = 96#64 from rfl, mkS_mem] at C1 C2 ⊢
    refine ga H 0xf778 run1 run2 C1 C2
      (ex_add_imm 24#5 19#5 (by decide) (by decide) 0x040#12)
      (ex_add_imm 24#5 19#5 (by decide) (by decide) 0x040#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
      show (0x040#12).zeroExtend 64 = 64#64 from rfl, mkS_mem] at C1 C2 ⊢
    exact fresh H w1 w2 W1 W2 sb1 sb2 run1 run2 _ _ _ _ m1 m2 v1 v2 C1 C2 M1 M2
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
      (by simp [upd])
  rw [if_pos h, br_to _ 0x84#64 0xf76c 0xf7f0 (by decide)]
  have F1 := rd_fns M1
  have F2 := rd_fns M2
  have gm1 := W1.gm.trans H.h1.ok.gm
  have gm2 := W2.gm.trans H.h2.ok.gm
  have c170 : (0x170#64 : BitVec 64) = 368#64 := rfl
  refine ga H 0xf7f0 run1 run2 C1 C2
    (ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) 0x170#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r19, c170]; exact F1.2.2))
    (ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) 0x170#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r19, c170]; exact F2.2.2))
    (by simp [leakedValues, evalAddrMode, upd, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19, c170, F1.2.1, F2.2.1,
    gm1, gm2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7f4 run1 run2 C1 C2
    (ex_add_imm 26#5 19#5 (by decide) (by decide) 0x060#12)
    (ex_add_imm 26#5 19#5 (by decide) (by decide) 0x060#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7f8 run1 run2 C1 C2
    (ex_add_imm 24#5 19#5 (by decide) (by decide) 0x040#12)
    (ex_add_imm 24#5 19#5 (by decide) (by decide) 0x040#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
    show (0x040#12).zeroExtend 64 = 64#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf7fc run1 run2 C1 C2 (ex_mov 1#5 26#5 (by decide) (by decide))
    (ex_mov 1#5 26#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf800 run1 run2 C1 C2 (ex_mov 0#5 24#5 (by decide) (by decide))
    (ex_mov 0#5 24#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf804 run1 run2 C1 C2
    (ex_add_imm 25#5 19#5 (by decide) (by decide) 0x190#12)
    (ex_add_imm 25#5 19#5 (by decide) (by decide) 0x190#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
    show (0x190#12).zeroExtend 64 = 400#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf808 run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide))
    (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine gmult_at H 0xf80c w1 w2 W1 W2 sb1 sb2 run1 run2 _ _ _ _ m1 m2 v1 v2 C1 C2 M1 M2
    (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd]) ?_
  intro f1 f2 s1 s2 ls1 ls2 h1 h2 D1 D2 O1 O2 K1 K2
  refine ga H 0xf80c h1 h2 D1 D2 (ex_b 0xffffffffffffff70#64) (ex_b 0xffffffffffffff70#64) rfl
    fun D1 D2 => ?_
  rw [br_to _ 0xffffffffffffff70#64 0xf80c 0xf77c (by decide)]
  rw [mkS_mem] at D1 D2
  have G1 : Regs g q1 f1.regs.regs := Regs.kept (by
    repeat' first
      | exact g1
      | refine Regs.upd ?_ _ _ (by decide)) K1
  have G2 : Regs g q2 f2.regs.regs := Regs.kept (by
    repeat' first
      | exact g2
      | refine Regs.upd ?_ _ _ (by decide)) K2
  exact fresh H _ _ (W1.setX s1 ls1) (W2.setX s2 ls2) f1 f2 h1 h2 _ _ _ _ _ _ _ _ D1 D2 O1 O2
    G1 G2 (by rw [K1 _ (by decide) (by decide)]; simp [upd])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd])
    (by rw [K1 _ (by decide) (by decide)]; simp [upd])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd])
    (by rw [K1 _ (by decide) (by decide)]; simp [upd])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd])

/-- Offset `0xf848`: the partial blocks fill `Xn`; hash all 48 bytes. -/
theorem full (H : Hyp g q1 q2) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (t1 t2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (z1 z2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 t1) (g2 : Regs g q2 t2)
    (b1 : t1 25#5 = g.c + 400#64) (b2 : t2 25#5 = g.c + 400#64) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xf848) t1 g.T ps1 m1 z1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xf848) t2 g.T ps2 m2 z2) := by
  have F1 := rd_fns M1
  have F2 := rd_fns M2
  have gh1 := W1.gh.trans H.h1.ok.gh
  have gh2 := W2.gh.trans H.h2.ok.gh
  have c168 : (0x168#64 : BitVec 64) = 360#64 := rfl
  refine ga H 0xf848 run1 run2 C1 C2
    (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 0x168#64 (by
      rw [g1.r19, c168]; exact F1.1.2))
    (ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) 0x168#64 (by
      rw [g2.r19, c168]; exact F2.1.2))
    (by simp [leakedValues, evalAddrMode, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, g1.r19, g2.r19, c168, F1.1.1, F2.1.1, gh1, gh2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf84c run1 run2 C1 C2
    (ex_add_imm 26#5 19#5 (by decide) (by decide) 0x060#12)
    (ex_add_imm 26#5 19#5 (by decide) (by decide) 0x060#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf850 run1 run2 C1 C2
    (ex_add_imm 24#5 19#5 (by decide) (by decide) 0x040#12)
    (ex_add_imm 24#5 19#5 (by decide) (by decide) 0x040#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
    show (0x040#12).zeroExtend 64 = 64#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf854 run1 run2 C1 C2 (ex_mov 1#5 26#5 (by decide) (by decide))
    (ex_mov 1#5 26#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf858 run1 run2 C1 C2 (ex_mov 0#5 24#5 (by decide) (by decide))
    (ex_mov 0#5 24#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf85c run1 run2 C1 C2 (ex_mov 2#5 25#5 (by decide) (by decide))
    (ex_mov 2#5 25#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, b1, b2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf860 run1 run2 C1 C2 (ex_movz64 3#5 (by decide) 0x30#16)
    (ex_movz64 3#5 (by decide) 0x30#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf864 run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 4#5 (by decide))
    (ex_blr _ _ _ _ _ _ _ _ 4#5 (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ghash_at H 0xf868 48 (by omega) (by omega) (by omega) w1 w2 W1 W2 sb1 sb2 run1
    run2 _ _ _ _ m1 m2 _ _ C1 C2 M1 M2 (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd]) (by simp [upd]) ?_
  intro h1f h2f s1 s2 ls1 ls2 h1 h2 E1 E2 R1 R2 K1 K2
  refine ga H 0xf868 h1 h2 E1 E2 (ex_b 0xffffffffffffff14#64) (ex_b 0xffffffffffffff14#64)
    rfl fun E1 E2 => ?_
  rw [br_to _ 0xffffffffffffff14#64 0xf868 0xf77c (by decide)]
  rw [mkS_mem] at E1 E2
  have J1 : Regs g q1 h1f.regs.regs := Regs.kept (by
    repeat' first
      | exact g1
      | refine Regs.upd ?_ _ _ (by decide)) K1
  have J2 : Regs g q2 h2f.regs.regs := Regs.kept (by
    repeat' first
      | exact g2
      | refine Regs.upd ?_ _ _ (by decide)) K2
  exact fresh H _ _ (W1.setX s1 ls1) (W2.setX s2 ls2) h1f h2f h1 h2 _ _ _ _ _ _ _ _ E1 E2
    R1 R2 J1 J2 (by rw [K1 _ (by decide) (by decide)]; simp [upd])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd])
    (by rw [K1 _ (by decide) (by decide)]; simp [upd, b1])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd, b2])
    (by rw [K1 _ (by decide) (by decide)]; simp [upd])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd])

/-- Offset `0xf810`: a partial message block of `n` bytes in `Xn`. -/
theorem withMres (H : Hyp g q1 q2) (hn0 : g.n ≠ 0) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (a1 : r1 0#5 = g.c) (a2 : r2 0#5 = g.c)
    (b1 : r1 2#5 = BitVec.ofNat 64 g.n) (b2 : r2 2#5 = BitVec.ofNat 64 g.n) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xf810) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xf810) r2 g.T ps2 m2 v2) := by
  have hP := placeable H.env
  have n48 : g.n < 48 := by rw [← H.h1.n]; exact H.h1.ok.mres
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = (g.n + 15) / 16 * 16 := ⟨_, rfl⟩
  have bb : g.n ≤ b ∧ b ≤ 48 ∧ b % 16 = 0 ∧ 16 ≤ b := by omega
  have ew : ∀ x : BitVec 32, x.toNat < 2 ^ 32 → x.zeroExtend 64 = BitVec.ofNat 64 x.toNat := by
    intro x _
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have tr : ∀ k : Nat, k < 2 ^ 32 → (BitVec.ofNat 64 k).truncate 32 = BitVec.ofNat 32 k := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have ze : ∀ k : Nat, k < 2 ^ 32 → (BitVec.ofNat 32 k).zeroExtend 64 = BitVec.ofNat 64 k := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have add15 : ((BitVec.ofNat 64 g.n).truncate 32 + (0x00f#12).zeroExtend 32).zeroExtend 64 =
      BitVec.ofNat 64 (g.n + 15) := by
    rw [tr g.n (by omega), show (0x00f#12).zeroExtend 32 = BitVec.ofNat 32 15 from rfl,
      ← BitVec.ofNat_add, ze _ (by omega)]
  have andm : ((BitVec.ofNat 64 (g.n + 15)).truncate 32 &&&
      (0xfffffff0fffffff0#64).truncate 32).zeroExtend 64 = BitVec.ofNat 64 b := by
    have key : ∀ k : Nat, k < 63 → (BitVec.ofNat 32 k &&& 0xfffffff0#32) =
        BitVec.ofNat 32 (k / 16 * 16) := by
      intro k hk; interval_cases k <;> decide
    rw [tr _ (by omega), show (0xfffffff0fffffff0#64).truncate 32 = 0xfffffff0#32 from rfl,
      key _ (by omega), ze _ (by omega), ← hb]
  refine ga H 0xf810 run1 run2 C1 C2 (ex_add_imm32 4#5 2#5 (by decide) (by decide) 0x00f#12)
    (ex_add_imm32 4#5 2#5 (by decide) (by decide) 0x00f#12) rfl fun C1 C2 => ?_
  simp only [pc4, b1, b2, add15, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf814 run1 run2 C1 C2
    (ex_add_imm 25#5 0#5 (by decide) (by decide) 0x190#12)
    (ex_add_imm 25#5 0#5 (by decide) (by decide) 0x190#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a1, a2,
    show (0x190#12).zeroExtend 64 = 400#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf818 run1 run2 C1 C2
    (ex_and32i 24#5 4#5 (by decide) (by decide) 0xfffffff0fffffff0#64)
    (ex_and32i 24#5 4#5 (by decide) (by decide) 0xfffffff0fffffff0#64) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, andm, mkS_mem] at C1 C2 ⊢
  have euxt : ((BitVec.ofNat 64 g.n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 g.n := by
    rw [tr _ (by omega), ze _ (by omega)]
  refine ga H 0xf81c run1 run2 C1 C2
    (ex_add_uxtw 0#5 25#5 2#5 (by decide) (by decide) (by decide))
    (ex_add_uxtw 0#5 25#5 2#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, b1, b2, euxt,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xf820 run1 run2 C1 C2 (ex_movz32' 1#5 (by decide) 0#16)
    (ex_movz32' 1#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  have esub : ((BitVec.ofNat 64 b).truncate 32 - (BitVec.ofNat 64 g.n).truncate 32).zeroExtend 64
      = BitVec.ofNat 64 (b - g.n) := by
    rw [tr _ (by omega), tr _ (by omega),
      show BitVec.ofNat 32 b - BitVec.ofNat 32 g.n = BitVec.ofNat 32 (b - g.n) by
        rw [show BitVec.ofNat 32 b = BitVec.ofNat 32 (b - g.n) + BitVec.ofNat 32 g.n by
          rw [← BitVec.ofNat_add]; congr 1; omega]
        exact BitVec.add_sub_cancel _ _,
      ze _ (by omega)]
  refine ga H 0xf824 run1 run2 C1 C2
    (ex_sub32 2#5 24#5 2#5 (by decide) (by decide) (by decide))
    (ex_sub32 2#5 24#5 2#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, b1, b2, esub,
    mkS_mem] at C1 C2 ⊢
  -- bl memset
  have hrel : T.relocAt? 0xf828 =
      some { off := 0xf828, kind := .call26, sym := "memset" } := by decide +kernel
  have htgt : T.target g.pl { off := 0xf828, kind := .call26, sym := "memset" } =
      g.pl.ρ "memset" := target_extern rfl rfl (by decide +kernel)
  have hw : T.wordAt 0xf828 = 0x94000000#32 := by
    rw [show T.wordAt 0xf828 = w_CRYPTO_gcm128_finish[63] from
      wordAt_of_slice s_CRYPTO_gcm128_finish 63 (by decide)]
    rfl
  have fb : ∀ m : Memory, (P g.pl g.ex).CodeLoaded m → (P g.pl g.ex).fetchMem m
      (g.pl.base + BitVec.ofNat 64 0xf828) = some (.bl (T.target g.pl
        { off := 0xf828, kind := .call26, sym := "memset" } -
        (g.pl.base + BitVec.ofNat 64 0xf828))) := fun m h =>
    fetch_bl hP h hrel rfl (by decide +kernel) hw
  refine rstep H.stop run1 run2 (fb _ C1) (fb _ C2) rfl ?_
  rw [ex_bl, ex_bl, htgt, add_sub_self', pc4]
  have hmem : "memset" ∈ opensslDebianAesGcmCtText.externs := by decide +kernel
  have hs : HookSat g.ex "memset" VerifiedLibraries.Musl.cryptoMemsetSpec := memsetOk H.env
  -- the memory split around the bytes cleared
  have split : ∀ (q : Q) (m : Memory) (w : CV), w.Xn.length = 48 → Mem g q m w →
      (m ⊨ (((g.c + 400#64 + BitVec.ofNat 64 g.n) ↦ₛ (w.Xn.drop g.n).take (b - g.n)) ∗
        stackFrameAt g.T 4096) ∗ (((g.c + 400#64) ↦ₛ w.Xn.take g.n) ∗
        ((g.c + 400#64 + BitVec.ofNat 64 b) ↦ₛ w.Xn.drop b) ∗
        ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗
        ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗
        ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key)) ∗ lib.dataInit g.pl ∗
        Slots g q ∗ bytesIn g.roK g.kp q.ks ∗ Tg g q ∗ q.F)) ∧
      ∀ m' : Memory, (m' ⊨ (((g.c + 400#64 + BitVec.ofNat 64 g.n) ↦ₛ
        List.replicate (b - g.n) 0#8) ∗
        stackFrameAt g.T 4096) ∗ (((g.c + 400#64) ↦ₛ w.Xn.take g.n) ∗
        ((g.c + 400#64 + BitVec.ofNat 64 b) ↦ₛ w.Xn.drop b) ∗
        ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗
        ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗
        ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key)) ∗ lib.dataInit g.pl ∗
        Slots g q ∗ bytesIn g.roK g.kp q.ks ∗ Tg g q ∗ q.F)) →
        Mem g q m' { w with Xn := w.Xn.take g.n ++ (List.replicate (b - g.n) 0#8 ++
          w.Xn.drop b) } := by
    intro q m w hx M
    have l1 : (w.Xn.take g.n).length = g.n := by rw [List.length_take]; omega
    have l2 : ((w.Xn.drop g.n).take (b - g.n)).length = b - g.n := by
      rw [List.length_take, List.length_drop]; omega
    have eadd : g.c + 400#64 + BitVec.ofNat 64 g.n + BitVec.ofNat 64 (b - g.n) =
        g.c + 400#64 + BitVec.ofNat 64 b := by
      rw [BitVec.add_assoc (g.c + 400#64), ← BitVec.ofNat_add]
      congr 2; omega
    have e3 : ∀ mid : List (BitVec 8), mid.length = b - g.n →
        ((g.c + 400#64) ↦ₛ (w.Xn.take g.n ++ (mid ++ w.Xn.drop b))) =
        (((g.c + 400#64) ↦ₛ w.Xn.take g.n) ∗
          ((g.c + 400#64 + BitVec.ofNat 64 g.n) ↦ₛ mid) ∗
          ((g.c + 400#64 + BitVec.ofNat 64 b) ↦ₛ w.Xn.drop b)) := by
      intro mid hm
      rw [pointsToBytes_append, pointsToBytes_append, l1, hm, eadd]
    have ex : w.Xn = w.Xn.take g.n ++ ((w.Xn.drop g.n).take (b - g.n) ++ w.Xn.drop b) := by
      rw [show w.Xn.drop b = (w.Xn.drop g.n).drop (b - g.n) by
          rw [List.drop_drop]; congr 1; omega,
        List.take_append_drop, List.take_append_drop]
    refine ⟨?_, fun m' M' => ?_⟩
    · have h := split_Xn.mp M
      have e4 := e3 _ l2
      rw [← ex] at e4
      rw [e4] at h
      unfold Rest at h
      exact Satisfies.of_eq h (by simp only [sepConj_assoc]; ac_rfl)
    · rw [split_Xn]
      have e4 := e3 (List.replicate (b - g.n) 0#8) List.length_replicate
      show m' ⊨ ((g.c + 400#64) ↦ₛ (w.Xn.take g.n ++ (List.replicate (b - g.n) 0#8 ++
        w.Xn.drop b))) ∗ _
      rw [e4]
      unfold Rest
      exact Satisfies.of_eq M' (by simp only [sepConj_assoc]; ac_rfl)
  have S1 := split q1 m1 w1 W1.wf.Xn M1
  have S2 := split q2 m2 w2 W2.wf.Xn M2
  have e4096 : stackFrameAt g.T 4096 = memRegion (g.T - BitVec.ofNat 64 4096) 4096 :=
    (region_frame (mkS default 0 (fun _ => 0) g.T default default (fun _ => 0)) 4096 rfl
      (by omega) (by omega)).symm
  have go : ∀ (c : State) (bs : List (BitVec 8)) (m : Memory) (R : SepProp), c.sp = g.T →
      bs.length = b - g.n → c.readReg64 .x0 = g.c + 400#64 + BitVec.ofNat 64 g.n →
      (c.readReg32 .x1).truncate 8 = 0#8 → (c.readReg64 .x2).toNat = b - g.n →
      (m ⊨ (((g.c + 400#64 + BitVec.ofNat 64 g.n) ↦ₛ bs) ∗ stackFrameAt g.T 4096) ∗ R) →
      c.mem = m →
      c.mem ⊨ VerifiedLibraries.Musl.cryptoMemsetSpec.pre
        (g.c + 400#64 + BitVec.ofNat 64 g.n, 0#8, b - g.n) c ∗ R := by
    intro c bs m R hsp hl h0 h1 h2 h e
    rw [e]
    simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
      ProofLib.stackAt, VerifiedLibraries.Musl.externStack, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨h0, h1, h2⟩, ?_⟩
    rw [e4096] at h
    have h' : m ⊨ ((g.c + 400#64 + BitVec.ofNat 64 g.n) ↦ₛ bs) ∗
        (memRegion (g.T - BitVec.ofNat 64 4096) 4096 ∗ R) :=
      Satisfies.of_eq h (by simp only [sepConj_assoc])
    have h2 := sat_sep_mono h' (bytes_entails_memRegion _ bs)
    rw [hl] at h2
    rw [hsp]
    exact h2
  have ln1 : ((w1.Xn.drop g.n).take (b - g.n)).length = b - g.n := by
    rw [List.length_take, List.length_drop, W1.wf.Xn]; omega
  have ln2 : ((w2.Xn.drop g.n).take (b - g.n)).length = b - g.n := by
    rw [List.length_take, List.length_drop, W2.wf.Xn]; omega
  have x2n : (BitVec.ofNat 64 (b - g.n)).toNat = b - g.n := by
    rw [BitVec.toNat_ofNat]; omega
  refine oe_extern H.env "memset" hmem hs H.stop rfl rfl run1 run2 rfl
    (by simpa [State.spAligned] using H.Tal) (by simpa [State.spAligned] using H.Tal)
    (argsEq3 (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]))
    (g.c + 400#64 + BitVec.ofNat 64 g.n, 0#8, b - g.n)
    (g.c + 400#64 + BitVec.ofNat 64 g.n, 0#8, b - g.n) _ _
    (go (mkS sb1 (g.pl.ρ "memset") _ g.T _ m1 _) _ m1 _ rfl ln1
      (by simp [mkS_readGpr, upd]) (by rw [rd32]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; decide)
      (by simp [mkS_readGpr, upd, x2n]) S1.1 rfl)
    (go (mkS sb2 (g.pl.ρ "memset") _ g.T _ m2 _) _ m2 _ rfl ln2
      (by simp [mkS_readGpr, upd]) (by rw [rd32]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; decide)
      (by simp [mkS_readGpr, upd, x2n]) S2.1 rfl) ?_
  intro f hf O1 O2
  have E1 := extern_ret hs hf (by
      rw [mkS_pc, hook_extern (linkOk H.env) "memset" hmem, hf]) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simpa using run1)
    (go (mkS sb1 (g.pl.ρ "memset") _ g.T _ m1 _) _ m1 _ rfl ln1
      (by simp [mkS_readGpr, upd]) (by rw [rd32]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; decide)
      (by simp [mkS_readGpr, upd, x2n]) S1.1 rfl)
    (by simpa [State.spAligned] using H.Tal) (by simpa using C1) O1
  have E2 := extern_ret hs hf (by
      rw [mkS_pc, hook_extern (linkOk H.env) "memset" hmem, hf]) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simpa using run2)
    (go (mkS sb2 (g.pl.ρ "memset") _ g.T _ m2 _) _ m2 _ rfl ln2
      (by simp [mkS_readGpr, upd]) (by rw [rd32]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; decide)
      (by simp [mkS_readGpr, upd, x2n]) S2.1 rfl)
    (by simpa [State.spAligned] using H.Tal) (by simpa using C2) O2
  obtain ⟨q1pc, q1sp, q1run, q1code, q1kept, q1post⟩ := E1
  obtain ⟨q2pc, q2sp, q2run, q2code, q2kept, q2post⟩ := E2
  have post : ∀ (c d : State) (R : SepProp), c.sp = g.T →
      (d.mem ⊨ VerifiedLibraries.Musl.cryptoMemsetSpec.post
        (g.c + 400#64 + BitVec.ofNat 64 g.n, 0#8, b - g.n) c d ∗ R) →
      d.mem ⊨ (((g.c + 400#64 + BitVec.ofNat 64 g.n) ↦ₛ List.replicate (b - g.n) 0#8) ∗
        stackFrameAt g.T 4096) ∗ R := by
    intro c d R hsp h
    simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
      ProofLib.stackAt, VerifiedLibraries.Musl.externStack, sepConj_assoc] at h
    rw [sat_pure_sep] at h
    obtain ⟨_, h⟩ := h
    rw [hsp, ← e4096] at h
    exact Satisfies.of_eq h (by simp only [sepConj_assoc])
  have D1 := S1.2 _ (post _ _ _ rfl q1post)
  have D2 := S2.2 _ (post _ _ _ rfl q2post)
  generalize hf1 : f (mkS sb1 (g.pl.ρ "memset") _ g.T _ m1 _) = f1 at *
  generalize hf2 : f (mkS sb2 (g.pl.ρ "memset") _ g.T _ m2 _) = f2 at *
  have p1 : f1.pc = g.pl.base + BitVec.ofNat 64 0xf82c := by rw [q1pc]; simp [mkS, upd]
  have p2 : f2.pc = g.pl.base + BitVec.ofNat 64 0xf82c := by rw [q2pc]; simp [mkS, upd]
  have s1' : f1.sp = g.T := q1sp
  have s2' : f2.sp = g.T := q2sp
  have k191 : f1.regs.regs 24#5 = BitVec.ofNat 64 b := by
    rw [q1kept _ (by decide) (by decide)]; simp [mkS, upd]
  have k192 : f2.regs.regs 24#5 = BitVec.ofNat 64 b := by
    rw [q2kept _ (by decide) (by decide)]; simp [mkS, upd]
  have k251 : f1.regs.regs 25#5 = g.c + 400#64 := by
    rw [q1kept _ (by decide) (by decide)]; simp [mkS, upd]
  have k252 : f2.regs.regs 25#5 = g.c + 400#64 := by
    rw [q2kept _ (by decide) (by decide)]; simp [mkS, upd]
  have G1 : Regs g q1 f1.regs.regs := Regs.kept (by
    repeat' first
      | exact g1
      | refine Regs.upd ?_ _ _ (by decide)) (fun j a b => q1kept j a b)
  have G2 : Regs g q2 f2.regs.regs := Regs.kept (by
    repeat' first
      | exact g2
      | refine Regs.upd ?_ _ _ (by decide)) (fun j a b => q2kept j a b)
  have lx : ∀ w : CV, w.Xn.length = 48 →
      (w.Xn.take g.n ++ (List.replicate (b - g.n) 0#8 ++ w.Xn.drop b)).length = 48 := by
    intro w h
    simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop, h]
    omega
  replace W1 := W1.setXn _ (lx w1 W1.wf.Xn)
  replace W2 := W2.setXn _ (lx w2 W2.wf.Xn)
  generalize ({ w1 with Xn := w1.Xn.take g.n ++ (List.replicate (b - g.n) 0#8 ++
    w1.Xn.drop b) } : CV) = u1 at D1 W1
  generalize ({ w2 with Xn := w2.Xn.take g.n ++ (List.replicate (b - g.n) 0#8 ++
    w2.Xn.drop b) } : CV) = u2 at D2 W2
  refine oe_congr (t₁ := mkS f1 (g.pl.base + BitVec.ofNat 64 0xf82c) f1.regs.regs g.T
      f1.pstate f1.mem f1.vregs.regs)
    (t₂ := mkS f2 (g.pl.base + BitVec.ofNat 64 0xf82c) f2.regs.regs g.T f2.pstate f2.mem
      f2.vregs.regs) (by rw [← p1, ← s1']; exact (mkS_self f1).symm)
    (by rw [← p2, ← s2']; exact (mkS_self f2).symm) ?_
  generalize f1.regs.regs = t1 at G1 k191 k251 ⊢
  generalize f2.regs.regs = t2 at G2 k192 k252 ⊢
  generalize f1.mem = o1 at D1 q1code ⊢
  generalize f2.mem = o2 at D2 q2code ⊢
  generalize f1.pstate = qs1
  generalize f2.pstate = qs2
  generalize f1.vregs.regs = z1
  generalize f2.vregs.regs = z2
  refine ga H 0xf82c q1run q2run q1code q2code (ex_cmp32_w _ _ _ _ _ _ _ _ 24#5 (by decide) 0x030#12)
    (ex_cmp32_w _ _ _ _ _ _ _ _ 24#5 (by decide) 0x030#12) rfl fun C1 C2 => ?_
  simp only [pc4, k191, k192, tr b (by omega),
    show ((0x030#12 : BitVec 12).zeroExtend 64).truncate 32 = 48#32 from rfl,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xf830 q1run q2run C1 C2 (ex_bcond .EQ 0x18#64) (ex_bcond .EQ 0x18#64) rfl
    fun C1 C2 => ?_
  have hc : (ConditionHolds .EQ (AddWithCarry32 (BitVec.ofNat 32 b) (~~~(48#32)) true).2 =
      true) ↔ b = 48 := by
    have : b = 16 ∨ b = 32 ∨ b = 48 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  simp only [hc, mkS_mem] at C1 C2 ⊢
  by_cases h48 : b = 48
  · rw [if_pos h48, br_to _ 0x18#64 0xf830 0xf848 (by decide)]
    exact full H u1 u2 W1 W2 f1 f2 q1run q2run t1 t2 _ _ o1 o2 z1 z2 C1 C2 D1 D2 G1 G2
      k251 k252
  rw [if_neg h48, pc4]
  have add16 : ((BitVec.ofNat 64 b).truncate 32 + (0x010#12).zeroExtend 32).zeroExtend 64 =
      BitVec.ofNat 64 (b + 16) := by
    rw [tr _ (by omega), show (0x010#12).zeroExtend 32 = BitVec.ofNat 32 16 from rfl,
      ← BitVec.ofNat_add, ze _ (by omega)]
  have emov : ((BitVec.ofNat 64 b).truncate 32).zeroExtend 64 = BitVec.ofNat 64 b := by
    rw [tr _ (by omega), ze _ (by omega)]
  refine ga H 0xf834 q1run q2run C1 C2 (ex_add_imm32 3#5 24#5 (by decide) (by decide) 0x010#12)
    (ex_add_imm32 3#5 24#5 (by decide) (by decide) 0x010#12) rfl fun C1 C2 => ?_
  simp only [pc4, k191, k192, add16, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf838 q1run q2run C1 C2 (ex_mov32 4#5 24#5 (by decide) (by decide))
    (ex_mov32 4#5 24#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, k191, k192, emov, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf83c q1run q2run C1 C2
    (ex_add_imm 26#5 19#5 (by decide) (by decide) 0x060#12)
    (ex_add_imm 26#5 19#5 (by decide) (by decide) 0x060#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, G1.r19, G2.r19,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf840 q1run q2run C1 C2
    (ex_add_imm 24#5 19#5 (by decide) (by decide) 0x040#12)
    (ex_add_imm 24#5 19#5 (by decide) (by decide) 0x040#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, G1.r19, G2.r19,
    show (0x040#12).zeroExtend 64 = 64#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf844 q1run q2run C1 C2 (ex_b 0xffffffffffffff40#64)
    (ex_b 0xffffffffffffff40#64) rfl fun C1 C2 => ?_
  rw [br_to _ 0xffffffffffffff40#64 0xf844 0xf784 (by decide)]
  rw [mkS_mem] at C1 C2
  exact hash H b (by omega) u1 u2 W1 W2 f1 f2 q1run q2run _ _ _ _ o1 o2 _ _ C1 C2 D1 D2
    (by repeat' first
          | exact G1
          | refine Regs.upd ?_ _ _ (by decide))
    (by repeat' first
          | exact G2
          | refine Regs.upd ?_ _ _ (by decide))
    (by simp [upd]) (by simp [upd]) (by simp [upd, k251]) (by simp [upd, k252])
    (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd])

/-- One run at the entry. -/
theorem side {pl : Placement} {c : State} {kp : BitVec 64} {cb ks t : List (BitVec 8)}
    {roK ro : Bool} {F : SepProp}
    (hm : c.mem ⊨ gcmFinishPre pl ((kp, cb, roK, ks), ro, t) c ∗ lib.dataInit pl ∗ F) :
    KsOk ks ∧ (c.readReg64 .x1 ≠ 0 ∧ (c.readReg64 .x2).toNat ≤ 16 →
      t.length = (c.readReg64 .x2).toNat) ∧
    ∃ (v : CV) (o : Nat → BitVec 64), v.Ok pl kp ∧ cb = v.list ∧
      (c.mem ⊨ v.mem (c.readReg64 .x0) ∗
        (((c.sp - 80#64) ↦₆₄ o 0) ∗ ((c.sp - 72#64) ↦₆₄ o 1) ∗ ((c.sp - 64#64) ↦₆₄ o 2) ∗
        ((c.sp - 56#64) ↦₆₄ o 3) ∗ ((c.sp - 48#64) ↦₆₄ o 4) ∗ ((c.sp - 40#64) ↦₆₄ o 5) ∗
        ((c.sp - 32#64) ↦₆₄ o 6) ∗ ((c.sp - 24#64) ↦₆₄ o 7) ∗ ((c.sp - 16#64) ↦₆₄ o 8) ∗
        ((c.sp - 8#64) ↦₆₄ o 9)) ∗ lib.dataInit pl ∗
        stackFrameAt (c.sp - 80#64) 4096 ∗ bytesIn roK kp ks ∗
        (if c.readReg64 .x1 ≠ 0 ∧ (c.readReg64 .x2).toNat ≤ 16 then
          bytesIn ro (c.readReg64 .x1) t else emp) ∗ F) := by
  unfold gcmFinishPre gcmCtx at hm
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨⟨hC, hK⟩, hm⟩ := hm
  obtain ⟨v, hv, rfl⟩ := CV.of_ctx hC
  have key : ∀ (c0 : Prop) [Decidable c0] (n : Nat) (B : SepProp) (R : SepProp),
      (c.mem ⊨ (if c0 then ⌜t.length = n⌝ ∗ B else emp) ∗ R) →
      (c0 → t.length = n) ∧ (c.mem ⊨ (if c0 then B else emp) ∗ R) := by
    intro c0 _ n B R h
    by_cases h0 : c0
    · rw [if_pos h0] at h ⊢
      rw [sepConj_assoc, sat_pure_sep] at h
      exact ⟨fun _ => h.1, h.2⟩
    · rw [if_neg h0] at h ⊢
      exact ⟨fun x => absurd x h0, h⟩
  have hm1 : c.mem ⊨ (if c.readReg64 .x1 ≠ 0 ∧ (c.readReg64 .x2).toNat ≤ 16 then
      ⌜t.length = (c.readReg64 .x2).toNat⌝ ∗ bytesIn ro (c.readReg64 .x1) t else emp) ∗
      ((c.readReg64 .x0 ↦ₛ v.list) ∗ bytesIn roK kp ks ∗ stackFrame c 4176 ∗
        lib.dataInit pl ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨hl, hm2⟩ := key _ _ _ _ hm1
  rw [CV.mem_eq hv.wf, region_frame c 4176 rfl (by omega) (by omega),
    frame_split c.sp 80 4096 4176 rfl rfl (by omega) rfl (by omega), frame80,
    show BitVec.ofNat 64 80 = 80#64 from rfl] at hm2
  generalize (if c.readReg64 .x1 ≠ 0 ∧ (c.readReg64 .x2).toNat ≤ 16 then
    bytesIn ro (c.readReg64 .x1) t else emp) = U at hm2 ⊢
  have hm3 : c.mem ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ∃∗ v8 : BitVec 64, ∃∗ v9 : BitVec 64,
      ((c.sp - 80#64) ↦₆₄ v0) ∗ ((c.sp - 72#64) ↦₆₄ v1) ∗ ((c.sp - 64#64) ↦₆₄ v2) ∗
      ((c.sp - 56#64) ↦₆₄ v3) ∗ ((c.sp - 48#64) ↦₆₄ v4) ∗ ((c.sp - 40#64) ↦₆₄ v5) ∗
      ((c.sp - 32#64) ↦₆₄ v6) ∗ ((c.sp - 24#64) ↦₆₄ v7) ∗ ((c.sp - 16#64) ↦₆₄ v8) ∗
      ((c.sp - 8#64) ↦₆₄ v9)) ∗
      (v.mem (c.readReg64 .x0) ∗ lib.dataInit pl ∗ stackFrameAt (c.sp - 80#64) 4096 ∗
        bytesIn roK kp ks ∗ U ∗ F) := Satisfies.of_eq hm2 (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hm3
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, hm3⟩ := hm3
  refine ⟨hK, hl, v, fun i => [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9].getD i 0#64, hv, rfl,
    Satisfies.of_eq hm3 ?_⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ac_rfl

/-- The ten saves of the prologue. -/
theorem saves {g : G} {q : Q} {m : Memory} {o : Nat → BitVec 64}
    (M : m ⊨ q.v.mem g.c ∗
        (((g.sp - 80#64) ↦₆₄ o 0) ∗ ((g.sp - 72#64) ↦₆₄ o 1) ∗ ((g.sp - 64#64) ↦₆₄ o 2) ∗
        ((g.sp - 56#64) ↦₆₄ o 3) ∗ ((g.sp - 48#64) ↦₆₄ o 4) ∗ ((g.sp - 40#64) ↦₆₄ o 5) ∗
        ((g.sp - 32#64) ↦₆₄ o 6) ∗ ((g.sp - 24#64) ↦₆₄ o 7) ∗ ((g.sp - 16#64) ↦₆₄ o 8) ∗
        ((g.sp - 8#64) ↦₆₄ o 9)) ∗ lib.dataInit g.pl ∗
        stackFrameAt (g.sp - 80#64) 4096 ∗ bytesIn g.roK g.kp q.ks ∗ Tg g q ∗ q.F) :
    (m.canWrite g.T 8 = true ∧ m.canWrite (g.T + 8#64) 8 = true ∧
      m.canWrite (g.T + 16#64) 8 = true ∧ m.canWrite (g.T + 24#64) 8 = true ∧
      m.canWrite (g.T + 32#64) 8 = true ∧ m.canWrite (g.T + 40#64) 8 = true ∧
      m.canWrite (g.T + 48#64) 8 = true ∧ m.canWrite (g.T + 56#64) 8 = true ∧
      m.canWrite (g.T + 64#64) 8 = true ∧ m.canWrite (g.T + 72#64) 8 = true) ∧
    Mem g q ((((((((((m.write64 g.T (q.r0 29#5)).write64 (g.T + 8#64) (q.r0 30#5)).write64
      (g.T + 16#64) (q.r0 19#5)).write64 (g.T + 24#64) (q.r0 20#5)).write64 (g.T + 32#64)
      (q.r0 21#5)).write64 (g.T + 40#64) (q.r0 22#5)).write64 (g.T + 48#64)
      (q.r0 23#5)).write64 (g.T + 56#64) (q.r0 24#5)).write64 (g.T + 64#64)
      (q.r0 25#5)).write64 (g.T + 72#64) (q.r0 26#5)) q.v := by
  have t : ∀ (a b : BitVec 64), b + a = 80#64 → g.T + a = g.sp - b :=
    fun a b h => sub_add_off g.sp 80#64 a b h
  have e : m ⊨ (g.T ↦₆₄ o 0) ∗ ((g.T + 8#64) ↦₆₄ o 1) ∗ ((g.T + 16#64) ↦₆₄ o 2) ∗
      ((g.T + 24#64) ↦₆₄ o 3) ∗ ((g.T + 32#64) ↦₆₄ o 4) ∗ ((g.T + 40#64) ↦₆₄ o 5) ∗
      ((g.T + 48#64) ↦₆₄ o 6) ∗ ((g.T + 56#64) ↦₆₄ o 7) ∗ ((g.T + 64#64) ↦₆₄ o 8) ∗
      ((g.T + 72#64) ↦₆₄ o 9) ∗ (q.v.mem g.c ∗ lib.dataInit g.pl ∗
      stackFrameAt g.T 4096 ∗ bytesIn g.roK g.kp q.ks ∗ Tg g q ∗ q.F) := by
    rw [t 8#64 72#64 (by decide), t 16#64 64#64 (by decide), t 24#64 56#64 (by decide),
      t 32#64 48#64 (by decide), t 40#64 40#64 (by decide), t 48#64 32#64 (by decide),
      t 56#64 24#64 (by decide), t 64#64 16#64 (by decide), t 72#64 8#64 (by decide),
      show g.T = g.sp - 80#64 from rfl]
    exact Satisfies.of_eq M (by simp only [sepConj_assoc]; ac_rfl)
  obtain ⟨R, hR⟩ : ∃ R : SepProp, R = (q.v.mem g.c ∗ lib.dataInit g.pl ∗
      stackFrameAt g.T 4096 ∗ bytesIn g.roK g.kp q.ks ∗ Tg g q ∗ q.F) := ⟨_, rfl⟩
  rw [← hR] at e
  generalize hT : g.T = T at e ⊢
  generalize o 0 = o0, o 1 = o1, o 2 = o2, o 3 = o3, o 4 = o4, o 5 = o5, o 6 = o6, o 7 = o7,
    o 8 = o8, o 9 = o9 at e
  have cw : ∀ (x w : BitVec 64) (R : SepProp), (m ⊨ (x ↦₆₄ w) ∗ R) → m.canWrite x 8 = true :=
    fun x w R h => (sat64_read h).2.2
  refine ⟨⟨cw _ _ _ e,
    cw (T + 8#64) o1 ((T ↦₆₄ o0) ∗ ((T + 16#64) ↦₆₄ o2) ∗ ((T + 24#64) ↦₆₄ o3) ∗
      ((T + 32#64) ↦₆₄ o4) ∗ ((T + 40#64) ↦₆₄ o5) ∗ ((T + 48#64) ↦₆₄ o6) ∗
      ((T + 56#64) ↦₆₄ o7) ∗ ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R)
      (Satisfies.of_eq e (by ac_rfl)),
    cw (T + 16#64) o2 ((T ↦₆₄ o0) ∗ ((T + 8#64) ↦₆₄ o1) ∗ ((T + 24#64) ↦₆₄ o3) ∗
      ((T + 32#64) ↦₆₄ o4) ∗ ((T + 40#64) ↦₆₄ o5) ∗ ((T + 48#64) ↦₆₄ o6) ∗
      ((T + 56#64) ↦₆₄ o7) ∗ ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R)
      (Satisfies.of_eq e (by ac_rfl)),
    cw (T + 24#64) o3 ((T ↦₆₄ o0) ∗ ((T + 8#64) ↦₆₄ o1) ∗ ((T + 16#64) ↦₆₄ o2) ∗
      ((T + 32#64) ↦₆₄ o4) ∗ ((T + 40#64) ↦₆₄ o5) ∗ ((T + 48#64) ↦₆₄ o6) ∗
      ((T + 56#64) ↦₆₄ o7) ∗ ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R)
      (Satisfies.of_eq e (by ac_rfl)),
    cw (T + 32#64) o4 ((T ↦₆₄ o0) ∗ ((T + 8#64) ↦₆₄ o1) ∗ ((T + 16#64) ↦₆₄ o2) ∗
      ((T + 24#64) ↦₆₄ o3) ∗ ((T + 40#64) ↦₆₄ o5) ∗ ((T + 48#64) ↦₆₄ o6) ∗
      ((T + 56#64) ↦₆₄ o7) ∗ ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R)
      (Satisfies.of_eq e (by ac_rfl)),
    cw (T + 40#64) o5 ((T ↦₆₄ o0) ∗ ((T + 8#64) ↦₆₄ o1) ∗ ((T + 16#64) ↦₆₄ o2) ∗
      ((T + 24#64) ↦₆₄ o3) ∗ ((T + 32#64) ↦₆₄ o4) ∗ ((T + 48#64) ↦₆₄ o6) ∗
      ((T + 56#64) ↦₆₄ o7) ∗ ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R)
      (Satisfies.of_eq e (by ac_rfl)),
    cw (T + 48#64) o6 ((T ↦₆₄ o0) ∗ ((T + 8#64) ↦₆₄ o1) ∗ ((T + 16#64) ↦₆₄ o2) ∗
      ((T + 24#64) ↦₆₄ o3) ∗ ((T + 32#64) ↦₆₄ o4) ∗ ((T + 40#64) ↦₆₄ o5) ∗
      ((T + 56#64) ↦₆₄ o7) ∗ ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R)
      (Satisfies.of_eq e (by ac_rfl)),
    cw (T + 56#64) o7 ((T ↦₆₄ o0) ∗ ((T + 8#64) ↦₆₄ o1) ∗ ((T + 16#64) ↦₆₄ o2) ∗
      ((T + 24#64) ↦₆₄ o3) ∗ ((T + 32#64) ↦₆₄ o4) ∗ ((T + 40#64) ↦₆₄ o5) ∗
      ((T + 48#64) ↦₆₄ o6) ∗ ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R)
      (Satisfies.of_eq e (by ac_rfl)),
    cw (T + 64#64) o8 ((T ↦₆₄ o0) ∗ ((T + 8#64) ↦₆₄ o1) ∗ ((T + 16#64) ↦₆₄ o2) ∗
      ((T + 24#64) ↦₆₄ o3) ∗ ((T + 32#64) ↦₆₄ o4) ∗ ((T + 40#64) ↦₆₄ o5) ∗
      ((T + 48#64) ↦₆₄ o6) ∗ ((T + 56#64) ↦₆₄ o7) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R)
      (Satisfies.of_eq e (by ac_rfl)),
    cw (T + 72#64) o9 ((T ↦₆₄ o0) ∗ ((T + 8#64) ↦₆₄ o1) ∗ ((T + 16#64) ↦₆₄ o2) ∗
      ((T + 24#64) ↦₆₄ o3) ∗ ((T + 32#64) ↦₆₄ o4) ∗ ((T + 40#64) ↦₆₄ o5) ∗
      ((T + 48#64) ↦₆₄ o6) ∗ ((T + 56#64) ↦₆₄ o7) ∗ ((T + 64#64) ↦₆₄ o8) ∗ R)
      (Satisfies.of_eq e (by ac_rfl))⟩, ?_⟩
  have n0 := sat64_write e (q.r0 29#5)
  have n1 := sat64_write (a := T + 8#64) (v := o1) (F := (T ↦₆₄ q.r0 29#5) ∗
    ((T + 16#64) ↦₆₄ o2) ∗ ((T + 24#64) ↦₆₄ o3) ∗ ((T + 32#64) ↦₆₄ o4) ∗
    ((T + 40#64) ↦₆₄ o5) ∗ ((T + 48#64) ↦₆₄ o6) ∗ ((T + 56#64) ↦₆₄ o7) ∗
    ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R) (Satisfies.of_eq n0 (by ac_rfl))
    (q.r0 30#5)
  have n2 := sat64_write (a := T + 16#64) (v := o2) (F := (T ↦₆₄ q.r0 29#5) ∗
    ((T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((T + 24#64) ↦₆₄ o3) ∗ ((T + 32#64) ↦₆₄ o4) ∗
    ((T + 40#64) ↦₆₄ o5) ∗ ((T + 48#64) ↦₆₄ o6) ∗ ((T + 56#64) ↦₆₄ o7) ∗
    ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R) (Satisfies.of_eq n1 (by ac_rfl))
    (q.r0 19#5)
  have n3 := sat64_write (a := T + 24#64) (v := o3) (F := (T ↦₆₄ q.r0 29#5) ∗
    ((T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((T + 32#64) ↦₆₄ o4) ∗
    ((T + 40#64) ↦₆₄ o5) ∗ ((T + 48#64) ↦₆₄ o6) ∗ ((T + 56#64) ↦₆₄ o7) ∗
    ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R) (Satisfies.of_eq n2 (by ac_rfl))
    (q.r0 20#5)
  have n4 := sat64_write (a := T + 32#64) (v := o4) (F := (T ↦₆₄ q.r0 29#5) ∗
    ((T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((T + 16#64) ↦₆₄ q.r0 19#5) ∗
    ((T + 24#64) ↦₆₄ q.r0 20#5) ∗
    ((T + 40#64) ↦₆₄ o5) ∗ ((T + 48#64) ↦₆₄ o6) ∗ ((T + 56#64) ↦₆₄ o7) ∗
    ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R) (Satisfies.of_eq n3 (by ac_rfl))
    (q.r0 21#5)
  have n5 := sat64_write (a := T + 40#64) (v := o5) (F := (T ↦₆₄ q.r0 29#5) ∗
    ((T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((T + 16#64) ↦₆₄ q.r0 19#5) ∗
    ((T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((T + 32#64) ↦₆₄ q.r0 21#5) ∗
    ((T + 48#64) ↦₆₄ o6) ∗ ((T + 56#64) ↦₆₄ o7) ∗
    ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R) (Satisfies.of_eq n4 (by ac_rfl))
    (q.r0 22#5)
  have n6 := sat64_write (a := T + 48#64) (v := o6) (F := (T ↦₆₄ q.r0 29#5) ∗
    ((T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((T + 16#64) ↦₆₄ q.r0 19#5) ∗
    ((T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((T + 32#64) ↦₆₄ q.r0 21#5) ∗
    ((T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((T + 56#64) ↦₆₄ o7) ∗
    ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R) (Satisfies.of_eq n5 (by ac_rfl))
    (q.r0 23#5)
  have n7 := sat64_write (a := T + 56#64) (v := o7) (F := (T ↦₆₄ q.r0 29#5) ∗
    ((T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((T + 16#64) ↦₆₄ q.r0 19#5) ∗
    ((T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((T + 32#64) ↦₆₄ q.r0 21#5) ∗
    ((T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((T + 48#64) ↦₆₄ q.r0 23#5) ∗
    ((T + 64#64) ↦₆₄ o8) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R) (Satisfies.of_eq n6 (by ac_rfl))
    (q.r0 24#5)
  have n8 := sat64_write (a := T + 64#64) (v := o8) (F := (T ↦₆₄ q.r0 29#5) ∗
    ((T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((T + 16#64) ↦₆₄ q.r0 19#5) ∗
    ((T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((T + 32#64) ↦₆₄ q.r0 21#5) ∗
    ((T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((T + 48#64) ↦₆₄ q.r0 23#5) ∗
    ((T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((T + 72#64) ↦₆₄ o9) ∗ R) (Satisfies.of_eq n7 (by ac_rfl))
    (q.r0 25#5)
  have n9 := sat64_write (a := T + 72#64) (v := o9) (F := (T ↦₆₄ q.r0 29#5) ∗
    ((T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((T + 16#64) ↦₆₄ q.r0 19#5) ∗
    ((T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((T + 32#64) ↦₆₄ q.r0 21#5) ∗
    ((T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((T + 48#64) ↦₆₄ q.r0 23#5) ∗
    ((T + 56#64) ↦₆₄ q.r0 24#5) ∗ ((T + 64#64) ↦₆₄ q.r0 25#5) ∗ R)
    (Satisfies.of_eq n8 (by ac_rfl)) (q.r0 26#5)
  unfold Mem Rest Slots
  refine Satisfies.of_eq n9 ?_
  rw [hR]
  simp only [hT, sepConj_assoc]; ac_rfl

/-- Offset `0xf754`: the frame is built. -/
theorem body (H : Hyp g q1 q2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 q1.v) (M2 : Mem g q2 m2 q2.v)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (a1 : r1 0#5 = g.c) (a2 : r2 0#5 = g.c) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xf754) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xf754) r2 g.T ps2 m2 v2) := by
  have W1 : Wv q1 q1.v := ⟨H.h1.ok.wf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have W2 : Wv q2 q2.v := ⟨H.h2.ok.wf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have L1 := rd_len M1
  have L2 := rd_len M2
  have c30 : (0x30#64 : BitVec 64) = 48#64 := rfl
  have e8 : g.c + 48#64 + 8#64 = g.c + 56#64 := by rw [BitVec.add_assoc]; rfl
  refine ga H 0xf754 run1 run2 C1 C2
    (ex_ldp64_gpr 21#5 20#5 0#5 (by decide) (by decide) (by decide) 0x30#64
      (by rw [a1, c30]; exact L1.1.2) (by rw [a1, c30, e8]; exact L1.2.2))
    (ex_ldp64_gpr 21#5 20#5 0#5 (by decide) (by decide) (by decide) 0x30#64
      (by rw [a2, c30]; exact L2.1.2) (by rw [a2, c30, e8]; exact L2.2.2))
    (by simp [leakedValues, evalAddrMode, a1, a2]) fun C1 C2 => ?_
  simp only [pc4, a1, a2, c30, e8, L1.1.1, L1.2.1, L2.1.1, L2.2.1, mkS_mem] at C1 C2 ⊢
  generalize q1.v.L = l1
  generalize q1.v.M = n1
  generalize q2.v.L = l2
  generalize q2.v.M = n2
  have R1 := (rd_res M1 W1.wf.mres W1.wf.ares).1
  have R2 := (rd_res M2 W2.wf.mres W2.wf.ares).1
  have ew : ∀ (m : Memory), (m.read32 (g.c + 376#64)).toNat = g.n →
      (m.read32 (g.c + 376#64)).zeroExtend 64 = BitVec.ofNat 64 g.n := by
    intro m h
    apply BitVec.eq_of_toNat_eq
    have := (m.read32 (g.c + 376#64)).isLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]
  have n48 : g.n < 48 := by rw [← H.h1.n]; exact H.h1.ok.mres
  have w1 := ew m1 (R1.2.trans H.h1.n)
  have w2 := ew m2 (R2.2.trans (by rw [← H.pub.2.2.1]; exact H.h1.n))
  have c178 : (0x178#64 : BitVec 64) = 376#64 := rfl
  refine ga H 0xf758 run1 run2 C1 C2
    (ex_ldrw 2#5 0#5 (by decide) (by decide) 0x178#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, a1, c178]; exact R1.1))
    (ex_ldrw 2#5 0#5 (by decide) (by decide) 0x178#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, a2, c178]; exact R2.1))
    (by simp [leakedValues, evalAddrMode, upd, a1, a2]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a1, a2, c178, w1, w2, mkS_mem]
    at C1 C2 ⊢
  refine ga H 0xf75c run1 run2 C1 C2 (ex_ubfm_lsl3 21#5 21#5 (by decide) (by decide))
    (ex_ubfm_lsl3 21#5 21#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf760 run1 run2 C1 C2 (ex_ubfm_lsl3 20#5 20#5 (by decide) (by decide))
    (ex_ubfm_lsl3 20#5 20#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf764 run1 run2 C1 C2 (ex_cbzW true 2#5 (by decide) 0xac#64)
    (ex_cbzW true 2#5 (by decide) 0xac#64) rfl fun C1 C2 => ?_
  have hz : ((decide ((BitVec.ofNat 64 g.n).truncate 32 = 0#32) != true) = true) ↔ g.n ≠ 0 := by
    have et : (BitVec.ofNat 64 g.n).truncate 32 = BitVec.ofNat 32 g.n := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have : (BitVec.ofNat 32 g.n = 0#32) ↔ g.n = 0 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro e; rw [e]
    rw [et]
    by_cases h : g.n = 0
    · simp [this.mpr h, h]
    · simp [mt this.mp h, h]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, hz, mkS_mem] at C1 C2 ⊢
  by_cases h0 : g.n ≠ 0
  · rw [if_pos h0, br_to _ 0xac#64 0xf764 0xf810 (by decide)]
    exact withMres H h0 q1.v q2.v W1 W2 sb1 sb2 run1 run2 _ _ _ _ m1 m2 v1 v2 C1 C2 M1 M2
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      (by simp [upd, a1]) (by simp [upd, a2]) (by simp [upd]) (by simp [upd])
  rw [if_neg h0, pc4]
  exact noMres H q1.v q2.v W1 W2 sb1 sb2 run1 run2 _ _ _ _ m1 m2 v1 v2 C1 C2 M1 M2
    (by repeat' first
          | exact g1
          | refine Regs.upd ?_ _ _ (by decide))
    (by repeat' first
          | exact g2
          | refine Regs.upd ?_ _ _ (by decide))
    (by simp [upd, a1]) (by simp [upd, a2])

theorem sub_neg80 (x : BitVec 64) : x - 80#64 = x + 0xffffffffffffffb0#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem finish_call {pl : Placement} {ex : String → Option (State → State)} (hEnv : EnvOk pl ex) :
    CallCT pl ex (pl.base + BitVec.ofNat 64 0xf72c) 3 gcmFinishPre gcmBytesPub
      (gcmFinishPost pl) := by
  intro stop1 stop2 hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨⟨kp, cb1, roK, ks1⟩, ro, t1⟩ := x1
  obtain ⟨⟨kp2, cb2, roK2, ks2⟩, ro2, t2⟩ := x2
  obtain ⟨⟨hkp, hcpub, hroK, _⟩, hro⟩ := hpub
  subst hkp hroK hro
  have hP := placeable hEnv
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  have S1 := side hm1
  have S2 := side hm2
  obtain ⟨hK1, tl1, V1, o1, hv1, rfl, W1⟩ := S1
  obtain ⟨hK2, tl2, V2, o2, hv2, rfl, W2⟩ := S2
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a11 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have a22 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  have e10 : c1.readReg64 .x0 = c1.regs.regs 0#5 := rfl
  have e20 : c2.readReg64 .x0 = c1.regs.regs 0#5 := a0
  have e11 : c1.readReg64 .x1 = c1.regs.regs 1#5 := rfl
  have e21 : c2.readReg64 .x1 = c1.regs.regs 1#5 := a11
  have e12 : c1.readReg64 .x2 = c1.regs.regs 2#5 := rfl
  have e22 : c2.readReg64 .x2 = c1.regs.regs 2#5 := a22
  obtain ⟨pL, pM, _, _, pmres, pares, _, _⟩ := CV.pub_inj hv1.wf hv2.wf hcpub
  let g : G := ⟨pl, ex, stop1, stop2, c1.regs.regs 0#5, c1.regs.regs 1#5, c1.regs.regs 2#5,
    c1.sp, uAt 4 V1.mres 0, kp, roK, ro⟩
  let q1 : Q := ⟨c1, V1, t1, ks1, F1⟩
  let q2 : Q := ⟨c2, V2, t2, ks2, F2⟩
  have H : Hyp g q1 q2 := by
    refine ⟨hEnv, hc, ⟨hv1, hK1, fun h => ?_, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨hv2, hK2, fun h => ?_, ?_, hsp.symm, a0, a11, a22⟩, hal, hlr, ⟨pL, pM, pmres, pares⟩, ?_⟩
    · exact tl1 h
    · have := tl2 (by rw [e21, e22]; exact h)
      rwa [e22] at this
    · show uAt 4 V2.mres 0 = uAt 4 V1.mres 0
      rw [pmres]
    intro f1 f2 cb1 cb2 R1 R2 k1 k2 kp' P1 P2
    refine hk f1 f2 R1 R2 ⟨cb1, cb2, kp', ?_, ?_⟩
    · show Returns pl (gcmCtx pl (c1.readReg64 .x0) (kp, cb1, roK, ks1) ∗
        (if c1.readReg64 .x1 ≠ 0 ∧ (c1.readReg64 .x2).toNat ≤ 16 then
          bytesIn ro (c1.readReg64 .x1) t1 else emp) ∗ stackFrame c1 4176) F1 f1
      exact P1
    · show Returns pl (gcmCtx pl (c2.readReg64 .x0) (kp, cb2, roK, ks2) ∗
        (if c2.readReg64 .x1 ≠ 0 ∧ (c2.readReg64 .x2).toNat ≤ 16 then
          bytesIn ro (c2.readReg64 .x1) t2 else emp) ∗ stackFrame c2 4176) F2 f2
      rw [e20, e21, e22]; exact P2
  rw [← mkS_self c1, ← mkS_self c2, hpc1, hpc2, ← hsp]
  have eneg : c1.sp + 0xffffffffffffffb0#64 = g.T := (sub_neg80 c1.sp).symm
  rw [← hsp] at W2
  rw [e20, e21, e22] at W2
  rw [e10, e11, e12] at W1
  have P1 := saves (g := g) (q := q1) (m := c1.mem) (o := o1) W1
  have P2 := saves (g := g) (q := q2) (m := c2.mem) (o := o2) W2
  clear W1 W2
  have e10r : q1.r0 = c1.regs.regs := rfl
  have e20r : q2.r0 = c2.regs.regs := rfl
  rw [e10r] at P1
  rw [e20r] at P2
  have ec : g.c = c1.regs.regs 0#5 := rfl
  have et : g.tp = c1.regs.regs 1#5 := rfl
  have el : g.len = c1.regs.regs 2#5 := rfl
  generalize hr1 : c1.regs.regs = r1 at e10r P1 a0 a11 a22 ec et el hlr ⊢
  generalize hr2 : c2.regs.regs = r2 at e20r P2 a0 a11 a22 hlr ⊢
  generalize hmm1 : c1.mem = m1 at P1 hCL1 ⊢
  generalize hmm2 : c2.mem = m2 at P2 hCL2 ⊢
  generalize c1.pstate = ps1
  generalize c2.pstate = ps2
  generalize c1.vregs.regs = v1
  generalize c2.vregs.regs = v2
  obtain ⟨⟨w10, w11, w12, w13, w14, w15, w16, w17, w18, w19⟩, N1⟩ := P1
  obtain ⟨⟨w20, w21, w22, w23, w24, w25, w26, w27, w28, w29⟩, N2⟩ := P2
  have cw : ∀ (m : Memory) (a b x : BitVec 64), m.canWrite x 8 = true →
      (m.write64 a b).canWrite x 8 = true := fun m a b x h => (mono_write64 m a b x 8).2 h
  have e18 := slot8 g 16#64 24#64 rfl
  have e28 := slot8 g 32#64 40#64 rfl
  have e38 := slot8 g 48#64 56#64 rfl
  have e48 := slot8 g 64#64 72#64 rfl
  refine ga H 0xf72c hrun1 hrun2 hCL1 hCL2 (ex_hint _) (ex_hint _) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xf730 hrun1 hrun2 C1 C2
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffb0#64 hal
      (by rw [eneg]; exact w10) (by rw [eneg]; exact w11))
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffb0#64 hal
      (by rw [eneg]; exact w20) (by rw [eneg]; exact w21)) rfl fun C1 C2 => ?_
  simp only [pc4, eneg, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf734 hrun1 hrun2 C1 C2 (ex_add_gpr_sp 29#5 (by decide) 0#12)
    (ex_add_gpr_sp 29#5 (by decide) 0#12) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf738 hrun1 hrun2 C1 C2
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ w12)) (by rw [e18]; exact cw _ _ _ _ (cw _ _ _ _ w13)))
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ w22)) (by rw [e18]; exact cw _ _ _ _ (cw _ _ _ _ w23)))
    rfl fun C1 C2 => ?_
  simp only [pc4, e18, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf73c hrun1 hrun2 C1 C2 (ex_mov 19#5 0#5 (by decide) (by decide))
    (ex_mov 19#5 0#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a0, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf740 hrun1 hrun2 C1 C2
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w14))))
      (by rw [e28]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w15)))))
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w24))))
      (by rw [e28]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w25)))))
    rfl fun C1 C2 => ?_
  simp only [pc4, e28, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf744 hrun1 hrun2 C1 C2 (ex_mov 22#5 1#5 (by decide) (by decide))
    (ex_mov 22#5 1#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a11, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf748 hrun1 hrun2 C1 C2
    (ex_stp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w16))))))
      (by rw [e38]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _
        (cw _ _ _ _ w17)))))))
    (ex_stp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w26))))))
      (by rw [e38]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _
        (cw _ _ _ _ w27)))))))
    rfl fun C1 C2 => ?_
  simp only [pc4, e38, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf74c hrun1 hrun2 C1 C2 (ex_mov 23#5 2#5 (by decide) (by decide))
    (ex_mov 23#5 2#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a22, mkS_mem] at C1 C2 ⊢
  refine ga H 0xf750 hrun1 hrun2 C1 C2
    (ex_stp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _
        (cw _ _ _ _ (cw _ _ _ _ w18))))))))
      (by rw [e48]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _
        (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w19)))))))))
    (ex_stp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _
        (cw _ _ _ _ (cw _ _ _ _ w28))))))))
      (by rw [e48]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _
        (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w29)))))))))
    rfl fun C1 C2 => ?_
  simp only [pc4, e48, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  generalize ((((((((((m1.write64 g.T (r1 29#5)).write64 (g.T + 8#64) (r1 30#5)).write64
    (g.T + 16#64) (r1 19#5)).write64 (g.T + 24#64) (r1 20#5)).write64 (g.T + 32#64)
    (r1 21#5)).write64 (g.T + 40#64) (r1 22#5)).write64 (g.T + 48#64) (r1 23#5)).write64
    (g.T + 56#64) (r1 24#5)).write64 (g.T + 64#64) (r1 25#5)).write64 (g.T + 72#64)
    (r1 26#5)) = n1 at N1 C1 ⊢
  generalize ((((((((((m2.write64 g.T (r2 29#5)).write64 (g.T + 8#64) (r2 30#5)).write64
    (g.T + 16#64) (r2 19#5)).write64 (g.T + 24#64) (r2 20#5)).write64 (g.T + 32#64)
    (r2 21#5)).write64 (g.T + 40#64) (r2 22#5)).write64 (g.T + 48#64) (r2 23#5)).write64
    (g.T + 56#64) (r2 24#5)).write64 (g.T + 64#64) (r2 25#5)).write64 (g.T + 72#64)
    (r2 26#5)) = n2 at N2 C2 ⊢
  have R : ∀ (q : Q) (r s : BitVec 5 → BitVec 64), q.r0 = r →
      (∀ j : BitVec 5, 27 ≤ j.toNat → j.toNat < 29 → s j = r j) → s 19#5 = g.c →
      s 22#5 = g.tp → s 23#5 = g.len → Regs g q s := by
    intro q r s e h a b c
    subst e
    exact ⟨a, b, c, h⟩
  have lk : ∀ j : BitVec 5, 27 ≤ j.toNat → j.toNat < 29 → ∀ i : BitVec 5,
      i.toNat < 27 ∨ 29 ≤ i.toNat → j ≠ i := fun j a b i hi e => by subst e; omega
  exact body H c1 c2 hrun1 hrun2 _ _ _ _ n1 n2 v1 v2 C1 C2 N1 N2
    (R q1 r1 _ e10r (fun j a b => by
        have n := lk j a b
        simp [upd, n 29#5 (by decide), n 19#5 (by decide), n 22#5 (by decide),
          n 23#5 (by decide)]) (by simp [upd, ec]) (by simp [upd, et]) (by simp [upd, el]))
    (R q2 r2 _ e20r (fun j a b => by
        have n := lk j a b
        simp [upd, n 29#5 (by decide), n 19#5 (by decide), n 22#5 (by decide),
          n 23#5 (by decide)]) (by simp [upd, ec]) (by simp [upd, et]) (by simp [upd, el]))
    (by simp [upd, ec]) (by simp [upd, ec, a0])

end AesGcmCtGcm.Finish

open AesGcmDebianCt in
theorem AesGcmCtGcm.Finish.finish_proof :
    ctPublicCallOk "CRYPTO_gcm128_finish" 3 gcmFinishPre gcmBytesPub gcmFinishPost :=
  AesGcmCtFw.publicCallOk_intro 0xf72c
    (by unfold lib opensslDebianAesGcmCtLib; decide +kernel) (by decide +kernel)
    fun _ _ hE => AesGcmCtGcm.Finish.finish_call hE
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "CRYPTO_gcm128_finish" 3 gcmFinishPre gcmBytesPub
      gcmFinishPost :=
  AesGcmCtGcm.Finish.finish_proof
