-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOkAll_CRYPTO_get_set_thread_local
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-09T12:40:39.596736+00:00
-- url     : https://prove2.me/submissions/05a73d0f-b759-4924-8941-484320ae0a61

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns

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

/-- Two read-write singleton heaps are disjoint if and only if their addresses are distinct. -/
theorem disjoint_singleton_iff (a₁ a₂ : BitVec 64) (v₁ v₂ : BitVec 8) :
    (Heap.singleton a₁ v₁).Disjoint (Heap.singleton a₂ v₂) ↔ a₁ ≠ a₂ := by
  constructor
  · intro hd heq
    subst heq
    have ha := hd.1 a₁
    simp [Heap.singleton] at ha
  · intro hne
    refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ h => (by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> contradiction),
      fun _ => Or.inl rfl⟩
    by_cases hx1 : x = a₁ <;> simp [Heap.singleton, hx1, hne]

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

theorem pure_sepConj_eq (φ : Prop) (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  ext h; rw [pure_sepConj_holds]; exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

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

namespace AeadNoLeaksFw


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

end AeadNoLeaksFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksFw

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

end AeadNoLeaksFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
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

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  bsslAeadLib.program pl ex

abbrev T : CodeBlock := bsslAeadText

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_externs : bsslAeadText.externs =
    ["OPENSSL_memory_alloc", "OPENSSL_memory_free", "__errno_location", "abort", "calloc", "free",
      "malloc", "memmove", "memset", "pthread_getspecific", "pthread_key_create", "pthread_mutex_lock",
      "pthread_mutex_unlock", "pthread_once", "pthread_setspecific"] := by unfold bsslAeadText; rfl

theorem text_align : bsslAeadText.align = 64 := by unfold bsslAeadText; rfl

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
    (bsslAeadLib.text.patched pl).length = 28888 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = bsslAeadLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1
theorem linkOk (h : EnvOk cpu env ex) : Link.PlacedLib.LinkOk bsslAeadLib env.pl ex := h.2.2.1
theorem mutexBytes (h : EnvOk cpu env ex) : env.T.mutexBytes = 40 := h.2.2.2.2.2.1
theorem hooksOk (h : EnvOk cpu env ex) : HooksOk env ex := h.2.2.2.2.2.2.1
theorem reliableHooks (h : EnvOk cpu env ex) (hr : env.reliable = true) : ReliableHooks env ex :=
  h.2.2.2.2.2.2.2 hr

end

theorem textPlaceable {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    bsslAeadText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat + 28888 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : bsslAeadLib.Placeable pl) (e : String)
    (he : e ∈ bsslAeadText.externs) : 28888 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((bsslAeadText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (bsslAeadText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 28888) :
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

theorem externFns_eq : Link.PlacedLib.externFns bsslAeadLib =
    bsslAeadText.externs := by
  unfold Link.PlacedLib.externFns
  rw [lib_text, text_externs]
  unfold bsslAeadLib bsslAeadData
  decide

/-- Under `LinkOk`, the hook found at an external function's address is its own. -/
theorem hook_extern {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) (e : String)
    (he : e ∈ bsslAeadText.externs) :
    (P pl ex).externAt? (pl.ρ e) = ex e := by
  have h := findSome_stub hL.1 e (externFns_eq ▸ he) bsslAeadText.externs
    (fun x hx => externFns_eq ▸ hx)
  have hany : bsslAeadText.externs.any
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (bsslAeadLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 28888 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := bsslAeadLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((bsslAeadLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (bsslAeadText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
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
    (h : bsslAeadText.relocAt? off = none) :
    bsslAeadText.patchedWord pl off = bsslAeadText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (bsslAeadPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : bsslAeadText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AeadNoLeaksFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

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

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_str64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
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

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AeadNoLeaksFw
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

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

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

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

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

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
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

theorem pageOf_add_lo (T : BitVec 64) : pageOf T + (T &&& 0xfff#64) = T := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (T &&& 0xfff#64).toNat = T.toNat % 4096 := by
    rw [BitVec.toNat_and]
    have : (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, pageOf_toNat, h2]
  have := T.isLt; omega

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

theorem reloc_range {pl : Placement} (hP : bsslAeadLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 28888 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = bsslAeadPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-- A relocation other than a direct branch is never an undefined weak branch. -/
theorem undefWeakBranch_nonbranch (pl : Placement) (r : RelocEntry)
    (h : (r.kind == .call26 || r.kind == .jump26) = false) : T.undefWeakBranch pl r = false := by
  unfold CodeBlock.undefWeakBranch; rw [h]; simp

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26 ∨ r.kind = .jump26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false) {w : BitVec 32}
    (hw : T.wordAt off = w) (hW : w &&& 0x7c000000#32 = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (if w.getLsbD 31 then .bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))
        else .b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht : T.relocTarget pl off r = T.target pl r := by
    unfold CodeBlock.relocTarget; rw [hb]; split <;> simp_all
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [hnw]; rfl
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
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false)
    (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hnw hw (by decide)]; rfl

/-- `b sym` (`jump26`), a tail call. -/
theorem fetch_b {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .jump26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false)
    (hw : T.wordAt off = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inr hk) hb hnw hw (by decide)]; rfl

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

theorem fetch_adrp {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .adrpHi21)
    (hnr : T.relaxableAt off = false) {w : BitVec 32} (hw : T.wordAt off = w)
    (hW : w &&& 0x9f000000#32 = 0x90000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.adr true (Reg.fromZRBits (w.extractLsb' 0 5))
        (pageOf (T.target pl r) - pageOf (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false :=
    undefWeakBranch_nonbranch pl r (by rw [hk]; decide)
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
    (hP : bsslAeadLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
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
  have hnu1 : T.undefWeakBranch pl r1 = false := undefWeakBranch_nonbranch pl r1 (by rw [k1]; decide)
  have hnu2 : T.undefWeakBranch pl r2 = false := undefWeakBranch_nonbranch pl r2 (by rw [k2]; decide)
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
    simp only [hrx, hprev, g1, hnu1, ht1, hw1, Bool.false_and, Bool.false_eq_true, if_false]
    rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) = if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else lo12Word 0 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [hnr2, e4, d4, hrx, g2, hnu2, ht2, tt, hw2, Bool.false_and, Bool.true_and,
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

end AeadNoLeaksFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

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

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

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

end AeadNoLeaksFw
end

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

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl
open VerifiedLibraries.Musl

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

/-! ## Judgments -/

/-- What the library lends every call beside the precondition: the read-only data objects and the
two weak GOT slots (`withData`). -/
def Lent (pl : Placement) : SepProp := roData pl ∗ weakGot pl

/-- The goal of a run: the final state of the subroutine entered at `s0` (a normal return). -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R)

/-- The general goal of a run: any outcome the spec (with the lent data) allows. -/
def Outcome {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  SubroutineOutcome (withData pl spec) x R s0 sf

theorem outcome_of_done {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} (h : Done pl spec x R s0 sf) : Outcome pl spec x R s0 sf :=
  Or.inl ⟨h.1, h.2.1, Satisfies.of_eq h.2.2 (by simp only [withData, Lent, sepConj_assoc])⟩

/-- The hypotheses of a run from the entry of a judgment: `EnvOk` unpacked by the caller (see
`Program`), the entry state running at `entry`, the precondition with `Lent` and the frame, the stack
aligned, the code loaded. -/
def EntryOk {α : Type} (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State))
    (entry : BitVec 64) (spec : Spec α) (x : α) (R : SepProp) (s0 : State) : Prop :=
  EnvOk cpu env ex ∧ s0.pc = entry ∧ s0.status = .Running ∧
    (s0.mem ⊨ spec.pre x s0 ∗ Lent env.pl ∗ R) ∧ (s0.sp &&& 0b1111#64) = 0#64 ∧
    (P env.pl ex).CodeLoaded s0.mem

/-- `codeOkAll` from runs reaching any allowed outcome. -/
theorem codeOkAll_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨sf, hst, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq hpre (by simp only [withData, Lent, sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩
  exact ⟨sf, hst, ho⟩

/-- `codeOkAll` from runs reaching a normal return. -/
theorem codeOkAll_of {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec :=
  codeOkAll_of' fun cpu env ex x R s0 he =>
    Reach.mono (h cpu env ex x R s0 he) fun _ hd => outcome_of_done hd

/-- The entry address of a symbol of the block. -/
theorem fnAddr_entry {name : String} {off : Nat} (hsym : lookup name bsslAeadText.symbols = some off) :
    (fun pl => bsslAeadLib.fnAddr pl name) = fun pl => pl.base + BitVec.ofNat 64 off := by
  funext pl; exact fnAddr_of hsym

theorem internalOkAll_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOkAll (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    internalOkAll name spec :=
  ⟨hmem, by rw [show (fun pl => lib.fnAddr pl name) = _ from fnAddr_entry hsym]; exact h⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ Lent pl ∗ R) :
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

/-! ## Hooks -/

/-- At the address of the external function `e`, with the return address in `r 30`: the hook runs
and returns through its contract `spec`. -/
theorem hook_entry {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.ρ e)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨f, hf, hok⟩ := hs
  obtain ⟨hkf, hsym, hout⟩ := hok x F (mkS sb tgt r sp ps m v) hrun hpre
    (by simpa [State.spAligned] using hal)
  have hat : (P pl ex).externAt? (mkS sb tgt r sp ps m v).pc = some f := by
    rw [mkS_pc, htgt, hook_extern hL e he, hf]
  have hst1 : Steps (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    Steps.step (Step.externHook (by simpa using hrun) hat hkf hsym) (Steps.refl _)
  have hst : V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    V2.Steps.step (V2.Step.externHook (by simpa using hrun) hat hkf hsym) (V2.Steps.refl _)
  refine Reach.steps hst ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (codeLoaded_steps hst1 hCL)
  exact hcont _ h1 h2

section
variable {env : LibEnv} {ex : String → Option (State → State)}

theorem calloc_hook (h : HooksOk env ex) : HookSat ex "calloc" (Libc.AllocLog.callocSpec env.A env.ea) := h.2.2.2.2.2.1
theorem free_hook (h : HooksOk env ex) : HookSat ex "free" (Libc.AllocLog.freeSpec env.A) := h.2.2.2.2.2.2.1
theorem once_hook (h : HooksOk env ex) : HookSat ex "pthread_once" (onceHookSpec env).keepsTrace := h.2.2.2.2.2.2.2.2.1
theorem getSpecific_hook (h : HooksOk env ex) : HookSat ex "pthread_getspecific" (Libc.getSpecificSpec env.T.toPthread).keepsTrace := h.2.2.2.2.2.2.2.2.2.2.1
theorem setSpecific_hook (h : HooksOk env ex) : HookSat ex "pthread_setspecific" (Libc.setSpecificSpec env.T.toPthread).keepsTrace := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem mutexLock_hook (h : HooksOk env ex) : HookSat ex "pthread_mutex_lock" (Libc.mutexLockSpec env.T.toPthread).keepsTrace := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem mutexUnlock_hook (h : HooksOk env ex) : HookSat ex "pthread_mutex_unlock" (Libc.mutexUnlockSpec env.T.toPthread).keepsTrace := h.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem setSpecificNoFail_hook (h : ReliableHooks env ex) : HookSat ex "pthread_setspecific" (Libc.setSpecificNoFailSpec env.T.toPthread).keepsTrace := h.2.1
theorem mutexLockNoFail_hook (h : ReliableHooks env ex) : HookSat ex "pthread_mutex_lock" (Libc.mutexLockNoFailSpec env.T.toPthread).keepsTrace := h.2.2

end

theorem extern_calloc : "calloc" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_free : "free" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_getspecific : "pthread_getspecific" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_mutex_lock : "pthread_mutex_lock" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_mutex_unlock : "pthread_mutex_unlock" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_once : "pthread_once" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_setspecific : "pthread_setspecific" ∈ bsslAeadText.externs := by rw [text_externs]; decide

end AeadNoLeaksFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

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

end AeadNoLeaksFw
end

section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P)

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

end ChachaPolyPort
end

section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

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
  have _ := (@AeadNoLeaksFw.lo, @AeadNoLeaksFw.hi, @AeadNoLeaksFw.pm, @AeadNoLeaksFw.revD)
  have _ := @AeadNoLeaksFw.trunc64_eq_lo
  have _ := @AeadNoLeaksFw.ext8_eq
  have _ := @AeadNoLeaksFw.lo_append
  have _ := @AeadNoLeaksFw.hi_append
  have _ := @AeadNoLeaksFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort
end

section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (lo hi revD lo_append hi_append)

end ChachaPolyPort
end

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AeadNoLeaksFw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
set_option autoImplicit false
namespace AeadNoLeaksTl.Frozen
open Arm64


/-! ## The other extension groups write no memory -/


/-! ## One v2 step keeps the code loaded -/

end AeadNoLeaksTl.Frozen
end

section
/-! # Rules shared by the error and allocation layer proofs: 32-bit memory, `ldst32` and
non-adjacent GOT relocations, a few instructions, and calls to functions that may end the process
for lack of memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl

variable {cpu : V2.Cpu}

/-! ## 32-bit points-to -/

def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

theorem pointsTo32_eq_bytes (a : BitVec 64) (v : BitVec 32) :
    (a ↦₃₂ v) = (a ↦ₛ unpack32 v) := by
  simp only [pointsTo32, unpack32, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  rw [h2, h3]

theorem concat4_extract (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem sat32_byte {m : Memory} {a : BitVec 64} {v : BitVec 32} {F : SepProp}
    (hs : m ⊨ (a ↦₃₂ v) ∗ F) (i : Nat) (hi : i < 4) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo32_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  have e : (unpack32 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
    interval_cases i <;> rfl
  rwa [e] at this

theorem sat32_read {m : Memory} {a : BitVec 64} {v : BitVec 32} {F : SepProp}
    (hs : m ⊨ (a ↦₃₂ v) ∗ F) : m.read32 a = v ∧ m.canRead a 4 = true ∧ m.canWrite a 4 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat32_byte hs i hi).2.1)⟩
  · have h0 := (sat32_byte hs 0 (by omega)).1
    have h1 := (sat32_byte hs 1 (by omega)).1
    have h2 := (sat32_byte hs 2 (by omega)).1
    have h3 := (sat32_byte hs 3 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul, BitVec.add_zero] at h0 h1 h2 h3
    simp only [Memory.read32, BitVec.add_zero]
    rw [h0, h1, h2, h3]
    exact concat4_extract v
  · have := sat32_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

/-! ## Regions -/

theorem sat_region_bytes {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp} (hn : n < 2 ^ 64)
    (hs : m ⊨ memRegion a n ∗ F) : ∃ bs : List (BitVec 8), bs.length = n ∧ m ⊨ (a ↦ₛ bs) ∗ F := by
  have h := sat_sep_mono hs (memRegion_entails_bytes a n hn)
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨bs, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  exact ⟨bs, h.1, h.2⟩

theorem sat_bytes_region {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} (n : Nat)
    (hn : bs.length = n) (hs : m ⊨ (a ↦ₛ bs) ∗ F) : m ⊨ memRegion a n ∗ F :=
  hn ▸ sat_sep_mono hs (bytes_entails_memRegion a bs)

/-- Split `n + k` bytes of a region. -/
theorem sat_split {m : Memory} {a : BitVec 64} (n k : Nat) (hnk : n + k < 2 ^ 64) {F : SepProp}
    (hs : m ⊨ memRegion a (n + k) ∗ F) :
    m ⊨ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k ∗ F :=
  Satisfies.of_eq (sat_sep_mono hs (memRegion_split a n k hnk)) (by rw [sepConj_assoc])

/-- Join two adjacent regions. -/
theorem sat_merge {m : Memory} {a b : BitVec 64} {n k : Nat} {F : SepProp}
    (hb : b = a + BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hk : k < 2 ^ 64)
    (hs : m ⊨ memRegion a n ∗ memRegion b k ∗ F) : m ⊨ memRegion a (n + k) ∗ F :=
  sat_sep_mono (Satisfies.of_eq hs (by rw [sepConj_assoc])) (memRegion_merge a b n k hb hn hk)

/-- The first 8 bytes of a region as a 64-bit cell. -/
theorem sat_cell {m : Memory} {a : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion a 8 ∗ F) :
    ∃ v : BitVec 64, m ⊨ (a ↦₆₄ v) ∗ F := by
  obtain ⟨bs, hl, h⟩ := sat_region_bytes (by omega) hs
  have : ∃ v : BitVec 64, unpack64 v = bs := by
    match bs, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨v, rfl⟩ := this
  exact ⟨v, by rw [pointsTo64_eq_bytes]; exact h⟩

theorem sat_cell_region {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m ⊨ memRegion a 8 ∗ F := by
  rw [pointsTo64_eq_bytes] at hs
  exact sat_bytes_region 8 rfl hs

/-- Two 8-byte cells at `a` and `a + 8`. -/
theorem sat_cells2 {m : Memory} {a : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion a 16 ∗ F) :
    ∃ v0 v1 : BitVec 64, m ⊨ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F := by
  have h := sat_split (n := 8) (k := 8) (by omega) hs
  obtain ⟨v0, h⟩ := sat_cell h
  have h' : m ⊨ memRegion (a + 8#64) 8 ∗ ((a ↦₆₄ v0) ∗ F) := Satisfies.of_eq h (by
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl]; ac_rfl)
  obtain ⟨v1, h'⟩ := sat_cell h'
  exact ⟨v0, v1, Satisfies.of_eq h' (by ac_rfl)⟩

theorem sat_cells2_region {m : Memory} {a v0 v1 : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F) : m ⊨ memRegion a 16 ∗ F := by
  have h1 := sat_cell_region hs
  have h2 : m ⊨ ((a + 8#64) ↦₆₄ v1) ∗ (memRegion a 8 ∗ F) := Satisfies.of_eq h1 (by ac_rfl)
  have h3 := sat_cell_region h2
  exact sat_merge (n := 8) (k := 8) rfl (by omega) (by omega) (Satisfies.of_eq h3 (by ac_rfl))

/-! ## `ldr w` / `str w` against `:lo12:` -/

theorem decode_ldr32w (w : BitVec 32) (hK : w &&& 0xffc00000#32 = 0xb9400000#32) :
    decode w = some (.ldr .W32 .W32 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
        (((w.extractLsb' 10 12).zeroExtend 64) <<< 2))) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  have hb := fun i => (show (w.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hK])
  have hc : (w &&& 0x3f000000#32 == 0x39000000#32) = true := by
    simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and] at this ⊢
    interval_cases i <;> simp_all
  have e30 : BitVec.extractLsb' 30 2 w = 2#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (30 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  have e22 : BitVec.extractLsb' 22 2 w = 1#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (22 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  rw [if_pos hc, e30, e22]
  rfl

/-- The `:lo12:` word of a 32-bit access whose template has `imm12 = 0`: same registers, opcode
bits, and `imm12 << 2` is the low 12 bits of an aligned target. -/
theorem lo12_32 (A : BitVec 32) (hA : A &&& 0xffc00000#32 = A &&& 0xffc00000#32) (Tg : BitVec 64)
    (hal : Lo12Aligned 2 Tg) :
    lo12Word 2 A Tg &&& 0xffc00000#32 = A &&& 0xffc00000#32 ∧
    (lo12Word 2 A Tg).extractLsb' 0 5 = A.extractLsb' 0 5 ∧
    (lo12Word 2 A Tg).extractLsb' 5 5 = A.extractLsb' 5 5 ∧
    ((lo12Word 2 A Tg).extractLsb' 10 12).zeroExtend 64 <<< 2 = Tg &&& 0xfff#64 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  · have hz : ∀ i, i < 2 → Tg.getLsbD i = false := by
      intro i hi
      have := congrArg (fun x => x.getLsbD i) hal
      simp only [lo12AlignMask, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
      interval_cases i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      exact hz _ (by omega)

section reloc
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}

/-- The relocated word of a site that is no relaxed pair and no relaxed GOT access. -/
theorem fetch_plain_reloc (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26)
    (hnr : T.relaxableAt off = false) (hnp : (decide (4 ≤ off) && T.relaxableAt (off - 4)) = false)
    (hg : (r.kind.isGotOrTlsIe && (T.gotPairAt off || T.tlsieRelaxableAt off ||
      (decide (4 ≤ off) && T.gotPairAt (off - 4)))) = false) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
        decode (patchRelocWord r.kind (T.wordAt off) (pl.base + BitVec.ofNat 64 off) (T.target pl r)) ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r h1 h2
  have hnu : T.undefWeakBranch pl r = false := undefWeakBranch_nonbranch pl r (by
    revert h1 h2; cases r.kind <;> simp)
  have x1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [hnr]; rfl
  have x2 : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    unfold CodeBlock.relaxedAt; rw [← Bool.and_assoc, hnp]; rfl
  have x3 : (r.kind.isGotOrTlsIe && decide (4 ≤ off) &&
      (T.gotPairAt (off - 4) && pl.relax (off - 4))) = false := by
    revert hg
    cases r.kind.isGotOrTlsIe <;> cases decide (4 ≤ off) <;> cases T.gotPairAt (off - 4) <;> simp
  have x4 : (r.kind.isGotOrTlsIe && (T.gotPairAt off || T.tlsieRelaxableAt off ||
      (decide (4 ≤ off) && T.gotPairAt (off - 4))) && pl.relax off) = false := by
    rw [hg]; rfl
  have hpw : T.patchedWord pl off =
      patchRelocWord r.kind (T.wordAt off) (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [x1, x2, x3, x4, hnu, ht, Bool.false_eq_true, if_false]
  rw [ht] at hr
  exact ⟨by rw [fetch_word hP hCL hal hlen, hpw], hr⟩

theorem fetch_ldr32lo (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .ldst32Lo12)
    (hnr : T.relaxableAt off = false) (hnp : (decide (4 ≤ off) && T.relaxableAt (off - 4)) = false)
    {w : BitVec 32} (hw : T.wordAt off = w) (hW : w &&& 0xffc00000#32 = 0xb9400000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.ldr .W32 .W32 false (Reg.fromZRBits (w.extractLsb' 0 5))
        (.Offset (Reg.fromSPBits (w.extractLsb' 5 5)) (T.target pl r &&& 0xfff#64))) := by
  have := fetch_plain_reloc hP hCL h (by rw [hk]; decide) (by rw [hk]; decide) hnr hnp
    (by rw [hk]; rfl)
  rw [hk, hw] at this
  obtain ⟨e, hr⟩ := this
  obtain ⟨a, b, c, d⟩ := lo12_32 w rfl (T.target pl r) hr
  rw [e, show patchRelocWord .ldst32Lo12 w (pl.base + BitVec.ofNat 64 off) (T.target pl r) =
    lo12Word 2 w (T.target pl r) from rfl, decode_ldr32w _ (a.trans hW), b, c, d]

end reloc

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldr32_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## Calls to hooks that may end the process for lack of memory -/

/-- As `hook_entry`, for a hook whose contract allows ending the process (`hother` says the caller's
goal accepts that). -/
theorem hook_entry_gen {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.ρ e)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu (P pl ex) sf Q)
    (hother : ∀ sf : State, SubroutineOutcome spec x F (mkS sb tgt r sp ps m v) sf →
      sf.status ≠ .Running → Q sf) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨f, hf, hok⟩ := hs
  obtain ⟨hkf, hsym, hout⟩ := hok x F (mkS sb tgt r sp ps m v) hrun hpre
    (by simpa [State.spAligned] using hal)
  have hat : (P pl ex).externAt? (mkS sb tgt r sp ps m v).pc = some f := by
    rw [mkS_pc, htgt, hook_extern hL e he, hf]
  have hst1 : Steps (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    Steps.step (Step.externHook (by simpa using hrun) hat hkf hsym) (Steps.refl _)
  have hst : V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    V2.Steps.step (V2.Step.externHook (by simpa using hrun) hat hkf hsym) (V2.Steps.refl _)
  refine Reach.steps hst ?_
  have hcl := codeLoaded_steps hst1 hCL
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨hs', ho⟩ | ⟨code, hs', ho⟩ | ⟨hs', ho⟩
  · have hn : SubroutineOutcome ({ pre := spec.pre, post := spec.post } : Spec α) x F
        (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
      Or.inl ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcs⟩, hpost⟩
    obtain ⟨h1, h2⟩ := ret_of_outcome (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hn hcl
    exact hcont _ h1 h2
  all_goals
    refine Reach.done (hother _ ?_ (by rw [hs']; simp))
  · exact Or.inr (Or.inl ⟨hs', ho⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨code, hs', ho⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs', ho⟩))

end AeadNoLeaksTl
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem sl_err : Slice 4792 [0xa9bd7bfd#32, 0x2a1f03e0#32, 0xa90157f6#32, 0x910003fd#32, 0xa9024ff4#32, 0x94000000#32, 0xaa0003f3#32, 0xb4000200#32, 0xb9418668#32, 0xb9418269#32, 0x6b09011f#32, 0x540002e0#32, 0x11000508#32, 0x12000d15#32, 0x52800308#32, 0x9ba84eb6#32, 0xf94006c0#32, 0xb94012d4#32, 0x94000000#32, 0xa9007edf#32, 0xf9000adf#32, 0xb9018675#32, 0x1400000d#32, 0x52800020#32, 0x52803201#32, 0x94000000#32, 0xb4000100#32, 0xaa0003f3#32, 0x90000002#32, 0x91000042#32, 0x2a1f03e0#32, 0xaa1303e1#32, 0x94000000#32, 0x35fffce0#32, 0x2a1f03f4#32, 0x2a1403e0#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32, 0xa9be7bfd#32, 0x2a1f03e0#32, 0xf9000bf3#32, 0x910003fd#32, 0x94000000#32, 0xaa0003f3#32, 0xb40008e0#32, 0xf9400660#32, 0x94000000#32, 0xf9401260#32, 0xa9007e7f#32, 0xf9000a7f#32, 0x94000000#32, 0xf9401e60#32, 0xa901fe7f#32, 0xf900167f#32, 0x94000000#32, 0xf9402a60#32, 0xa9037e7f#32, 0xf900227f#32, 0x94000000#32, 0xf9403660#32, 0xa904fe7f#32, 0xf9002e7f#32, 0x94000000#32, 0xf9404260#32, 0xa9067e7f#32, 0xf9003a7f#32, 0x94000000#32, 0xf9404e60#32, 0xa907fe7f#32, 0xf900467f#32, 0x94000000#32, 0xf9405a60#32, 0xa9097e7f#32, 0xf900527f#32, 0x94000000#32, 0xf9406660#32, 0xa90afe7f#32, 0xf9005e7f#32, 0x94000000#32, 0xf9407260#32, 0xa90c7e7f#32, 0xf9006a7f#32, 0x94000000#32, 0xf9407e60#32, 0xa90dfe7f#32, 0xf900767f#32, 0x94000000#32, 0xf9408a60#32, 0xa90f7e7f#32, 0xf900827f#32, 0x94000000#32, 0xf9409660#32, 0xa910fe7f#32, 0xf9008e7f#32, 0x94000000#32, 0xf940a260#32, 0xa9127e7f#32, 0xf9009a7f#32, 0x94000000#32, 0xf940ae60#32, 0xa913fe7f#32, 0xf900a67f#32, 0x94000000#32, 0xf940ba60#32, 0xa9157e7f#32, 0xf900b27f#32, 0x94000000#32, 0xf940c660#32, 0xa916fe7f#32, 0xf900be7f#32, 0x94000000#32, 0xa9187e7f#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32, 0x52800020#32, 0x52803201#32, 0x94000000#32, 0xb4ffff40#32, 0xaa0003f3#32, 0x90000002#32, 0x91000042#32, 0x2a1f03e0#32, 0xaa1303e1#32, 0x94000000#32, 0x35fff600#32, 0x17fffff2#32, 0xa9bc7bfd#32, 0xa90257f6#32, 0x2a0003f5#32, 0x2a1f03e0#32, 0xf9000bf7#32, 0x910003fd#32, 0x2a0203f6#32, 0xa9034ff4#32, 0x2a0403f3#32, 0xaa0303f4#32, 0x94000000#32, 0xaa0003f7#32, 0xb40003e0#32, 0x71000abf#32, 0x54000081#32, 0x35000076#32, 0x94000000#32, 0xb9400016#32, 0xb94182e8#32, 0xb94186ea#32, 0x11000509#32, 0x12000d29#32, 0x6b0a013f#32, 0xb90182e9#32, 0x54000081#32, 0x11000908#32, 0x12000d08#32, 0xb90186e8#32, 0x52800308#32, 0x9ba85d37#32, 0xf94006e0#32, 0x94000000#32, 0x12002ec8#32, 0xa900feff#32, 0x2a156108#32, 0xf90002f4#32, 0x79002af3#32, 0xb90012e8#32, 0xa9434ff4#32, 0xf9400bf7#32, 0xa94257f6#32, 0xa8c47bfd#32, 0xd65f03c0#32, 0x52800020#32, 0x52803201#32, 0x94000000#32, 0xb4ffff00#32, 0xaa0003f7#32, 0x90000002#32, 0x91000042#32, 0x2a1f03e0#32, 0xaa1703e1#32, 0x94000000#32, 0x35fffb00#32, 0x17fffff0#32, 0xb4000980#32, 0xa9be7bfd#32, 0xf9400408#32, 0xf9000bf3#32, 0xaa0003f3#32, 0x910003fd#32, 0xaa0803e0#32, 0x94000000#32, 0xf9401260#32, 0xa9007e7f#32, 0xf9000a7f#32, 0x94000000#32, 0xf9401e60#32, 0xa901fe7f#32, 0xf900167f#32, 0x94000000#32, 0xf9402a60#32, 0xa9037e7f#32, 0xf900227f#32, 0x94000000#32, 0xf9403660#32, 0xa904fe7f#32, 0xf9002e7f#32, 0x94000000#32, 0xf9404260#32, 0xa9067e7f#32, 0xf9003a7f#32, 0x94000000#32, 0xf9404e60#32, 0xa907fe7f#32, 0xf900467f#32, 0x94000000#32, 0xf9405a60#32, 0xa9097e7f#32, 0xf900527f#32, 0x94000000#32, 0xf9406660#32, 0xa90afe7f#32, 0xf9005e7f#32, 0x94000000#32, 0xf9407260#32, 0xa90c7e7f#32, 0xf9006a7f#32, 0x94000000#32, 0xf9407e60#32, 0xa90dfe7f#32, 0xf900767f#32, 0x94000000#32, 0xf9408a60#32, 0xa90f7e7f#32, 0xf900827f#32, 0x94000000#32, 0xf9409660#32, 0xa910fe7f#32, 0xf9008e7f#32, 0x94000000#32, 0xf940a260#32, 0xa9127e7f#32, 0xf9009a7f#32, 0x94000000#32, 0xf940ae60#32, 0xa913fe7f#32, 0xf900a67f#32, 0x94000000#32, 0xf940ba60#32, 0xa9157e7f#32, 0xf900b27f#32, 0x94000000#32, 0xf940c660#32, 0xa916fe7f#32, 0xf900be7f#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0x14000000#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem sl_tl : Slice 11336 [0xa9be7bfd#32, 0xf9000bf3#32, 0x2a0003f3#32, 0x90000000#32, 0x91000000#32, 0x90000001#32, 0x91000021#32, 0x910003fd#32, 0x94000000#32, 0x350001c0#32, 0x90000008#32, 0xb9400108#32, 0x340000e8#32, 0x90000008#32, 0xb9400100#32, 0x94000000#32, 0xb4000080#32, 0xf8735800#32, 0x14000002#32, 0xaa1f03e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32, 0x94000000#32, 0xa9bf7bfd#32, 0x90000000#32, 0x91000000#32, 0x90000001#32, 0x91000021#32, 0x910003fd#32, 0x94000000#32, 0x7100001f#32, 0x90000008#32, 0x1a9f17e9#32, 0xb9000109#32, 0xa8c17bfd#32, 0xd65f03c0#32, 0xa9bc7bfd#32, 0xa90257f6#32, 0x2a0003f5#32, 0x90000000#32, 0x91000000#32, 0xa9034ff4#32, 0xaa0103f3#32, 0x90000001#32, 0x91000021#32, 0xf9000bf7#32, 0x910003fd#32, 0xaa0203f4#32, 0x94000000#32, 0x35000520#32, 0x90000008#32, 0xb9400108#32, 0x340003c8#32, 0x90000017#32, 0xb94002e0#32, 0x94000000#32, 0xaa0003f6#32, 0xb40001c0#32, 0x90000000#32, 0x91000000#32, 0x94000000#32, 0x350002a0#32, 0x90000008#32, 0x91000108#32, 0x90000000#32, 0x91000000#32, 0xf8355914#32, 0x94000000#32, 0x52800020#32, 0xf8355ad3#32, 0x1400000f#32, 0x52800020#32, 0x52800501#32, 0x94000000#32, 0xb4000100#32, 0xaa0003f6#32, 0xb94002e0#32, 0xaa1603e1#32, 0x94000000#32, 0x34fffd60#32, 0xaa1603e0#32, 0x94000000#32, 0xaa1303e0#32, 0xd63f0280#32, 0x2a1f03e0#32, 0xa9434ff4#32, 0xf9400bf7#32, 0xa94257f6#32, 0xa8c47bfd#32, 0xd65f03c0#32, 0x94000000#32] := by
  unfold Slice; decide +kernel

theorem word_of {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32}
    (hw : W[i]? = some w) (h : off = F + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [h, wordAt_of_slice S i hi, hw']

theorem lk_1 : lookup "free" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_2 : lookup "calloc" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_11 : lookup "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_12 : lookup "_ZN4bsslL17thread_local_initEv [crypto_thread_pthread_cc]" bsslAeadText.symbols = some 11432 := by
  decide +kernel

theorem lk_13 : lookup "pthread_once" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_14 : lookup "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_15 : lookup "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_16 : lookup "pthread_getspecific" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_20 : lookup "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_21 : lookup "pthread_mutex_lock" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_22 : lookup "_ZN4bsslL13g_destructorsE [crypto_thread_pthread_cc]" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_23 : lookup "pthread_mutex_unlock" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_24 : lookup "pthread_setspecific" bsslAeadText.symbols = none := by
  decide +kernel

theorem bb_1 (off : Nat) : T.b2bNext? ⟨off, .call26, "free", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "free", 0, false⟩ = none)

theorem wk_1 : T.weakRefs.contains "free" = false := by decide +kernel

theorem bb_2 (off : Nat) : T.b2bNext? ⟨off, .call26, "calloc", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "calloc", 0, false⟩ = none)

theorem wk_2 : T.weakRefs.contains "calloc" = false := by decide +kernel

theorem bb_5 (off : Nat) : T.b2bNext? ⟨off, .jump26, "free", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .jump26, "free", 0, false⟩ = none)

theorem wk_5 : T.weakRefs.contains "free" = false := by decide +kernel

theorem bb_9 (off : Nat) : T.b2bNext? ⟨off, .call26, "pthread_once", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "pthread_once", 0, false⟩ = none)

theorem wk_9 : T.weakRefs.contains "pthread_once" = false := by decide +kernel

theorem bb_10 (off : Nat) : T.b2bNext? ⟨off, .call26, "pthread_getspecific", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "pthread_getspecific", 0, false⟩ = none)

theorem wk_10 : T.weakRefs.contains "pthread_getspecific" = false := by decide +kernel

theorem bb_13 (off : Nat) : T.b2bNext? ⟨off, .call26, "pthread_mutex_lock", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "pthread_mutex_lock", 0, false⟩ = none)

theorem wk_13 : T.weakRefs.contains "pthread_mutex_lock" = false := by decide +kernel

theorem bb_14 (off : Nat) : T.b2bNext? ⟨off, .call26, "pthread_mutex_unlock", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "pthread_mutex_unlock", 0, false⟩ = none)

theorem wk_14 : T.weakRefs.contains "pthread_mutex_unlock" = false := by decide +kernel

theorem bb_15 (off : Nat) : T.b2bNext? ⟨off, .call26, "pthread_setspecific", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "pthread_setspecific", 0, false⟩ = none)

theorem wk_15 : T.weakRefs.contains "pthread_setspecific" = false := by decide +kernel

theorem seg_5520 : (bsslAeadText.relocs.all fun r => decide (r.off < 5520 ∨ 5520 + 36 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5560 : (bsslAeadText.relocs.all fun r => decide (r.off < 5560 ∨ 5560 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5576 : (bsslAeadText.relocs.all fun r => decide (r.off < 5576 ∨ 5576 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5592 : (bsslAeadText.relocs.all fun r => decide (r.off < 5592 ∨ 5592 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5608 : (bsslAeadText.relocs.all fun r => decide (r.off < 5608 ∨ 5608 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5624 : (bsslAeadText.relocs.all fun r => decide (r.off < 5624 ∨ 5624 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5640 : (bsslAeadText.relocs.all fun r => decide (r.off < 5640 ∨ 5640 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5656 : (bsslAeadText.relocs.all fun r => decide (r.off < 5656 ∨ 5656 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5672 : (bsslAeadText.relocs.all fun r => decide (r.off < 5672 ∨ 5672 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5688 : (bsslAeadText.relocs.all fun r => decide (r.off < 5688 ∨ 5688 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5704 : (bsslAeadText.relocs.all fun r => decide (r.off < 5704 ∨ 5704 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5720 : (bsslAeadText.relocs.all fun r => decide (r.off < 5720 ∨ 5720 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5736 : (bsslAeadText.relocs.all fun r => decide (r.off < 5736 ∨ 5736 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5752 : (bsslAeadText.relocs.all fun r => decide (r.off < 5752 ∨ 5752 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5768 : (bsslAeadText.relocs.all fun r => decide (r.off < 5768 ∨ 5768 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5784 : (bsslAeadText.relocs.all fun r => decide (r.off < 5784 ∨ 5784 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5800 : (bsslAeadText.relocs.all fun r => decide (r.off < 5800 ∨ 5800 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5816 : (bsslAeadText.relocs.all fun r => decide (r.off < 5816 ∨ 5816 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem c_5528 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5528) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x0000000000000130#64) := by
  exact fetch_slice hP hCL sl_err 184 5528 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5520 (by decide) (by decide)) (by rfl)

theorem c_5532 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5532) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) := by
  exact fetch_slice hP hCL sl_err 185 5532 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5520 (by decide) (by decide)) (by rfl)

theorem c_5536 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5536) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000008#64)) := by
  exact fetch_slice hP hCL sl_err 186 5536 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5520 (by decide) (by decide)) (by rfl)

theorem c_5540 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5540) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 187 5540 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5520 (by decide) (by decide)) (by rfl)

theorem c_5544 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5544) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 188 5544 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5520 (by decide) (by decide)) (by rfl)

theorem c_5548 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5548) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by
  exact fetch_slice hP hCL sl_err 189 5548 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5520 (by decide) (by decide)) (by rfl)

theorem c_5552 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5552) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 190 5552 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5520 (by decide) (by decide)) (by rfl)

theorem c_5556 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5556) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5556))) := by
  have h : T.relocAt? 5556 = some ⟨5556, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5556, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5556 = 0x94000000#32 := word_of sl_err 191 5556 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5560 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5560) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_err 192 5560 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5560 (by decide) (by decide)) (by rfl)

theorem c_5564 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5564) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000000#64)) := by
  exact fetch_slice hP hCL sl_err 193 5564 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5560 (by decide) (by decide)) (by rfl)

theorem c_5568 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5568) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 194 5568 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5560 (by decide) (by decide)) (by rfl)

theorem c_5572 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5572) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5572))) := by
  have h : T.relocAt? 5572 = some ⟨5572, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5572, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5572 = 0x94000000#32 := word_of sl_err 195 5572 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5576 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5576) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000038#64)) := by
  exact fetch_slice hP hCL sl_err 196 5576 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5576 (by decide) (by decide)) (by rfl)

theorem c_5580 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5580) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000018#64)) := by
  exact fetch_slice hP hCL sl_err 197 5580 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5576 (by decide) (by decide)) (by rfl)

theorem c_5584 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5584) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000028#64)) := by
  exact fetch_slice hP hCL sl_err 198 5584 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5576 (by decide) (by decide)) (by rfl)

theorem c_5588 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5588) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5588))) := by
  have h : T.relocAt? 5588 = some ⟨5588, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5588, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5588 = 0x94000000#32 := word_of sl_err 199 5588 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5592 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5592) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000050#64)) := by
  exact fetch_slice hP hCL sl_err 200 5592 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5592 (by decide) (by decide)) (by rfl)

theorem c_5596 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5596) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000030#64)) := by
  exact fetch_slice hP hCL sl_err 201 5596 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5592 (by decide) (by decide)) (by rfl)

theorem c_5600 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5600) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000040#64)) := by
  exact fetch_slice hP hCL sl_err 202 5600 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5592 (by decide) (by decide)) (by rfl)

theorem c_5604 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5604) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5604))) := by
  have h : T.relocAt? 5604 = some ⟨5604, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5604, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5604 = 0x94000000#32 := word_of sl_err 203 5604 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5608 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5608) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000068#64)) := by
  exact fetch_slice hP hCL sl_err 204 5608 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5608 (by decide) (by decide)) (by rfl)

theorem c_5612 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5612) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000048#64)) := by
  exact fetch_slice hP hCL sl_err 205 5612 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5608 (by decide) (by decide)) (by rfl)

theorem c_5616 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5616) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000058#64)) := by
  exact fetch_slice hP hCL sl_err 206 5616 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5608 (by decide) (by decide)) (by rfl)

theorem c_5620 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5620) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5620))) := by
  have h : T.relocAt? 5620 = some ⟨5620, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5620, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5620 = 0x94000000#32 := word_of sl_err 207 5620 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5624 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5624) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000080#64)) := by
  exact fetch_slice hP hCL sl_err 208 5624 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5624 (by decide) (by decide)) (by rfl)

theorem c_5628 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5628) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000060#64)) := by
  exact fetch_slice hP hCL sl_err 209 5628 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5624 (by decide) (by decide)) (by rfl)

theorem c_5632 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5632) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000070#64)) := by
  exact fetch_slice hP hCL sl_err 210 5632 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5624 (by decide) (by decide)) (by rfl)

theorem c_5636 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5636) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5636))) := by
  have h : T.relocAt? 5636 = some ⟨5636, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5636, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5636 = 0x94000000#32 := word_of sl_err 211 5636 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5640 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5640) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000098#64)) := by
  exact fetch_slice hP hCL sl_err 212 5640 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5640 (by decide) (by decide)) (by rfl)

theorem c_5644 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5644) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000078#64)) := by
  exact fetch_slice hP hCL sl_err 213 5644 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5640 (by decide) (by decide)) (by rfl)

theorem c_5648 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5648) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000088#64)) := by
  exact fetch_slice hP hCL sl_err 214 5648 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5640 (by decide) (by decide)) (by rfl)

theorem c_5652 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5652) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5652))) := by
  have h : T.relocAt? 5652 = some ⟨5652, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5652, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5652 = 0x94000000#32 := word_of sl_err 215 5652 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5656 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5656) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000b0#64)) := by
  exact fetch_slice hP hCL sl_err 216 5656 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5656 (by decide) (by decide)) (by rfl)

theorem c_5660 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5660) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000090#64)) := by
  exact fetch_slice hP hCL sl_err 217 5660 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5656 (by decide) (by decide)) (by rfl)

theorem c_5664 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5664) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000a0#64)) := by
  exact fetch_slice hP hCL sl_err 218 5664 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5656 (by decide) (by decide)) (by rfl)

theorem c_5668 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5668) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5668))) := by
  have h : T.relocAt? 5668 = some ⟨5668, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5668, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5668 = 0x94000000#32 := word_of sl_err 219 5668 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5672 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5672) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000c8#64)) := by
  exact fetch_slice hP hCL sl_err 220 5672 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5672 (by decide) (by decide)) (by rfl)

theorem c_5676 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5676) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000a8#64)) := by
  exact fetch_slice hP hCL sl_err 221 5676 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5672 (by decide) (by decide)) (by rfl)

theorem c_5680 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5680) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000b8#64)) := by
  exact fetch_slice hP hCL sl_err 222 5680 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5672 (by decide) (by decide)) (by rfl)

theorem c_5684 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5684) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5684))) := by
  have h : T.relocAt? 5684 = some ⟨5684, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5684, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5684 = 0x94000000#32 := word_of sl_err 223 5684 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5688 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5688) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000e0#64)) := by
  exact fetch_slice hP hCL sl_err 224 5688 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5688 (by decide) (by decide)) (by rfl)

theorem c_5692 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5692) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000c0#64)) := by
  exact fetch_slice hP hCL sl_err 225 5692 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5688 (by decide) (by decide)) (by rfl)

theorem c_5696 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5696) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000d0#64)) := by
  exact fetch_slice hP hCL sl_err 226 5696 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5688 (by decide) (by decide)) (by rfl)

theorem c_5700 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5700) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5700))) := by
  have h : T.relocAt? 5700 = some ⟨5700, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5700, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5700 = 0x94000000#32 := word_of sl_err 227 5700 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5704 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5704) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000f8#64)) := by
  exact fetch_slice hP hCL sl_err 228 5704 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5704 (by decide) (by decide)) (by rfl)

theorem c_5708 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5708) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000d8#64)) := by
  exact fetch_slice hP hCL sl_err 229 5708 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5704 (by decide) (by decide)) (by rfl)

theorem c_5712 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5712) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000e8#64)) := by
  exact fetch_slice hP hCL sl_err 230 5712 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5704 (by decide) (by decide)) (by rfl)

theorem c_5716 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5716) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5716))) := by
  have h : T.relocAt? 5716 = some ⟨5716, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5716, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5716 = 0x94000000#32 := word_of sl_err 231 5716 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5720 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5720) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000110#64)) := by
  exact fetch_slice hP hCL sl_err 232 5720 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5720 (by decide) (by decide)) (by rfl)

theorem c_5724 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5724) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000f0#64)) := by
  exact fetch_slice hP hCL sl_err 233 5724 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5720 (by decide) (by decide)) (by rfl)

theorem c_5728 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5728) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000100#64)) := by
  exact fetch_slice hP hCL sl_err 234 5728 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5720 (by decide) (by decide)) (by rfl)

theorem c_5732 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5732) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5732))) := by
  have h : T.relocAt? 5732 = some ⟨5732, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5732, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5732 = 0x94000000#32 := word_of sl_err 235 5732 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5736 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5736) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000128#64)) := by
  exact fetch_slice hP hCL sl_err 236 5736 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5736 (by decide) (by decide)) (by rfl)

theorem c_5740 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5740) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000108#64)) := by
  exact fetch_slice hP hCL sl_err 237 5740 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5736 (by decide) (by decide)) (by rfl)

theorem c_5744 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5744) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000118#64)) := by
  exact fetch_slice hP hCL sl_err 238 5744 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5736 (by decide) (by decide)) (by rfl)

theorem c_5748 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5748) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5748))) := by
  have h : T.relocAt? 5748 = some ⟨5748, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5748, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5748 = 0x94000000#32 := word_of sl_err 239 5748 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5752 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5752) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000140#64)) := by
  exact fetch_slice hP hCL sl_err 240 5752 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5752 (by decide) (by decide)) (by rfl)

theorem c_5756 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5756) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000120#64)) := by
  exact fetch_slice hP hCL sl_err 241 5756 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5752 (by decide) (by decide)) (by rfl)

theorem c_5760 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5760) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000130#64)) := by
  exact fetch_slice hP hCL sl_err 242 5760 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5752 (by decide) (by decide)) (by rfl)

theorem c_5764 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5764) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5764))) := by
  have h : T.relocAt? 5764 = some ⟨5764, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5764, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5764 = 0x94000000#32 := word_of sl_err 243 5764 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5768 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5768) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000158#64)) := by
  exact fetch_slice hP hCL sl_err 244 5768 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5768 (by decide) (by decide)) (by rfl)

theorem c_5772 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5772) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000138#64)) := by
  exact fetch_slice hP hCL sl_err 245 5772 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5768 (by decide) (by decide)) (by rfl)

theorem c_5776 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5776) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000148#64)) := by
  exact fetch_slice hP hCL sl_err 246 5776 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5768 (by decide) (by decide)) (by rfl)

theorem c_5780 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5780) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5780))) := by
  have h : T.relocAt? 5780 = some ⟨5780, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5780, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5780 = 0x94000000#32 := word_of sl_err 247 5780 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5784 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5784) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000170#64)) := by
  exact fetch_slice hP hCL sl_err 248 5784 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5784 (by decide) (by decide)) (by rfl)

theorem c_5788 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5788) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000150#64)) := by
  exact fetch_slice hP hCL sl_err 249 5788 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5784 (by decide) (by decide)) (by rfl)

theorem c_5792 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5792) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000160#64)) := by
  exact fetch_slice hP hCL sl_err 250 5792 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5784 (by decide) (by decide)) (by rfl)

theorem c_5796 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5796) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5796))) := by
  have h : T.relocAt? 5796 = some ⟨5796, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5796, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5796 = 0x94000000#32 := word_of sl_err 251 5796 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5800 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5800) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000188#64)) := by
  exact fetch_slice hP hCL sl_err 252 5800 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5800 (by decide) (by decide)) (by rfl)

theorem c_5804 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5804) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64)) := by
  exact fetch_slice hP hCL sl_err 253 5804 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5800 (by decide) (by decide)) (by rfl)

theorem c_5808 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5808) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000178#64)) := by
  exact fetch_slice hP hCL sl_err 254 5808 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5800 (by decide) (by decide)) (by rfl)

theorem c_5812 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5812) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5812))) := by
  have h : T.relocAt? 5812 = some ⟨5812, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5812, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5812 = 0x94000000#32 := word_of sl_err 255 5812 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5816 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5816) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 256 5816 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5816 (by decide) (by decide)) (by rfl)

theorem c_5820 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5820) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 257 5820 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5816 (by decide) (by decide)) (by rfl)

theorem c_5824 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5824) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_err 258 5824 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5816 (by decide) (by decide)) (by rfl)

theorem c_5828 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5828) =
      some (.b ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5828))) := by
  have h : T.relocAt? 5828 = some ⟨5828, .jump26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5828, .jump26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5828 = 0x14000000#32 := word_of sl_err 259 5828 (by rfl) (by decide)
  rw [fetch_b hP hCL h rfl (bb_5 _) (wk_5) hw, ht]

theorem seg_11336 : (bsslAeadText.relocs.all fun r => decide (r.off < 11336 ∨ 11336 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11364 : (bsslAeadText.relocs.all fun r => decide (r.off < 11364 ∨ 11364 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11372 : (bsslAeadText.relocs.all fun r => decide (r.off < 11372 ∨ 11372 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11384 : (bsslAeadText.relocs.all fun r => decide (r.off < 11384 ∨ 11384 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11400 : (bsslAeadText.relocs.all fun r => decide (r.off < 11400 ∨ 11400 + 28 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11476 : (bsslAeadText.relocs.all fun r => decide (r.off < 11476 ∨ 11476 + 20 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11504 : (bsslAeadText.relocs.all fun r => decide (r.off < 11504 ∨ 11504 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11520 : (bsslAeadText.relocs.all fun r => decide (r.off < 11520 ∨ 11520 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11536 : (bsslAeadText.relocs.all fun r => decide (r.off < 11536 ∨ 11536 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11548 : (bsslAeadText.relocs.all fun r => decide (r.off < 11548 ∨ 11548 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11564 : (bsslAeadText.relocs.all fun r => decide (r.off < 11564 ∨ 11564 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11584 : (bsslAeadText.relocs.all fun r => decide (r.off < 11584 ∨ 11584 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11604 : (bsslAeadText.relocs.all fun r => decide (r.off < 11604 ∨ 11604 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11612 : (bsslAeadText.relocs.all fun r => decide (r.off < 11612 ∨ 11612 + 20 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11636 : (bsslAeadText.relocs.all fun r => decide (r.off < 11636 ∨ 11636 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11648 : (bsslAeadText.relocs.all fun r => decide (r.off < 11648 ∨ 11648 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11656 : (bsslAeadText.relocs.all fun r => decide (r.off < 11656 ∨ 11656 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_11668 : (bsslAeadText.relocs.all fun r => decide (r.off < 11668 ∨ 11668 + 32 ≤ r.off)) = true := by
  decide +kernel

theorem c_11336 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11336) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) := by
  exact fetch_slice hP hCL sl_tl 0 11336 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11336 (by decide) (by decide)) (by rfl)

theorem c_11340 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11340) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_tl 1 11340 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11336 (by decide) (by decide)) (by rfl)

theorem c_11344 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11344) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 2 11344 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11336 (by decide) (by decide)) (by rfl)

theorem a_11348 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11356) (upd r 0x00#5 (pl.ρ "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]")) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11348) r sp ps m v) Q := by
  have h1 : T.relocAt? 11348 = some ⟨11348, .adrpHi21, "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (11348 + 4) = some ⟨11352, .addLo12, "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11348, .adrpHi21, "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_11
  refine adrp_add (n := 0x00#5) (w1 := 0x90000000#32) (w2 := 0x91000000#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem a_11356 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11364) (upd r 0x01#5 (pl.base + BitVec.ofNat 64 11432)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11356) r sp ps m v) Q := by
  have h1 : T.relocAt? 11356 = some ⟨11356, .adrpHi21, "_ZN4bsslL17thread_local_initEv [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (11356 + 4) = some ⟨11360, .addLo12, "_ZN4bsslL17thread_local_initEv [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11356, .adrpHi21, "_ZN4bsslL17thread_local_initEv [crypto_thread_pthread_cc]", 0, false⟩ = (pl.base + BitVec.ofNat 64 11432) :=
    target_symbol (o := 11432) rfl rfl lk_12
  refine adrp_add (n := 0x01#5) (w1 := 0x90000001#32) (w2 := 0x91000021#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem c_11364 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11364) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by
  exact fetch_slice hP hCL sl_tl 7 11364 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11364 (by decide) (by decide)) (by rfl)

theorem c_11368 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11368) =
      some (.bl ((pl.ρ "pthread_once") - (pl.base + BitVec.ofNat 64 11368))) := by
  have h : T.relocAt? 11368 = some ⟨11368, .call26, "pthread_once", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11368, .call26, "pthread_once", 0, false⟩ = (pl.ρ "pthread_once") :=
    target_extern rfl rfl lk_13
  have hw : T.wordAt 11368 = 0x94000000#32 := word_of sl_tl 8 11368 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_9 _) (wk_9) hw, ht]

theorem c_11372 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11372) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x00#5) 0x0000000000000038#64) := by
  exact fetch_slice hP hCL sl_tl 9 11372 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11372 (by decide) (by decide)) (by rfl)

theorem c_11376 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11376) =
      some (.adr true (.gpr 0x08#5) (pageOf (pl.ρ "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]") - pageOf (pl.base + BitVec.ofNat 64 11376))) := by
  have h : T.relocAt? 11376 = some ⟨11376, .adrpHi21, "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11376, .adrpHi21, "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_14
  have hw : T.wordAt 11376 = 0x90000008#32 := word_of sl_tl 10 11376 (by rfl) (by decide)
  rw [fetch_adrp hP hCL h rfl (by decide +kernel) hw (by decide), ht]
  rfl

theorem c_11380 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11380) =
      some (.ldr .W32 .W32 false (.gpr 0x08#5) (.Offset (.gpr 0x08#5) ((pl.ρ "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]") &&& 0xfff#64))) := by
  have h : T.relocAt? 11380 = some ⟨11380, .ldst32Lo12, "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11380, .ldst32Lo12, "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_14
  have hw : T.wordAt 11380 = 0xb9400108#32 := word_of sl_tl 11 11380 (by rfl) (by decide)
  rw [fetch_ldr32lo hP hCL h rfl (by decide +kernel) (by decide +kernel) hw (by decide), ht]
  rfl

theorem c_11384 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11384) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x08#5) 0x000000000000001c#64) := by
  exact fetch_slice hP hCL sl_tl 12 11384 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11384 (by decide) (by decide)) (by rfl)

theorem c_11388 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11388) =
      some (.adr true (.gpr 0x08#5) (pageOf (pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") - pageOf (pl.base + BitVec.ofNat 64 11388))) := by
  have h : T.relocAt? 11388 = some ⟨11388, .adrpHi21, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11388, .adrpHi21, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_15
  have hw : T.wordAt 11388 = 0x90000008#32 := word_of sl_tl 13 11388 (by rfl) (by decide)
  rw [fetch_adrp hP hCL h rfl (by decide +kernel) hw (by decide), ht]
  rfl

theorem c_11392 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11392) =
      some (.ldr .W32 .W32 false (.gpr 0x00#5) (.Offset (.gpr 0x08#5) ((pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") &&& 0xfff#64))) := by
  have h : T.relocAt? 11392 = some ⟨11392, .ldst32Lo12, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11392, .ldst32Lo12, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_15
  have hw : T.wordAt 11392 = 0xb9400100#32 := word_of sl_tl 14 11392 (by rfl) (by decide)
  rw [fetch_ldr32lo hP hCL h rfl (by decide +kernel) (by decide +kernel) hw (by decide), ht]
  rfl

theorem c_11396 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11396) =
      some (.bl ((pl.ρ "pthread_getspecific") - (pl.base + BitVec.ofNat 64 11396))) := by
  have h : T.relocAt? 11396 = some ⟨11396, .call26, "pthread_getspecific", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11396, .call26, "pthread_getspecific", 0, false⟩ = (pl.ρ "pthread_getspecific") :=
    target_extern rfl rfl lk_16
  have hw : T.wordAt 11396 = 0x94000000#32 := word_of sl_tl 15 11396 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_10 _) (wk_10) hw, ht]

theorem c_11400 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11400) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64) := by
  exact fetch_slice hP hCL sl_tl 16 11400 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11400 (by decide) (by decide)) (by rfl)

theorem c_11404 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11404) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ExtendType.UXTW) 3)) := by
  exact fetch_slice hP hCL sl_tl 17 11404 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11400 (by decide) (by decide)) (by rfl)

theorem c_11408 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11408) =
      some (Arm64.Instr.b 0x0000000000000008#64) := by
  exact fetch_slice hP hCL sl_tl 18 11408 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11400 (by decide) (by decide)) (by rfl)

theorem c_11412 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11412) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 19 11412 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11400 (by decide) (by decide)) (by rfl)

theorem c_11416 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11416) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_tl 20 11416 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11400 (by decide) (by decide)) (by rfl)

theorem c_11420 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11420) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_tl 21 11420 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11400 (by decide) (by decide)) (by rfl)

theorem c_11424 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11424) =
      some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by
  exact fetch_slice hP hCL sl_tl 22 11424 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11400 (by decide) (by decide)) (by rfl)

theorem c_11484 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11484) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffc0#64)) := by
  exact fetch_slice hP hCL sl_tl 37 11484 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11476 (by decide) (by decide)) (by rfl)

theorem c_11488 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11488) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_tl 38 11488 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11476 (by decide) (by decide)) (by rfl)

theorem c_11492 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11492) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 39 11492 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11476 (by decide) (by decide)) (by rfl)

theorem a_11496 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11504) (upd r 0x00#5 (pl.ρ "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]")) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11496) r sp ps m v) Q := by
  have h1 : T.relocAt? 11496 = some ⟨11496, .adrpHi21, "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (11496 + 4) = some ⟨11500, .addLo12, "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11496, .adrpHi21, "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_11
  refine adrp_add (n := 0x00#5) (w1 := 0x90000000#32) (w2 := 0x91000000#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem c_11504 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11504) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) := by
  exact fetch_slice hP hCL sl_tl 42 11504 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11504 (by decide) (by decide)) (by rfl)

theorem c_11508 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11508) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 43 11508 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11504 (by decide) (by decide)) (by rfl)

theorem a_11512 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11520) (upd r 0x01#5 (pl.base + BitVec.ofNat 64 11432)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11512) r sp ps m v) Q := by
  have h1 : T.relocAt? 11512 = some ⟨11512, .adrpHi21, "_ZN4bsslL17thread_local_initEv [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (11512 + 4) = some ⟨11516, .addLo12, "_ZN4bsslL17thread_local_initEv [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11512, .adrpHi21, "_ZN4bsslL17thread_local_initEv [crypto_thread_pthread_cc]", 0, false⟩ = (pl.base + BitVec.ofNat 64 11432) :=
    target_symbol (o := 11432) rfl rfl lk_12
  refine adrp_add (n := 0x01#5) (w1 := 0x90000001#32) (w2 := 0x91000021#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem c_11520 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11520) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_tl 46 11520 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11520 (by decide) (by decide)) (by rfl)

theorem c_11524 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11524) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by
  exact fetch_slice hP hCL sl_tl 47 11524 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11520 (by decide) (by decide)) (by rfl)

theorem c_11528 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11528) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 48 11528 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11520 (by decide) (by decide)) (by rfl)

theorem c_11532 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11532) =
      some (.bl ((pl.ρ "pthread_once") - (pl.base + BitVec.ofNat 64 11532))) := by
  have h : T.relocAt? 11532 = some ⟨11532, .call26, "pthread_once", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11532, .call26, "pthread_once", 0, false⟩ = (pl.ρ "pthread_once") :=
    target_extern rfl rfl lk_13
  have hw : T.wordAt 11532 = 0x94000000#32 := word_of sl_tl 49 11532 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_9 _) (wk_9) hw, ht]

theorem c_11536 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11536) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x00#5) 0x00000000000000a4#64) := by
  exact fetch_slice hP hCL sl_tl 50 11536 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11536 (by decide) (by decide)) (by rfl)

theorem c_11540 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11540) =
      some (.adr true (.gpr 0x08#5) (pageOf (pl.ρ "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]") - pageOf (pl.base + BitVec.ofNat 64 11540))) := by
  have h : T.relocAt? 11540 = some ⟨11540, .adrpHi21, "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11540, .adrpHi21, "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_14
  have hw : T.wordAt 11540 = 0x90000008#32 := word_of sl_tl 51 11540 (by rfl) (by decide)
  rw [fetch_adrp hP hCL h rfl (by decide +kernel) hw (by decide), ht]
  rfl

theorem c_11544 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11544) =
      some (.ldr .W32 .W32 false (.gpr 0x08#5) (.Offset (.gpr 0x08#5) ((pl.ρ "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]") &&& 0xfff#64))) := by
  have h : T.relocAt? 11544 = some ⟨11544, .ldst32Lo12, "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11544, .ldst32Lo12, "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_14
  have hw : T.wordAt 11544 = 0xb9400108#32 := word_of sl_tl 52 11544 (by rfl) (by decide)
  rw [fetch_ldr32lo hP hCL h rfl (by decide +kernel) (by decide +kernel) hw (by decide), ht]
  rfl

theorem c_11548 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11548) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x08#5) 0x0000000000000078#64) := by
  exact fetch_slice hP hCL sl_tl 53 11548 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11548 (by decide) (by decide)) (by rfl)

theorem c_11552 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11552) =
      some (.adr true (.gpr 0x17#5) (pageOf (pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") - pageOf (pl.base + BitVec.ofNat 64 11552))) := by
  have h : T.relocAt? 11552 = some ⟨11552, .adrpHi21, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11552, .adrpHi21, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_15
  have hw : T.wordAt 11552 = 0x90000017#32 := word_of sl_tl 54 11552 (by rfl) (by decide)
  rw [fetch_adrp hP hCL h rfl (by decide +kernel) hw (by decide), ht]
  rfl

theorem c_11556 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11556) =
      some (.ldr .W32 .W32 false (.gpr 0x00#5) (.Offset (.gpr 0x17#5) ((pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") &&& 0xfff#64))) := by
  have h : T.relocAt? 11556 = some ⟨11556, .ldst32Lo12, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11556, .ldst32Lo12, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_15
  have hw : T.wordAt 11556 = 0xb94002e0#32 := word_of sl_tl 55 11556 (by rfl) (by decide)
  rw [fetch_ldr32lo hP hCL h rfl (by decide +kernel) (by decide +kernel) hw (by decide), ht]
  rfl

theorem c_11560 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11560) =
      some (.bl ((pl.ρ "pthread_getspecific") - (pl.base + BitVec.ofNat 64 11560))) := by
  have h : T.relocAt? 11560 = some ⟨11560, .call26, "pthread_getspecific", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11560, .call26, "pthread_getspecific", 0, false⟩ = (pl.ρ "pthread_getspecific") :=
    target_extern rfl rfl lk_16
  have hw : T.wordAt 11560 = 0x94000000#32 := word_of sl_tl 56 11560 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_10 _) (wk_10) hw, ht]

theorem c_11564 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11564) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 57 11564 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11564 (by decide) (by decide)) (by rfl)

theorem c_11568 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11568) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x0000000000000038#64) := by
  exact fetch_slice hP hCL sl_tl 58 11568 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11564 (by decide) (by decide)) (by rfl)

theorem a_11572 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11580) (upd r 0x00#5 (pl.ρ "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]")) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11572) r sp ps m v) Q := by
  have h1 : T.relocAt? 11572 = some ⟨11572, .adrpHi21, "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (11572 + 4) = some ⟨11576, .addLo12, "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11572, .adrpHi21, "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_20
  refine adrp_add (n := 0x00#5) (w1 := 0x90000000#32) (w2 := 0x91000000#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem c_11580 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11580) =
      some (.bl ((pl.ρ "pthread_mutex_lock") - (pl.base + BitVec.ofNat 64 11580))) := by
  have h : T.relocAt? 11580 = some ⟨11580, .call26, "pthread_mutex_lock", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11580, .call26, "pthread_mutex_lock", 0, false⟩ = (pl.ρ "pthread_mutex_lock") :=
    target_extern rfl rfl lk_21
  have hw : T.wordAt 11580 = 0x94000000#32 := word_of sl_tl 61 11580 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_13 _) (wk_13) hw, ht]

theorem c_11584 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11584) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x00#5) 0x0000000000000054#64) := by
  exact fetch_slice hP hCL sl_tl 62 11584 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11584 (by decide) (by decide)) (by rfl)

theorem a_11588 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11596) (upd r 0x08#5 (pl.ρ "_ZN4bsslL13g_destructorsE [crypto_thread_pthread_cc]")) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11588) r sp ps m v) Q := by
  have h1 : T.relocAt? 11588 = some ⟨11588, .adrpHi21, "_ZN4bsslL13g_destructorsE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (11588 + 4) = some ⟨11592, .addLo12, "_ZN4bsslL13g_destructorsE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11588, .adrpHi21, "_ZN4bsslL13g_destructorsE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL13g_destructorsE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_22
  refine adrp_add (n := 0x08#5) (w1 := 0x90000008#32) (w2 := 0x91000108#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem a_11596 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11604) (upd r 0x00#5 (pl.ρ "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]")) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 11596) r sp ps m v) Q := by
  have h1 : T.relocAt? 11596 = some ⟨11596, .adrpHi21, "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (11596 + 4) = some ⟨11600, .addLo12, "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11596, .adrpHi21, "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_20
  refine adrp_add (n := 0x00#5) (w1 := 0x90000000#32) (w2 := 0x91000000#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem c_11604 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11604) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ExtendType.UXTW) 3)) := by
  exact fetch_slice hP hCL sl_tl 67 11604 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11604 (by decide) (by decide)) (by rfl)

theorem c_11608 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11608) =
      some (.bl ((pl.ρ "pthread_mutex_unlock") - (pl.base + BitVec.ofNat 64 11608))) := by
  have h : T.relocAt? 11608 = some ⟨11608, .call26, "pthread_mutex_unlock", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11608, .call26, "pthread_mutex_unlock", 0, false⟩ = (pl.ρ "pthread_mutex_unlock") :=
    target_extern rfl rfl lk_23
  have hw : T.wordAt 11608 = 0x94000000#32 := word_of sl_tl 68 11608 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_14 _) (wk_14) hw, ht]

theorem c_11612 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11612) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0001#16 0) := by
  exact fetch_slice hP hCL sl_tl 69 11612 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11612 (by decide) (by decide)) (by rfl)

theorem c_11616 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11616) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ExtendType.UXTW) 3)) := by
  exact fetch_slice hP hCL sl_tl 70 11616 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11612 (by decide) (by decide)) (by rfl)

theorem c_11620 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11620) =
      some (Arm64.Instr.b 0x000000000000003c#64) := by
  exact fetch_slice hP hCL sl_tl 71 11620 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11612 (by decide) (by decide)) (by rfl)

theorem c_11624 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11624) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0001#16 0) := by
  exact fetch_slice hP hCL sl_tl 72 11624 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11612 (by decide) (by decide)) (by rfl)

theorem c_11628 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11628) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0028#16 0) := by
  exact fetch_slice hP hCL sl_tl 73 11628 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11612 (by decide) (by decide)) (by rfl)

theorem c_11632 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11632) =
      some (.bl ((pl.ρ "calloc") - (pl.base + BitVec.ofNat 64 11632))) := by
  have h : T.relocAt? 11632 = some ⟨11632, .call26, "calloc", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11632, .call26, "calloc", 0, false⟩ = (pl.ρ "calloc") :=
    target_extern rfl rfl lk_2
  have hw : T.wordAt 11632 = 0x94000000#32 := word_of sl_tl 74 11632 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_2 _) (wk_2) hw, ht]

theorem c_11636 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11636) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64) := by
  exact fetch_slice hP hCL sl_tl 75 11636 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11636 (by decide) (by decide)) (by rfl)

theorem c_11640 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11640) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 76 11640 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11636 (by decide) (by decide)) (by rfl)

theorem c_11644 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11644) =
      some (.ldr .W32 .W32 false (.gpr 0x00#5) (.Offset (.gpr 0x17#5) ((pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") &&& 0xfff#64))) := by
  have h : T.relocAt? 11644 = some ⟨11644, .ldst32Lo12, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11644, .ldst32Lo12, "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 0, false⟩ = (pl.ρ "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]") :=
    target_extern rfl rfl lk_15
  have hw : T.wordAt 11644 = 0xb94002e0#32 := word_of sl_tl 77 11644 (by rfl) (by decide)
  rw [fetch_ldr32lo hP hCL h rfl (by decide +kernel) (by decide +kernel) hw (by decide), ht]
  rfl

theorem c_11648 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11648) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 78 11648 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11648 (by decide) (by decide)) (by rfl)

theorem c_11652 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11652) =
      some (.bl ((pl.ρ "pthread_setspecific") - (pl.base + BitVec.ofNat 64 11652))) := by
  have h : T.relocAt? 11652 = some ⟨11652, .call26, "pthread_setspecific", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11652, .call26, "pthread_setspecific", 0, false⟩ = (pl.ρ "pthread_setspecific") :=
    target_extern rfl rfl lk_24
  have hw : T.wordAt 11652 = 0x94000000#32 := word_of sl_tl 79 11652 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_15 _) (wk_15) hw, ht]

theorem c_11656 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11656) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x00#5) 0xffffffffffffffac#64) := by
  exact fetch_slice hP hCL sl_tl 80 11656 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11656 (by decide) (by decide)) (by rfl)

theorem c_11660 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11660) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 81 11660 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11656 (by decide) (by decide)) (by rfl)

theorem c_11664 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11664) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 11664))) := by
  have h : T.relocAt? 11664 = some ⟨11664, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨11664, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 11664 = 0x94000000#32 := word_of sl_tl 82 11664 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_11668 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11668) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 83 11668 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11668 (by decide) (by decide)) (by rfl)

theorem c_11672 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11672) =
      some (Arm64.Instr.blr (Arm64.Reg.gpr 0x14#5)) := by
  exact fetch_slice hP hCL sl_tl 84 11672 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11668 (by decide) (by decide)) (by rfl)

theorem c_11676 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11676) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_tl 85 11676 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11668 (by decide) (by decide)) (by rfl)

theorem c_11680 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11680) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) := by
  exact fetch_slice hP hCL sl_tl 86 11680 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11668 (by decide) (by decide)) (by rfl)

theorem c_11684 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11684) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_tl 87 11684 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11668 (by decide) (by decide)) (by rfl)

theorem c_11688 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11688) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_tl 88 11688 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11668 (by decide) (by decide)) (by rfl)

theorem c_11692 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11692) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000040#64)) := by
  exact fetch_slice hP hCL sl_tl 89 11692 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11668 (by decide) (by decide)) (by rfl)

theorem c_11696 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11696) =
      some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by
  exact fetch_slice hP hCL sl_tl 90 11696 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_11668 (by decide) (by decide)) (by rfl)

end AeadNoLeaksTl
end

section
/-! Instruction rules the shared library lacks, and calls with a maybe-reliable C library. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl

theorem zext32_eq_zero (x : BitVec 32) : BitVec.setWidth 64 x = 0#64 ↔ x = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    have := x.isLt
    omega
  · intro h; rw [h]; rfl

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : (r t).truncate 32 = 0#32 <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, zext32_eq_zero, ht, h] <;>
    simp_all [zext32_eq_zero]

theorem ex_cbnz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : (r t).truncate 32 = 0#32 <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, zext32_eq_zero, ht, h] <;>
    simp_all [zext32_eq_zero]

theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn]

theorem ex_mov32_xzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

theorem ex_ldr64_uxtw (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + extendVal .W64 (r k) .UXTW 3) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTW 3))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (m.read64 (r n + extendVal .W64 (r k) .UXTW 3))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn, hk,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_str64_uxtw (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + extendVal .W64 (r k) .UXTW 3) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTW 3))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + extendVal .W64 (r k) .UXTW 3) (r t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn, hk,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_mov_xzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd]

theorem ex_stp64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw1 : m.canWrite (r n + off) 8 = true) (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## A hook that is either the plain contract or the reliable one -/

/-- As `maybeReliable`, for contracts that also leave the trace unchanged (`Spec.keepsTrace`): the hooks
are the `keepsTrace` forms of `plain` and `strong`, and the postcondition gives the `keepsTrace` form of
`plain`'s. -/
theorem maybeReliableK {α : Type} {env : LibEnv} {ex : String → Option (State → State)} {e : String}
    (plain strong : Spec α) (hp : HookSat ex e plain.keepsTrace)
    (hs : env.reliable = true → HookSat ex e strong.keepsTrace)
    (hpre : strong.pre = plain.pre)
    (hpan : strong.onPanic = plain.onPanic) (hexit : strong.onExit = plain.onExit)
    (hoom : strong.onOom = plain.onOom)
    (ok : α → State → State → Prop)
    (hpost : ∀ x s0 sf, strong.post x s0 sf = (⌜ok x s0 sf⌝ ∗ plain.post x s0 sf)) :
    ∃ spec : Spec α, HookSat ex e spec ∧ spec.pre = plain.pre ∧ spec.onPanic = plain.onPanic ∧
      spec.onExit = plain.onExit ∧ spec.onOom = plain.onOom ∧
      ∀ (x : α) (s0 sf : State) (m : Memory) (F : SepProp), (m ⊨ spec.post x s0 sf ∗ F) →
        (env.reliable = true → ok x s0 sf) ∧ (m ⊨ plain.keepsTrace.post x s0 sf ∗ F) := by
  by_cases h : env.reliable = true
  · refine ⟨strong.keepsTrace, hs h, hpre, hpan, hexit, hoom, fun x s0 sf m F hm => ?_⟩
    simp only [Spec.keepsTrace] at hm ⊢
    rw [hpost, sepConj_assoc, sat_pure_sep, sepConj_assoc, sat_pure_sep] at hm
    refine ⟨fun _ => hm.2.1, ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨hm.1, hm.2.2⟩
  · exact ⟨plain.keepsTrace, hp, hpre ▸ rfl, hpan ▸ rfl, hexit ▸ rfl, hoom ▸ rfl,
      fun x s0 sf m F hm => ⟨fun h' => (h h').elim, hm⟩⟩

theorem extendVal_uxtw0 (x : BitVec 64) (h : x.truncate 32 = 0#32) :
    extendVal .W64 x .UXTW 3 = 0#64 := by
  simp only [extendVal, h]
  rfl

theorem leN8 (x : BitVec 64) : leN 8 x.toNat = unpack64 x := by
  simp only [leN, unpack64, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

end AeadNoLeaksTl
end

section
/-! `thread_local_init` (`crypto/thread_pthread.cc`), text offset 11432. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

theorem adrp_val (a b : BitVec 64) : pageOf a + (pageOf b - pageOf a) = pageOf b := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

end AeadNoLeaksTl
end

section
/-! The thread-local layer of the calling thread, unfolded into phases, and the
`pthread_once(…, thread_local_init)` call that `CRYPTO_get_thread_local` and
`CRYPTO_set_thread_local` make. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

/-- `g_destructors`: slot 0 `NULL` or `err_state_free`, the latter whenever the thread has an error state. -/
def tlD (env : LibEnv) (o : TlBlocks) : SepProp :=
  ∃∗ d : BitVec 64, ⌜(d = 0#64 ∨ d = addr env.pl errFreeSym) ∧ (o.hasState = true → d = addr env.pl errFreeSym)⌝ ∗
    (env.pl.ρ destructorsSym ↦ₛ (leN 8 d.toNat ++ zeros 32))

/-- `g_destructors_lock`. -/
def tlL (env : LibEnv) : SepProp :=
  ∃∗ z : Bool, if z then env.pl.ρ lockSym ↦ₛ zeros 40 else env.T.mutexUnlocked (env.pl.ρ lockSym)

/-- The array and error state blocks of `o`. -/
def tlB (env : LibEnv) : TlBlocks → SepProp
  | .none => emp
  | .array a => Libc.AllocLog.blockWith env.A a (zeros arraySize)
  | .both a e => Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗ errState env.A e

/-- The once flag and the thread's blocks of `tlRest`, beyond `g_destructors` and its lock. -/
def tlMid (env : LibEnv) (o : TlBlocks) (made : Bool) : SepProp :=
  match o with
  | .none =>
    if made then env.T.onceDone (env.pl.ρ onceSym)
    else
      ∃∗ fresh : Bool,
        if fresh then (env.pl.ρ onceSym ↦ₛ zeros 4) ∗ env.T.keyFree
        else ⌜env.reliable = false⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ env.T.keyFree
  | .array a =>
    ⌜made = true⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ Libc.AllocLog.blockWith env.A a (zeros arraySize)
  | .both a e =>
    ⌜made = true⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
      Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗ errState env.A e

theorem tlState_eq (env : LibEnv) (o : TlBlocks) :
    tlState env o = ∃∗ made : Bool, (tlD env o ∗ tlL env ∗ tlMid env o made) ∗ tsdView env o made := by
  unfold tlState tlRest tlD tlL tlMid
  rfl

inductive TlPhase where
  | fresh
  | noKey
  | key (k : BitVec 32)

/-- The phase-dependent part of `tlState`. -/
def tlP (env : LibEnv) (o : TlBlocks) (ph : TlPhase) : SepProp :=
  match ph with
  | .fresh =>
    ⌜o = .none⌝ ∗ (env.pl.ρ onceSym ↦ₛ zeros 4) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
      memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree
  | .noKey =>
    ⌜env.reliable = false ∧ o = .none⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
      (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree
  | .key k =>
    env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ (env.pl.ρ keySym ↦₃₂ k) ∗
      env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ tlB env o

theorem sat_ex_front {m : Memory} {α : Type} {P : α → SepProp} {Q : SepProp}
    (h : m ⊨ (∃∗ x, P x) ∗ Q) : ∃ x, m ⊨ P x ∗ Q := by
  rw [sepExists_sepConj, sat_sepExists] at h; exact h

theorem tlState_unfold {env : LibEnv} {o : TlBlocks} {m : Memory} {F : SepProp}
    (h : m ⊨ tlState env o ∗ F) :
    ∃ ph : TlPhase, m ⊨ tlD env o ∗ tlL env ∗ tlP env o ph ∗ F := by
  rw [tlState_eq] at h
  obtain ⟨made, h⟩ := sat_ex_front h
  generalize tlD env o = D at h ⊢
  generalize tlL env = L at h ⊢
  cases made <;> cases o <;> simp only [tlMid, tsdView, TlBlocks.arrayAddr, Bool.false_eq_true, if_false,
    if_true, pure_sepConj_eq True trivial] at h
  · -- not made, no blocks
    obtain ⟨fresh, h2⟩ := sat_ex_front (Satisfies.of_eq h (Q := (∃∗ fresh : Bool, if fresh = true then
        (env.pl.ρ onceSym ↦ₛ zeros 4) ∗ env.T.keyFree
        else ⌜env.reliable = false⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ env.T.keyFree) ∗
        (D ∗ L ∗ ((env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4) ∗ F)) (by ac_rfl))
    cases fresh with
    | true =>
      refine ⟨.fresh, ?_⟩
      simp only [if_true] at h2
      refine Satisfies.of_eq ((sat_pure_sep (φ := TlBlocks.none = TlBlocks.none)).mpr ⟨rfl, h2⟩) ?_
      simp only [tlP]; ac_rfl
    | false =>
      simp only [Bool.false_eq_true, if_false] at h2
      have h3 : m ⊨ ⌜env.reliable = false⌝ ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ env.T.keyFree ∗
          ((env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4) ∗ F) :=
        Satisfies.of_eq h2 (by ac_rfl)
      obtain ⟨hr, h4⟩ := sat_pure_sep.mp h3
      refine ⟨.noKey, ?_⟩
      refine Satisfies.of_eq ((sat_pure_sep (φ := env.reliable = false ∧ TlBlocks.none = TlBlocks.none)).mpr
        ⟨⟨hr, rfl⟩, h4⟩) ?_
      simp only [tlP]; ac_rfl
  · -- not made, array: impossible
    exfalso
    have h3 : m ⊨ ⌜False⌝ ∗ (D ∗ L ∗ ⌜TlBlocks.array _ = TlBlocks.none⌝ ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        Libc.AllocLog.blockWith env.A _ (zeros arraySize) ∗ F) := Satisfies.of_eq h (by ac_rfl)
    exact (sat_pure_sep.mp h3).1
  · exfalso
    have h3 : m ⊨ ⌜False⌝ ∗ (D ∗ L ∗ ⌜TlBlocks.both _ _ = TlBlocks.none⌝ ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        Libc.AllocLog.blockWith env.A _ (leN 8 (BitVec.toNat _) ++ zeros 32) ∗ errState env.A _ ∗ F) :=
      Satisfies.of_eq h (by ac_rfl)
    exact (sat_pure_sep.mp h3).1
  · obtain ⟨k, h2⟩ := sat_ex_front (Satisfies.of_eq h (Q := (∃∗ k : BitVec 32, (env.pl.ρ keySym ↦₃₂ k) ∗
        env.T.tsd k (addr env.pl tldSym) 0#64) ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F)) (by ac_rfl))
    exact ⟨.key k, Satisfies.of_eq h2 (by simp only [tlP, tlB, TlBlocks.arrayAddr, sepConj_emp]; ac_rfl)⟩
  · obtain ⟨k, h2⟩ := sat_ex_front (Satisfies.of_eq h (Q := (∃∗ k : BitVec 32, (env.pl.ρ keySym ↦₃₂ k) ∗
        env.T.tsd k (addr env.pl tldSym) _) ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        Libc.AllocLog.blockWith env.A _ (zeros arraySize) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F)) (by ac_rfl))
    exact ⟨.key k, Satisfies.of_eq h2 (by simp only [tlP, tlB, TlBlocks.arrayAddr]; ac_rfl)⟩
  · obtain ⟨k, h2⟩ := sat_ex_front (Satisfies.of_eq h (Q := (∃∗ k : BitVec 32, (env.pl.ρ keySym ↦₃₂ k) ∗
        env.T.tsd k (addr env.pl tldSym) _) ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        Libc.AllocLog.blockWith env.A _ (leN 8 (BitVec.toNat _) ++ zeros 32) ∗ errState env.A _ ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F)) (by ac_rfl))
    exact ⟨.key k, Satisfies.of_eq h2 (by simp only [tlP, tlB, TlBlocks.arrayAddr]; ac_rfl)⟩

theorem tlState_fold {env : LibEnv} {o : TlBlocks} {m : Memory} {F : SepProp} {ph : TlPhase}
    (hph : ph ≠ .fresh) (h : m ⊨ tlD env o ∗ tlL env ∗ tlP env o ph ∗ F) : m ⊨ tlState env o ∗ F := by
  rw [tlState_eq, sepExists_sepConj, sat_sepExists]
  generalize tlD env o = D at h ⊢
  generalize tlL env = L at h ⊢
  cases ph with
  | fresh => exact (hph rfl).elim
  | noKey =>
    refine ⟨false, ?_⟩
    simp only [tlP] at h
    have h2 : m ⊨ ⌜env.reliable = false ∧ o = TlBlocks.none⌝ ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree ∗ F) :=
      Satisfies.of_eq h (by ac_rfl)
    obtain ⟨⟨hr, ho⟩, h3⟩ := sat_pure_sep.mp h2
    subst ho
    simp only [tlMid, tsdView, Bool.false_eq_true, if_false, pure_sepConj_eq True trivial]
    have h4 : m ⊨ (∃∗ fresh : Bool, if fresh = true then (env.pl.ρ onceSym ↦ₛ zeros 4) ∗ env.T.keyFree
        else ⌜env.reliable = false⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ env.T.keyFree) ∗
        (D ∗ L ∗ ((env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4) ∗ F) := by
      rw [sepExists_sepConj, sat_sepExists]
      refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      refine Satisfies.of_eq ((sat_pure_sep (φ := env.reliable = false)).mpr ⟨hr, h3⟩) (by ac_rfl)
    exact Satisfies.of_eq h4 (by ac_rfl)
  | key k =>
    refine ⟨true, ?_⟩
    simp only [tlP] at h
    rcases o with _ | a | ⟨a, e⟩ <;> simp only [tlMid, tsdView, TlBlocks.arrayAddr, tlB, if_true,
      pure_sepConj_eq True trivial, sepConj_emp] at h ⊢
    · have h2 : m ⊨ (∃∗ k' : BitVec 32, (env.pl.ρ keySym ↦₃₂ k') ∗ env.T.tsd k' (addr env.pl tldSym) 0#64) ∗
          (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F) := by
        rw [sepExists_sepConj, sat_sepExists]
        exact ⟨k, Satisfies.of_eq h (by ac_rfl)⟩
      exact Satisfies.of_eq h2 (by ac_rfl)
    · have h2 : m ⊨ (∃∗ k' : BitVec 32, (env.pl.ρ keySym ↦₃₂ k') ∗ env.T.tsd k' (addr env.pl tldSym) a) ∗
          (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ Libc.AllocLog.blockWith env.A a (zeros arraySize) ∗
            (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F) := by
        rw [sepExists_sepConj, sat_sepExists]
        exact ⟨k, Satisfies.of_eq h (by ac_rfl)⟩
      exact Satisfies.of_eq h2 (by ac_rfl)
    · have h2 : m ⊨ (∃∗ k' : BitVec 32, (env.pl.ρ keySym ↦₃₂ k') ∗ env.T.tsd k' (addr env.pl tldSym) a) ∗
          (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
            Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗ errState env.A e ∗
            (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F) := by
        rw [sepExists_sepConj, sat_sepExists]
        exact ⟨k, Satisfies.of_eq h (by ac_rfl)⟩
      exact Satisfies.of_eq h2 (by ac_rfl)

theorem addr_tli (pl : Placement) : addr pl tliSym = pl.base + BitVec.ofNat 64 11432 :=
  fnAddr_of (by decide +kernel)

theorem zeros4 : (zeros 4 : List (BitVec 8)) = unpack32 0#32 := by decide

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- `bl pthread_once` with `x0 = &g_thread_local_init_once`, `x1 = thread_local_init`: the layer
leaves the fresh phase. -/
theorem once_call_core (hE : EnvOk cpu env ex) (o : TlBlocks) (ph : TlPhase) {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {F : SepProp} (hrun : s0.status = .Running)
    (hf : (P env.pl ex).fetchMem m pc = some (.bl (env.pl.ρ "pthread_once" - pc)))
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (h0 : r 0#5 = env.pl.ρ onceSym) (h1 : r 1#5 = env.pl.base + BitVec.ofNat 64 11432)
    (hm : m ⊨ tlP env o ph ∗ memRegion (sp - 4096#64) 4096 ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp → KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (P env.pl ex).CodeLoaded sf.mem → sf.readReg32 .x0 = 0#32 → sf.trace = s0.trace →
      ∀ ph : TlPhase, ph ≠ .fresh →
        (sf.mem ⊨ tlP env o ph ∗ memRegion (sp - 4096#64) 4096 ∗ F) → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS s0 pc r sp ps m v) Q := by
  have hL := linkOk hE
  refine Reach.mk hrun hf ?_
  rw [ex_bl]
  have ebl : ∀ a b : BitVec 64, a + (b - a) = b := fun a b => by bv_omega
  rw [ebl]
  have estk : stackAt sp externStack = memRegion (sp - 4096#64) 4096 := rfl
  -- the call itself, with `first` and what is handed over
  have call : ∀ (first : Bool) (G : SepProp),
      (m ⊨ ((if first then (env.pl.ρ onceSym ↦₃₂ 0#32) ∗ onceP env
          else env.T.onceDone (env.pl.ρ onceSym)) ∗ memRegion (sp - 4096#64) 4096) ∗ G) →
      (∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp → KeptRegs sf r →
        (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
          (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
        (P env.pl ex).CodeLoaded sf.mem → sf.readReg32 .x0 = 0#32 → sf.trace = s0.trace →
        (sf.mem ⊨ (env.T.onceDone (env.pl.ρ onceSym) ∗ (if first then onceQ env else emp) ∗
          memRegion (sp - 4096#64) 4096) ∗ G) → Reach cpu (P env.pl ex) sf Q) →
      Reach cpu (P env.pl ex) (mkS s0 (env.pl.ρ "pthread_once") (upd r 30#5 (pc + 4#64)) sp ps m v)
        Q := by
    intro first G hpre hk
    refine hook_entry hL extern_once (onceHookSpec env).keepsTrace
      (env.pl.ρ onceSym, env.pl.base + BitVec.ofNat 64 11432, first) (once_hook (hooksOk hE))
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl G hrun hal hCL ?_
      fun sf hret hpost => ?_
    · show m ⊨ (⌜_ ∧ _⌝ ∗ ⌜_ ∧ _⌝ ∗ _ ∗ stackAt sp externStack) ∗ G
      rw [estk, sepConj_assoc, sat_pure_sep, sepConj_assoc, sat_pure_sep]
      refine ⟨⟨rfl, (addr_tli _).symm⟩, ⟨?_, ?_⟩, hpre⟩
      · simp [Reg.x0, h0]
      · simp [Reg.x1, h1]
    · have hpost0 : sf.mem ⊨ (⌜sf.trace = (mkS s0 (env.pl.ρ "pthread_once") (upd r 30#5 (pc + 4#64)) sp ps m v).trace⌝ ∗
          ((⌜sf.readReg32 .x0 = 0#32⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
          (if first then onceQ env else emp)) ∗ memRegion (sp - 4096#64) 4096)) ∗ G := hpost
      rw [sepConj_assoc, sat_pure_sep] at hpost0
      obtain ⟨htr, hpost'⟩ := hpost0
      rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost'
      refine hk sf hret.running (by rw [hret.pc]; simp) hret.sp ?_ hret.vkept hret.code hpost'.1 htr
        (Satisfies.of_eq hpost'.2 (by simp only [sepConj_assoc]))
      intro k k1 k2
      rw [hret.kept k k1 k2, upd_apply, if_neg]
      intro e; subst e; simp at k2
  cases ph with
  | fresh =>
    have h2 : m ⊨ ⌜o = TlBlocks.none⌝ ∗ ((env.pl.ρ onceSym ↦ₛ zeros 4) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree ∗ memRegion (sp - 4096#64) 4096 ∗ F) :=
      Satisfies.of_eq hm (by simp only [tlP, sepConj_assoc])
    rw [sat_pure_sep] at h2
    obtain ⟨he, h2⟩ := h2
    subst he
    have h3 : m ⊨ (env.pl.ρ keyCreatedSym ↦ₛ zeros 4) ∗ ((env.pl.ρ onceSym ↦ₛ zeros 4) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree ∗ memRegion (sp - 4096#64) 4096 ∗ F) := by
      rw [zeros4, ← pointsTo32_eq_bytes]
      exact Satisfies.of_eq h2 (by ac_rfl)
    have h4 := sat_bytes_region 4 (by decide) h3
    have h6 : m ⊨ memRegion (env.pl.ρ keyCreatedSym) 4 ∗ ((env.pl.ρ onceSym ↦ₛ zeros 4) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree ∗ memRegion (sp - 4096#64) 4096 ∗ F) := h4
    refine call true F ?_ fun sf r1 r2 r3 r4 r5 r6 r7 r8 hq => ?_
    · simp only [if_true, onceP, pointsTo32_eq_bytes, ← zeros4]
      exact Satisfies.of_eq h6 (by ac_rfl)
    simp only [if_true] at hq
    have hq' : sf.mem ⊨ onceQ env ∗ (env.T.onceDone (env.pl.ρ onceSym) ∗
        memRegion (sp - 4096#64) 4096 ∗ F) := Satisfies.of_eq hq (by ac_rfl)
    unfold onceQ at hq'
    rw [sepExists_sepConj, sat_sepExists] at hq'
    obtain ⟨ok, hq'⟩ := hq'
    cases ok with
    | true =>
      simp only [if_true] at hq'
      rw [sepConj_assoc, sepExists_sepConj] at hq'
      have hq2 : sf.mem ⊨ (∃∗ k : BitVec 32, (env.pl.ρ keySym ↦₃₂ k) ∗
          env.T.tsd k (addr env.pl tldSym) 0#64) ∗ ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
          env.T.onceDone (env.pl.ρ onceSym) ∗ memRegion (sp - 4096#64) 4096 ∗ F) := by
        refine Satisfies.of_eq (P := (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
          (∃∗ k : BitVec 32, (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) 0#64) ∗
          env.T.onceDone (env.pl.ρ onceSym) ∗ memRegion (sp - 4096#64) 4096 ∗ F) ?_ (by ac_rfl)
        rw [← sepExists_sepConj] at hq'
        exact hq'
      rw [sepExists_sepConj, sat_sepExists] at hq2
      obtain ⟨k, hq2⟩ := hq2
      refine hcont sf r1 r2 r3 r4 r5 r6 r7 r8 (.key k) (by simp) ?_
      simp only [tlP, tlB, TlBlocks.arrayAddr, sepConj_emp]
      exact Satisfies.of_eq hq2 (by ac_rfl)
    | false =>
      simp only [Bool.false_eq_true, if_false] at hq'
      rw [sepConj_assoc, sat_pure_sep] at hq'
      obtain ⟨hrel, hq'⟩ := hq'
      refine hcont sf r1 r2 r3 r4 r5 r6 r7 r8 .noKey (by simp) ?_
      simp only [tlP]
      rw [sepConj_assoc, sat_pure_sep]
      exact ⟨by simp [hrel], Satisfies.of_eq hq' (by ac_rfl)⟩
  | noKey =>
    have h2 : m ⊨ ⌜env.reliable = false ∧ o = TlBlocks.none⌝ ∗ (env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree ∗
        memRegion (sp - 4096#64) 4096 ∗ F) := Satisfies.of_eq hm (by simp only [tlP, sepConj_assoc])
    rw [sat_pure_sep] at h2
    obtain ⟨he, h2⟩ := h2
    refine call false ((env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree ∗ F)
      (by simp only [Bool.false_eq_true, if_false]; exact Satisfies.of_eq h2 (by ac_rfl))
      fun sf r1 r2 r3 r4 r5 r6 r7 r8 hq => ?_
    simp only [Bool.false_eq_true, if_false, emp_sepConj] at hq
    refine hcont sf r1 r2 r3 r4 r5 r6 r7 r8 .noKey (by simp) ?_
    simp only [tlP]
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨he, Satisfies.of_eq hq (by ac_rfl)⟩
  | key k =>
    have h2 : m ⊨ env.T.onceDone (env.pl.ρ onceSym) ∗ ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ tlB env o ∗
        memRegion (sp - 4096#64) 4096 ∗ F) := Satisfies.of_eq hm (by simp only [tlP, sepConj_assoc])
    refine call false ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ tlB env o ∗ F)
      (by simp only [Bool.false_eq_true, if_false]; exact Satisfies.of_eq h2 (by ac_rfl))
      fun sf r1 r2 r3 r4 r5 r6 r7 r8 hq => ?_
    simp only [Bool.false_eq_true, if_false, emp_sepConj] at hq
    refine hcont sf r1 r2 r3 r4 r5 r6 r7 r8 (.key k) (by simp) ?_
    simp only [tlP]
    exact Satisfies.of_eq hq (by ac_rfl)

/-- `bl pthread_once` with `x0 = &g_thread_local_init_once`, `x1 = thread_local_init`, from the layer
with the blocks `o`: it returns 0 with the trace unchanged and the layer out of the fresh phase. -/
theorem once_call (hE : EnvOk cpu env ex) (o : TlBlocks) {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {F : SepProp} (hrun : s0.status = .Running)
    (hf : (P env.pl ex).fetchMem m pc = some (.bl (env.pl.ρ "pthread_once" - pc)))
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (h0 : r 0#5 = env.pl.ρ onceSym) (h1 : r 1#5 = env.pl.base + BitVec.ofNat 64 11432)
    (hm : m ⊨ tlState env o ∗ memRegion (sp - 4096#64) 4096 ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp → KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (P env.pl ex).CodeLoaded sf.mem → sf.readReg32 .x0 = 0#32 → sf.trace = s0.trace →
      ∀ ph : TlPhase, ph ≠ .fresh →
        (sf.mem ⊨ tlD env o ∗ tlL env ∗ tlP env o ph ∗ memRegion (sp - 4096#64) 4096 ∗ F) →
        Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨ph, hm'⟩ := tlState_unfold hm
  refine once_call_core hE o ph hrun hf hal hCL h0 h1
    (F := tlD env o ∗ tlL env ∗ F) (Satisfies.of_eq hm' (by ac_rfl)) ?_
  intro sf r1 r2 r3 r4 r5 r6 r7 r8 ph' hph hq
  exact hcont sf r1 r2 r3 r4 r5 r6 r7 r8 ph' hph (Satisfies.of_eq hq (by ac_rfl))

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P :=
  SepProp.entails_iff.mpr fun _ hh => hh.1

theorem pure_of {m : Memory} {φ : Prop} {P Q : SepProp} (h : m ⊨ P ∗ ⌜φ⌝ ∗ Q) : φ :=
  (sat_pure_sep.mp (Satisfies.of_eq (Q := ⌜φ⌝ ∗ P ∗ Q) h (by ac_rfl))).1

/-- A block of the allocator holding `unpack64 x` first: its address is not `NULL` and its first
doubleword reads `x`. -/
theorem block_read64 {m : Memory} {A : Libc.AllocLog.Allocator} {w x : BitVec 64} {rest : List (BitVec 8)}
    {F : SepProp} (h : m ⊨ Libc.AllocLog.blockWith A w (unpack64 x ++ rest) ∗ F) :
    w ≠ 0#64 ∧ m.canRead w 8 = true ∧ m.read64 w = x := by
  unfold Libc.AllocLog.blockWith at h
  rw [sepConj_assoc, sat_pure_sep] at h
  have h2 := sat_sep_mono h.2 (within_elim _)
  rw [pointsToBytes_append, ← pointsTo64_eq_bytes] at h2
  have h3 : m ⊨ (w ↦₆₄ x) ∗ (A.live w (unpack64 x ++ rest).length ∗
      ((w + BitVec.ofNat 64 (unpack64 x).length) ↦ₛ rest) ∗ F) := Satisfies.of_eq h2 (by ac_rfl)
  have := sat64_read h3
  exact ⟨h.1.1, this.2.1, this.1⟩

theorem tlB_ne_none {env : LibEnv} {o : TlBlocks} {m : Memory} {F : SepProp}
    (h : m ⊨ tlB env o ∗ F) (ho : o ≠ .none) :
    o.arrayAddr ≠ 0#64 ∧ m.canRead o.arrayAddr 8 = true ∧ m.read64 o.arrayAddr = o.errAddr := by
  cases o with
  | none => exact (ho rfl).elim
  | array a =>
    simp only [tlB] at h
    have e : zeros arraySize = unpack64 0#64 ++ zeros 32 := by decide
    rw [e] at h
    exact block_read64 h
  | both a e =>
    simp only [tlB] at h
    rw [leN8] at h
    exact block_read64 (by rw [sepConj_assoc] at h; exact h)

end AeadNoLeaksTl
end

section
/-! `CRYPTO_get_thread_local` (text offset 11336). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

theorem fr_get : fr "CRYPTO_get_thread_local" = 4128 := by decide

theorem getTl_dev : internalOkAll getTlSym (getTlSpec (fr "CRYPTO_get_thread_local")) := by
  refine internalOkAll_of 11336 (by decide +kernel) (by decide +kernel) (codeOkAll_of ?_)
  intro cpu env ex o R s0 ⟨hE, hpc, hrun, hpre, hal, hCL⟩
  have hP := placeable hE
  have hL := linkOk hE
  refine Reach.congr (mkS_self s0) ?_
  rw [hpc, fr_get] at *
  obtain ⟨sp, esp⟩ : ∃ sp, sp = s0.sp := ⟨_, rfl⟩
  rw [← esp] at hal ⊢
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0]
  replace hpre : s0.mem ⊨ (⌜s0.readReg32 .x0 = 0#32⌝ ∗ tlState env o ∗
      memRegion (sp - 4128#64) 4128) ∗ Lent env.pl ∗ R := by rw [esp]; exact hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hw0, hpre⟩ := hpre
  have hw0' : (r0 0#5).truncate 32 = 0#32 := by
    rw [er0]; simpa [State.readReg32, Reg.x0, readGpr_eq] using hw0
  have h1 : s0.mem ⊨ memRegion (sp - 4128#64) (4096 + 32) ∗
      (tlState env o ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hpre (by ac_rfl)
  have h2 := sat_split (n := 4096) (k := 32) (by omega) h1
  have eA : sp - 4128#64 + BitVec.ofNat 64 4096 = sp + 0xffffffffffffffe0#64 := by bv_omega
  rw [eA] at h2
  obtain ⟨A, eA'⟩ : ∃ A, A = sp + 0xffffffffffffffe0#64 := ⟨_, rfl⟩
  rw [← eA'] at h2
  have hAal : A &&& 15#64 = 0#64 := by rw [al16_iff] at hal ⊢; bv_omega
  have h3 : s0.mem ⊨ memRegion A (16 + 16) ∗ (memRegion (sp - 4128#64) 4096 ∗
      tlState env o ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_split (n := 16) (k := 16) (by omega) h3
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at h4
  obtain ⟨c0, c1, h5⟩ := sat_cells2 h4
  have h6 : s0.mem ⊨ memRegion (A + 16#64) 16 ∗ ((A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗
      memRegion (sp - 4128#64) 4096 ∗
      tlState env o ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq h5 (by ac_rfl)
  obtain ⟨c2, c3, h7⟩ := sat_cells2 h6
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (memRegion (sp - 4128#64) 4096 ∗
      tlState env o ∗ Lent env.pl ∗ R) := ⟨_, rfl⟩
  rw [← eG] at h7
  -- the three stores
  have s29 : s0.mem ⊨ (A ↦₆₄ c0) ∗ (((A + 8#64) ↦₆₄ c1) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h7 (by ac_rfl)
  have s30 : s0.mem ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ c0) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h7 (by ac_rfl)
  have w29 := sat64_write s29 (r0 29#5)
  have w30 : s0.mem.write64 A (r0 29#5) ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w29 (by ac_rfl)
  have w30' := sat64_write w30 (r0 30#5)
  have w19 : (s0.mem.write64 A (r0 29#5)).write64 (A + 8#64) (r0 30#5) ⊨ ((A + 16#64) ↦₆₄ c2) ∗
      ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) :=
    Satisfies.of_eq w30' (by ac_rfl)
  have w19' := sat64_write w19 (r0 19#5)
  refine Reach.mkC hrun hCL (c_11336 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal
    (by rw [← eA']; exact (sat64_read s29).2.2) (by rw [← eA']; exact (sat64_read s30).2.2)] at hCL1 ⊢
  rw [mkS_mem] at hCL1
  rw [← eA'] at hCL1
  rw [← eA', pc4]
  -- str x19, [sp, #16]
  refine Reach.mkC hrun hCL1 (c_11340 hP hCL1) fun hCL2 => ?_
  rw [ex_str64_sp _ (by decide) _ hAal (sat64_read w19).2.2] at hCL2 ⊢
  rw [mkS_mem] at hCL2
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = ((s0.mem.write64 A (r0 29#5)).write64 (A + 8#64) (r0 30#5)).write64
      (A + 16#64) (r0 19#5) := ⟨_, rfl⟩
  rw [← em1] at hCL2 w19' ⊢
  rw [pc4]
  -- mov w19, w0; the two addresses; mov x29, sp
  refine Reach.mk hrun (c_11344 hP hCL2) ?_
  rw [ex_mov32 _ _ (by decide) (by decide), pc4, hw0']
  refine a_11348 hP hrun hCL2 ?_
  refine a_11356 hP hrun hCL2 ?_
  refine Reach.mk hrun (c_11364 hP hCL2) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  have hF : m1 ⊨ tlState env o ∗ memRegion (A - 4096#64) 4096 ∗
      ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗
        ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ Lent env.pl ∗ R) := by
    rw [show A - 4096#64 = sp - 4128#64 by rw [eA']; bv_omega]
    refine Satisfies.of_eq w19' ?_
    rw [eG]; ac_rfl
  refine once_call hE o hrun (c_11368 hP hCL2) hAal hCL2 (by simp [keySym, onceSym])
    (by simp) hF fun sf r1 r2 r3 r4 r5 r6 r7 rt ph hph hq0 => ?_
  have hq : sf.mem ⊨ tlP env o ph ∗ memRegion (A - 4096#64) 4096 ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
      tlD env o ∗ tlL env ∗ Lent env.pl ∗ R := Satisfies.of_eq hq0 (by ac_rfl)
  rw [← mkS_self sf, r2, r3, pc4]
  obtain ⟨rf, erf⟩ : ∃ rf, rf = sf.regs.regs := ⟨_, rfl⟩
  rw [← erf]
  have h19 : rf 19#5 = 0#64 := by
    rw [erf, r4 19#5 (by decide) (by decide)]; simp
  -- cbnz w0 (not taken)
  have h0 : (rf 0#5).truncate 32 = 0#32 := by
    rw [erf]; simpa [State.readReg32, Reg.x0, readGpr_eq] using r7
  refine Reach.mk r1 (c_11372 hP r6) ?_
  rw [ex_cbnz32 _ (by decide), h0, if_pos rfl, pc4]
  -- the epilogue
  have fin : ∀ (st : State) (rr : BitVec 5 → BitVec 64) (pst : PState) (mm : Memory)
      (vv : BitVec 5 → BitVec 128) (ph : TlPhase), ph ≠ .fresh → st.status = .Running →
      (P env.pl ex).CodeLoaded mm → (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → rr k = r0 k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (vv k).truncate 64 = (s0.vregs.regs k).truncate 64) → rr 0#5 = o.errAddr → st.trace = s0.trace →
      (mm ⊨ tlP env o ph ∗ memRegion (A - 4096#64) 4096 ∗ (A ↦₆₄ r0 29#5) ∗
        ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
        tlD env o ∗ tlL env ∗ Lent env.pl ∗ R) →
      Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 11416) rr A pst mm vv)
        (Done env.pl (getTlSpec 4128 cpu env) o R s0) := by
    intro st rr pst mm vv ph hph hst hc hkept hv h0e htr hm
    have g19 : mm ⊨ ((A + 16#64) ↦₆₄ r0 19#5) ∗ (tlP env o ph ∗ memRegion (A - 4096#64) 4096 ∗
        (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
        tlD env o ∗ tlL env ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
    have g29 : mm ⊨ (A ↦₆₄ r0 29#5) ∗ (tlP env o ph ∗ memRegion (A - 4096#64) 4096 ∗
        ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
        tlD env o ∗ tlL env ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
    have g30 : mm ⊨ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (tlP env o ph ∗ memRegion (A - 4096#64) 4096 ∗
        ((A + 16#64) ↦₆₄ r0 19#5) ∗ (A ↦₆₄ r0 29#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
        tlD env o ∗ tlL env ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
    refine Reach.mk hst (c_11416 hP hc) ?_
    rw [ex_ldr64_sp _ (by decide) _ hAal (sat64_read g19).2.1, (sat64_read g19).1, pc4]
    refine Reach.mk hst (c_11420 hP hc) ?_
    rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hAal (sat64_read g29).2.1
      (sat64_read g30).2.1, (sat64_read g29).1, (sat64_read g30).1, pc4]
    rw [show A + 0x20#64 = sp by rw [eA']; bv_omega]
    refine Reach.mk hst (c_11424 hP hc) ?_
    rw [ex_ret]
    refine Reach.done (done_of_mkS hst ?_ esp ?_ hv ?_)
    · rw [upd_same, er0]
    · intro k hk1 hk2
      rw [← er0]
      have n30 : k ≠ 30#5 := by intro h; subst h; simp at hk2
      by_cases n29 : k = 29#5
      · subst n29; rw [upd_ne _ _ (by decide), upd_same]
      by_cases n19 : k = 19#5
      · subst n19
        rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_same]
      rw [upd_ne _ _ n30, upd_ne _ _ n29, upd_ne _ _ n19]
      have a1 : k.toNat ≠ 19 := fun h => n19 (BitVec.eq_of_toNat_eq (by simpa using h))
      have a2 : k.toNat ≠ 29 := fun h => n29 (BitVec.eq_of_toNat_eq (by simpa using h))
      exact hkept k (by omega) (by omega)
    · show mm ⊨ (⌜_ = o.errAddr ∧ _⌝ ∗ tlState env o ∗ stackFrame s0 4128) ∗ Lent env.pl ∗ R
      have eframe : stackFrame s0 4128 = memRegion (sp - 4128#64) 4128 := by rw [esp]
      rw [eframe, sepConj_assoc, sat_pure_sep]
      refine ⟨?_, ?_⟩
      · refine ⟨?_, htr⟩
        simp only [Reg.x0, mkS_readGpr]
        rw [if_neg (by decide), upd_ne _ _ (by decide), upd_ne _ _ (by decide),
          upd_ne _ _ (by decide), h0e]
      have m1' : mm ⊨ ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
          (tlP env o ph ∗ memRegion (A - 4096#64) 4096 ∗ (A ↦₆₄ r0 29#5) ∗
          ((A + 8#64) ↦₆₄ r0 30#5) ∗ tlD env o ∗ tlL env ∗ Lent env.pl ∗ R) :=
        Satisfies.of_eq hm (by ac_rfl)
      have m2 := sat_cells2_region m1'
      have m3 : mm ⊨ (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (memRegion (A + 16#64) 16 ∗
          tlP env o ph ∗ memRegion (A - 4096#64) 4096 ∗ tlD env o ∗ tlL env ∗ Lent env.pl ∗ R) :=
        Satisfies.of_eq m2 (by ac_rfl)
      have m4 := sat_cells2_region m3
      have m5 : mm ⊨ memRegion A 16 ∗ memRegion (A + 16#64) 16 ∗ (tlP env o ph ∗
          memRegion (A - 4096#64) 4096 ∗ tlD env o ∗ tlL env ∗ Lent env.pl ∗ R) :=
        Satisfies.of_eq m4 (by ac_rfl)
      have m6 := sat_merge (n := 16) (k := 16) rfl (by omega) (by omega) m5
      have m7 : mm ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion A (16 + 16) ∗ (tlP env o ph ∗
          tlD env o ∗ tlL env ∗ Lent env.pl ∗ R) := Satisfies.of_eq m6 (by ac_rfl)
      have m8 := sat_merge (n := 4096) (k := 32) (by rw [eA']; bv_omega) (by omega) (by omega) m7
      rw [show A - 4096#64 = sp - 4128#64 by rw [eA']; bv_omega] at m8
      have m9 : mm ⊨ tlP env o ph ∗ (tlD env o ∗ tlL env ∗ memRegion (sp - 4128#64) 4128 ∗
          Lent env.pl ∗ R) := Satisfies.of_eq m8 (by ac_rfl)
      have m10 : mm ⊨ tlD env o ∗ tlL env ∗ tlP env o ph ∗ (memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ R) :=
        Satisfies.of_eq m9 (by ac_rfl)
      exact Satisfies.of_eq (tlState_fold hph m10) (by ac_rfl)
  -- g_thread_local_key_created
  have hk19 : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → rf k = r0 k := by
    intro k hk1 hk2
    have n19 : k ≠ 19#5 := by intro h; subst h; simp at hk1
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at hk2
    have n29 : k ≠ 29#5 := by intro h; subst h; simp at hk2
    have n0 : k ≠ 0#5 := by intro h; subst h; simp at hk1
    have n1 : k ≠ 1#5 := by intro h; subst h; simp at hk1
    rw [erf, r4 k (by omega) (by omega)]
    simp only [upd_ne _ _ n29, upd_ne _ _ n0, upd_ne _ _ n1, upd_ne _ _ n19]
  refine Reach.mk r1 (c_11376 hP r6) ?_
  rw [ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, pc4]
  simp only [Nat.reduceAdd]
  rw [adrp_val]
  have hkc : "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]" = keyCreatedSym := rfl
  have hky : "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]" = keySym := rfl
  cases ph with
  | fresh => exact (hph rfl).elim
  | noKey =>
    have gkc : sf.mem ⊨ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ (⌜env.reliable = false ∧ o = TlBlocks.none⌝ ∗
        env.T.onceDone (env.pl.ρ onceSym) ∗ memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree ∗
        memRegion (A - 4096#64) 4096 ∗ (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
        ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ tlD env o ∗ tlL env ∗
        Lent env.pl ∗ R) := Satisfies.of_eq hq (by simp only [tlP]; ac_rfl)
    have hqe : o = TlBlocks.none := (pure_of gkc).2
    refine Reach.mk r1 (c_11380 hP r6) ?_
    rw [hkc, ex_ldr32_gpr _ _ (by decide) (by decide) _
      (by rw [upd_same, pageOf_add_lo]; exact (sat32_read gkc).2.1), upd_same, pageOf_add_lo,
      (sat32_read gkc).1, upd_upd, pc4]
    refine Reach.mk r1 (c_11384 hP r6) ?_
    rw [ex_cbz32 _ (by decide), upd_same, if_pos (by rfl)]
    rw [show env.pl.base + BitVec.ofNat 64 (11368 + 4 + 4 + 4 + 4) + 0x1c#64 =
      env.pl.base + BitVec.ofNat 64 11412 from pc_add _ _ 28]
    refine Reach.mk r1 (c_11412 hP r6) ?_
    rw [ex_mov_xzr _ (by decide), pc4]
    refine fin sf _ _ sf.mem sf.vregs.regs .noKey (by simp) r1 r6 ?_ ?_ ?_ rt hq
    · intro k hk1 hk2
      have n0 : k ≠ 0#5 := by intro h; subst h; simp at hk1
      have n8 : k ≠ 8#5 := by intro h; subst h; simp at hk1
      rw [upd_ne _ _ n0, upd_ne _ _ n8, hk19 k hk1 hk2]
    · intro k hk1 hk2; exact r5 k hk1 hk2
    · rw [upd_same, hqe]; rfl
  | key k =>
    have gkc : sf.mem ⊨ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ (env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ tlB env o ∗
        memRegion (A - 4096#64) 4096 ∗ (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
        ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ tlD env o ∗ tlL env ∗
        Lent env.pl ∗ R) := Satisfies.of_eq hq (by simp only [tlP]; ac_rfl)
    have gky : sf.mem ⊨ (env.pl.ρ keySym ↦₃₂ k) ∗ (env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ tlB env o ∗
        memRegion (A - 4096#64) 4096 ∗ (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
        ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ tlD env o ∗ tlL env ∗
        Lent env.pl ∗ R) := Satisfies.of_eq hq (by simp only [tlP]; ac_rfl)
    refine Reach.mk r1 (c_11380 hP r6) ?_
    rw [hkc, ex_ldr32_gpr _ _ (by decide) (by decide) _
      (by rw [upd_same, pageOf_add_lo]; exact (sat32_read gkc).2.1), upd_same, pageOf_add_lo,
      (sat32_read gkc).1, upd_upd, pc4]
    refine Reach.mk r1 (c_11384 hP r6) ?_
    rw [ex_cbz32 _ (by decide), upd_same, if_neg (by decide), pc4]
    refine Reach.mk r1 (c_11388 hP r6) ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, pc4]
    simp only [Nat.reduceAdd]
    rw [adrp_val, upd_upd]
    refine Reach.mk r1 (c_11392 hP r6) ?_
    rw [hky, ex_ldr32_gpr _ _ (by decide) (by decide) _
      (by rw [upd_same, pageOf_add_lo]; exact (sat32_read gky).2.1), upd_same, pageOf_add_lo,
      (sat32_read gky).1, pc4]
    -- bl pthread_getspecific
    refine Reach.mk r1 (c_11396 hP r6) ?_
    rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
    have hpre : sf.mem ⊨ (env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ memRegion (A - 4096#64) 4096) ∗
        ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ tlB env o ∗
        (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
        ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ tlD env o ∗ tlL env ∗
        Lent env.pl ∗ R) := Satisfies.of_eq hq (by simp only [tlP]; ac_rfl)
    refine hook_entry hL extern_getspecific (Libc.getSpecificSpec env.T.toPthread).keepsTrace
      (k, addr env.pl tldSym, o.arrayAddr)
      (getSpecific_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ tlB env o ∗
        (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
        ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ tlD env o ∗ tlL env ∗
        Lent env.pl ∗ R) r1 hAal r6 ?_ fun sg hret hpost => ?_
    · show sf.mem ⊨ (⌜_⌝ ∗ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ stackAt A externStack) ∗ _
      rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
        sat_pure_sep]
      exact ⟨by simp [Reg.x0, State.readReg32], hpre⟩
    have hpost0 : sg.mem ⊨ (⌜sg.trace = sf.trace⌝ ∗ ((⌜sg.readReg64 .x0 = o.arrayAddr⌝ ∗
        env.T.tsd k (addr env.pl tldSym) o.arrayAddr) ∗ memRegion (A - 4096#64) 4096)) ∗
        ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keySym ↦₃₂ k) ∗ tlB env o ∗
        (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
        ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ tlD env o ∗ tlL env ∗
        Lent env.pl ∗ R) := hpost
    rw [sepConj_assoc, sat_pure_sep] at hpost0
    obtain ⟨htrg, hpost'⟩ := hpost0
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost'
    obtain ⟨hx0, hpost'⟩ := hpost'
    have hq' : sg.mem ⊨ tlP env o (.key k) ∗ memRegion (A - 4096#64) 4096 ∗ (A ↦₆₄ r0 29#5) ∗
        ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
        tlD env o ∗ tlL env ∗ Lent env.pl ∗ R :=
      Satisfies.of_eq hpost' (by simp only [tlP]; ac_rfl)
    have gb : sg.mem ⊨ tlB env o ∗ (env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ (env.pl.ρ keySym ↦₃₂ k) ∗
        env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ memRegion (A - 4096#64) 4096 ∗
        (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗
        ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ tlD env o ∗ tlL env ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq hq' (by simp only [tlP]; ac_rfl)
    have htrs : sg.trace = s0.trace := htrg.trans rt
    have hCLg := hret.code
    have gpc : sg.pc = env.pl.base + BitVec.ofNat 64 11400 := by
      rw [hret.pc]; simp
    rw [← mkS_self sg, hret.pc, hret.sp]
    simp only [upd_apply, if_true]
    obtain ⟨rg, erg⟩ : ∃ rg, rg = sg.regs.regs := ⟨_, rfl⟩
    rw [← erg]
    have g0 : rg 0#5 = o.arrayAddr := by
      rw [erg]; simpa [Reg.x0, readGpr_eq] using hx0
    have g19 : rg 19#5 = 0#64 := by
      rw [erg, hret.kept 19#5 (by decide) (by decide)]
      simp (disch := decide) only [upd_ne, h19]
    have gk : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → rg j = r0 j := by
      intro j j1 j2
      have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
      have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
      have n8 : j ≠ 8#5 := by intro h; subst h; simp at j1
      rw [erg, hret.kept j (by omega) (by omega)]
      simp (disch := assumption) only [upd_ne]
      exact hk19 j j1 j2
    have gv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
        (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
      intro j j1 j2; rw [hret.vkept j j1 j2, r5 j j1 j2]
    refine Reach.mk hret.running (c_11400 hP hCLg) ?_
    rw [ex_cbz _ (by decide), g0]
    by_cases hw : o.arrayAddr = 0#64
    · have ho : o = TlBlocks.none := by
        by_contra hne
        exact (tlB_ne_none gb hne).1 hw
      rw [if_pos hw]
      rw [show env.pl.base + BitVec.ofNat 64 (11368 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) + 0x10#64 =
        env.pl.base + BitVec.ofNat 64 11416 from pc_add _ _ 16]
      refine fin sg _ _ sg.mem sg.vregs.regs (.key k) (by simp) hret.running hCLg gk gv ?_ htrs hq'
      rw [g0, hw, ho]; rfl
    · have hne : o ≠ TlBlocks.none := fun h => hw (by rw [h]; rfl)
      rw [if_neg hw, pc4]
      obtain ⟨hnz, hcr, hrd⟩ := tlB_ne_none gb hne
      have eidx : extendVal .W64 (rg 19#5) .UXTW 3 = 0#64 := extendVal_uxtw0 _ (by rw [g19]; rfl)
      have eaddr : rg 0#5 + extendVal .W64 (rg 19#5) .UXTW 3 = o.arrayAddr := by
        rw [g0, eidx, BitVec.add_zero]
      refine Reach.mk hret.running (c_11404 hP hCLg) ?_
      rw [ex_ldr64_uxtw _ _ _ (by decide) (by decide) (by decide)
        (by rw [eaddr]; exact hcr), eaddr, hrd, pc4]
      refine Reach.mk hret.running (c_11408 hP hCLg) ?_
      rw [ex_b]
      rw [show env.pl.base + BitVec.ofNat 64 (11368 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) + 0x8#64 =
        env.pl.base + BitVec.ofNat 64 11416 from pc_add _ _ 8]
      refine fin sg _ _ sg.mem sg.vregs.regs (.key k) (by simp) hret.running hCLg ?_ gv ?_ htrs hq'
      · intro j j1 j2
        have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
        rw [upd_ne _ _ n0, gk j j1 j2]
      · rw [upd_same]

end AeadNoLeaksTl
end

section
/-! A `bl` to a hooked external function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- As `bl_hook`, for a hook that returns normally only. -/
theorem bl_hook' {α : Type} (hE : EnvOk cpu env ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : s0.status = .Running)
    (hf : (P env.pl ex).fetchMem m pc = some (.bl (env.pl.ρ e - pc)))
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS s0 (env.pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp → KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (P env.pl ex).CodeLoaded sf.mem →
      (sf.mem ⊨ spec.post x (mkS s0 (env.pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS s0 pc r sp ps m v) Q := by
  refine Reach.mk hrun hf ?_
  rw [ex_bl, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine hook_entry (linkOk hE) he spec x hs hpan hexit hoom rfl F hrun hal hCL hpre
    (fun sf hret hpost => ?_)
  refine hcont sf hret.running (by rw [hret.pc]; simp) hret.sp ?_ hret.vkept hret.code hpost
  intro k k1 k2
  rw [hret.kept k k1 k2, upd_apply, if_neg]
  intro e; subst e; simp at k2

end AeadNoLeaksTl
end

section
section
/-! # Log arithmetic and block facts for `OPENSSL_malloc` and `OPENSSL_free`

The trace round trip of one allocator event, the net-log relation for the three shapes of call
(nothing, one free, one malloc), and the facts that the library's blocks are distinct from each other
and from a block owned beside them. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

/-! ## Sizes of block lists -/

/-- Merge two live-maps, the first taking precedence. -/
def merge (f R : BitVec 64 → Option Nat) (q : BitVec 64) : Option Nat :=
  match f q with
  | some n => some n
  | none => R q

theorem sizeAt_append (A R : Blocks) : (A ++ R).sizeAt = merge A.sizeAt R.sizeAt := by
  funext q
  simp only [Blocks.sizeAt, merge, List.find?_append]
  cases h : A.find? (fun b => b.1 = q) <;> simp

theorem sizeAt_ne_none_iff (l : Blocks) (q : BitVec 64) :
    l.sizeAt q ≠ none ↔ q ∈ l.map Prod.fst := by
  unfold Blocks.sizeAt
  constructor
  · intro h
    cases hf : l.find? (fun b => b.1 = q) with
    | none => simp [hf] at h
    | some b =>
      have := List.find?_some hf
      have hm := List.mem_of_find?_eq_some hf
      simp at this
      exact List.mem_map.2 ⟨b, hm, this⟩
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    have : (l.find? (fun x => x.1 = b.1)).isSome := by
      rw [List.find?_isSome]; exact ⟨b, hb, by simp⟩
    cases hf : l.find? (fun x => x.1 = b.1) with
    | none => simp [hf] at this
    | some _ => simp

theorem sizeAt_single (q : BitVec 64) (k : Nat) (x : BitVec 64) :
    Blocks.sizeAt [(q, k)] x = if x = q then some k else none := by
  by_cases h : x = q <;> simp [Blocks.sizeAt, h, eq_comm]

/-- Appending one block at a fresh address. -/
theorem sizeAt_snoc (B : Blocks) (q : BitVec 64) (k : Nat) (hq : B.sizeAt q = none) :
    (B ++ [(q, k)]).sizeAt = fun x => if x = q then some k else B.sizeAt x := by
  rw [sizeAt_append]
  funext x
  simp only [merge, sizeAt_single]
  by_cases h : x = q
  · subst h; simp [hq]
  · cases hb : B.sizeAt x <;> simp [h]

theorem nodup_snoc (B : Blocks) (q : BitVec 64) (k : Nat) (hnd : (B.map Prod.fst).Nodup)
    (hq : B.sizeAt q = none) : ((B ++ [(q, k)]).map Prod.fst).Nodup := by
  have : q ∉ B.map Prod.fst := fun h => (sizeAt_ne_none_iff B q).2 h hq
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, by simp, ?_⟩
  intro a ha b hb
  simp at hb
  subst hb
  intro h; subst h; exact this ha

/-! ## The trace round trip -/

theorem le64_length (v : BitVec 64) : (le64 v).length = 8 := by simp [le64]

theorem ofLe64_le64 (v : BitVec 64) : ofLe64 (le64 v) = v := by
  have hr : List.range 8 = [0,1,2,3,4,5,6,7] := by simp [List.range, List.range.loop]
  unfold ofLe64 le64
  rw [hr]
  simp only [List.map_cons, List.map_nil]
  rw [List.take_of_length_le (by simp)]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons]
  rw [List.foldl_nil]
  have := v.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem ofLe64_append (v : BitVec 64) (r : List (BitVec 8)) : ofLe64 (le64 v ++ r) = v := by
  unfold ofLe64
  rw [List.take_append_of_le_length (by simp [le64_length])]
  have := ofLe64_le64 v
  unfold ofLe64 at this
  rw [List.take_of_length_le (by simp [le64_length])] at this ⊢
  exact this

theorem ofTrace_toTrace (e : AllocEv) (h : ∀ p n, e = AllocEv.malloc p n → n < 2 ^ 64) :
    AllocEv.ofTrace e.toTrace = some e := by
  cases e with
  | malloc p n =>
    have hn := h p n rfl
    simp only [AllocEv.toTrace, AllocEv.ofTrace]
    have hl : (le64 p ++ le64 (BitVec.ofNat 64 n)).length = 16 := by simp [le64_length]
    rw [if_pos ⟨trivial, hl⟩, ofLe64_append]
    have : (le64 p ++ le64 (BitVec.ofNat 64 n)).drop 8 = le64 (BitVec.ofNat 64 n) := by
      rw [List.drop_append_of_le_length (by simp [le64_length])] <;> simp [le64_length]
    rw [this, ofLe64_le64]
    simp [BitVec.toNat_ofNat]
    omega
  | free p bs =>
    simp only [AllocEv.toTrace, AllocEv.ofTrace]
    have hne : ¬ (freeTag = mallocTag ∧ (le64 p ++ bs).length = 16) := by
      intro h; exact absurd h.1 (by decide)
    rw [if_neg hne, if_pos ⟨trivial, by simp [le64_length]⟩, ofLe64_append]
    simp [le64_length]

/-- The log after one more event. -/
theorem allocLog_snoc (tr : List Arm64.TraceEvent) (e : AllocEv)
    (h : ∀ p n, e = AllocEv.malloc p n → n < 2 ^ 64) :
    allocLog (tr ++ [e.toTrace]) = allocLog tr ++ [e] := by
  unfold allocLog
  rw [List.filterMap_append]
  simp [ofTrace_toTrace e h]

/-! ## The net log of a call -/

/-- No event: the blocks are the same. -/
theorem logsNet_nil {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup)
    (h : sf.trace = s0.trace) : LogsNet s0 sf B B := by
  refine ⟨[], by simp [h], by simp, ?_, hnd, hnd, ?_⟩
  · intro i p n hi; simp at hi
  · simp [Replays]

/-- One `free` of a block of `k` bytes at `q`, the library's blocks `B` not including `q`. -/
theorem logsNet_free {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup) (q : BitVec 64)
    (bs : List (BitVec 8)) (hq : B.sizeAt q = none)
    (h : sf.trace = s0.trace ++ [(AllocEv.free q bs).toTrace]) :
    LogsNet s0 sf (B ++ [(q, bs.length)]) B := by
  refine ⟨[.free q bs], by simpa using h, by simp, ?_, nodup_snoc B q _ hnd hq, hnd, ?_⟩
  · intro i p n hi
    cases i <;> simp at hi
  · simp only [Replays]
    rw [sizeAt_snoc B q _ hq]
    refine ⟨by simp, ?_⟩
    funext x
    by_cases hx : x = q
    · subst hx; simp [hq]
    · simp [hx]

/-! ## Owned bytes are at distinct addresses -/

theorem ne_of_sep_bytes {m : Memory} {a q : BitVec 64} {b c : BitVec 8} {bs cs : List (BitVec 8)}
    {F : SepProp} (h : m ⊨ (a ↦ₛ (b :: bs)) ∗ (q ↦ₛ (c :: cs)) ∗ F) : a ≠ q := by
  rw [pointsToBytes_cons, pointsToBytes_cons] at h
  obtain ⟨hh, hholds, _⟩ := h
  obtain ⟨h1, h2, hd, rfl, hP, hQ⟩ := SepProp.holds_sepConj_iff.1 hholds
  obtain ⟨h11, h12, hd1, rfl, hP1, hP2⟩ := SepProp.holds_sepConj_iff.1 hP
  obtain ⟨hq1, hq2, hdq, rfl, hQa, hQb⟩ := SepProp.holds_sepConj_iff.1 hQ
  obtain ⟨h21, h22, hd2, rfl, hQ1, hQ2⟩ := SepProp.holds_sepConj_iff.1 hQa
  rw [holds_pointsTo8_iff] at hP1 hQ1
  subst hP1; subst hQ1
  rw [Heap.disjoint_union_left hd1] at hd
  obtain ⟨hdl, _⟩ := hd
  rw [Heap.disjoint_union_right hdq] at hdl
  rw [Heap.disjoint_union_right hd2] at hdl
  exact (Heap.disjoint_singleton_iff _ _ _ _).1 hdl.1.1

/-! ## Composing two stretches of a log -/

theorem replays_append : ∀ (L1 L2 : List AllocEv) (live mid out : BitVec 64 → Option Nat),
    Replays live L1 mid → Replays mid L2 out → Replays live (L1 ++ L2) out
  | [], L2, live, mid, out, h1, h2 => by
    simp only [Replays] at h1; subst h1; simpa using h2
  | .malloc p n :: L1, L2, live, mid, out, h1, h2 => by
    simp only [Replays, List.cons_append] at h1 ⊢
    exact ⟨h1.1, replays_append L1 L2 _ mid out h1.2 h2⟩
  | .free p bs :: L1, L2, live, mid, out, h1, h2 => by
    simp only [Replays, List.cons_append] at h1 ⊢
    exact ⟨h1.1, replays_append L1 L2 _ mid out h1.2 h2⟩

theorem allocLog_events (tr : List Arm64.TraceEvent) :
    ∀ (L : List AllocEv), (∀ p n, AllocEv.malloc p n ∈ L → n < 2 ^ 64) →
      allocLog (tr ++ L.map AllocEv.toTrace) = allocLog tr ++ L
  | [], _ => by simp
  | e :: L, h => by
    have he : ∀ p n, e = AllocEv.malloc p n → n < 2 ^ 64 := fun p n h' => h p n (h' ▸ List.mem_cons_self)
    have h2 : ∀ p n, AllocEv.malloc p n ∈ L → n < 2 ^ 64 := fun p n hm => h p n (List.mem_cons_of_mem _ hm)
    have := allocLog_events (tr ++ [e.toTrace]) L h2
    rw [List.map_cons, ← List.singleton_append, ← List.append_assoc, this, allocLog_snoc tr e he]
    simp

theorem logsNet_trans {s0 s1 s2 : State} {B B' B'' : Blocks} (h1 : LogsNet s0 s1 B B')
    (h2 : LogsNet s1 s2 B' B'') : LogsNet s0 s2 B B'' := by
  obtain ⟨L1, t1, n1, f1, d0, d1, r1⟩ := h1
  obtain ⟨L2, t2, n2, f2, _, d2, r2⟩ := h2
  refine ⟨L1 ++ L2, ?_, ?_, ?_, d0, d2, replays_append L1 L2 _ _ _ r1 r2⟩
  · rw [t2, t1, List.map_append, List.append_assoc]
  · intro p n hm
    rcases List.mem_append.mp hm with hm | hm
    · exact n1 p n hm
    · exact n2 p n hm
  · have hlog : allocLog s1.trace = allocLog s0.trace ++ L1 := by rw [t1]; exact allocLog_events _ _ n1
    intro i p n hi
    by_cases hlt : i < L1.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (by omega)]
      exact f1 i p n hi
    · rw [List.getElem?_append_right (by omega)] at hi
      have := f2 (i - L1.length) p n hi
      rw [hlog, List.append_assoc] at this
      rw [List.take_append, List.take_of_length_le (by omega)]
      simpa [List.append_assoc] using this

theorem logsNet_of_trace {s0 s1 s2 : State} {B B' : Blocks} (h : s2.trace = s1.trace)
    (hl : LogsNet s0 s1 B B') : LogsNet s0 s2 B B' := by
  obtain ⟨L, t, r⟩ := hl
  exact ⟨L, h.trans t, r⟩

/-! ## The same, the new block first -/

theorem sizeAt_cons (B : Blocks) (q : BitVec 64) (k : Nat) :
    Blocks.sizeAt ((q, k) :: B) = fun x => if x = q then some k else B.sizeAt x := by
  funext x
  by_cases h : x = q
  · subst h; simp [Blocks.sizeAt]
  · have : ¬ (q = x) := fun e => h e.symm
    simp [Blocks.sizeAt, h, this]

theorem nodup_cons (B : Blocks) (q : BitVec 64) (k : Nat) (hnd : (B.map Prod.fst).Nodup)
    (hq : B.sizeAt q = none) : (((q, k) :: B).map Prod.fst).Nodup := by
  have : q ∉ B.map Prod.fst := fun h => (sizeAt_ne_none_iff B q).2 h hq
  simp only [List.map_cons, List.nodup_cons]
  exact ⟨this, hnd⟩

/-- One `free` of the first block `(q, bs.length)`, the others not including `q`. -/
theorem logsNet_free_cons {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup) (q : BitVec 64)
    (bs : List (BitVec 8)) (hq : B.sizeAt q = none)
    (h : sf.trace = s0.trace ++ [(AllocEv.free q bs).toTrace]) :
    LogsNet s0 sf ((q, bs.length) :: B) B := by
  refine ⟨[.free q bs], by simpa using h, by simp, ?_, nodup_cons B q _ hnd hq, hnd, ?_⟩
  · intro i p n hi
    cases i <;> simp at hi
  · simp only [Replays]
    rw [sizeAt_cons B q _]
    refine ⟨by simp, ?_⟩
    funext x
    by_cases hx : x = q
    · subst hx; simp [hq]
    · simp [hx]

/-- One `malloc` of `k < 2^64` bytes at `q`, fresh in the log and not a block of `B`; the block first. -/
theorem logsNet_malloc_cons {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup) (q : BitVec 64)
    (k : Nat) (hk : k < 2 ^ 64) (hq : B.sizeAt q = none)
    (hf : liveAfter (allocLog s0.trace) q = none)
    (h : sf.trace = s0.trace ++ [(AllocEv.malloc q k).toTrace]) :
    LogsNet s0 sf B ((q, k) :: B) := by
  refine ⟨[.malloc q k], by simpa using h, ?_, ?_, hnd, nodup_cons B q _ hnd hq, ?_⟩
  · intro p n hm
    simp at hm
    exact hm.2 ▸ hk
  · intro i p n hi
    cases i with
    | zero => simp at hi; simpa [hi.1] using hf
    | succ i => simp at hi
  · simp only [Replays]
    rw [sizeAt_cons B q _]
    exact ⟨hq, rfl⟩

end AeadNoLeaksTl

end
end

section
/-! `err_state_free` (`crypto/err/err.cc`, text offset 5528) on an error state whose entries hold no
data: seventeen `free(NULL)` and `free` of the state. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- Every data pointer of the 400 bytes (16 entries and `to_free`, at `24 i + 8`) is zero. -/
def DataNull (bs : List (BitVec 8)) : Prop :=
  bs.length = 400 ∧ ∀ i < 17, ∀ j < 8, bs[24 * i + 8 + j]? = some 0#8

theorem splice_get_zero (bs : List (BitVec 8)) (off k : Nat) (n : Nat) (h : off + n ≤ bs.length)
    (hk : bs[k]? = some 0#8) : (splice bs off (List.replicate n 0#8))[k]? = some 0#8 := by
  unfold splice
  rw [List.append_assoc, List.getElem?_append]
  split
  · rw [List.getElem?_take_of_lt (by simp at *; omega)]; exact hk
  · rw [List.getElem?_append]
    split
    · rw [List.getElem?_replicate, if_pos (by simp at *; omega)]
    · rw [List.getElem?_drop]
      rw [show off + (List.replicate n 0#8).length + (k - (List.take off bs).length -
        (List.replicate n 0#8).length) = k by simp at *; omega]
      exact hk

theorem unpack64_zero : unpack64 0#64 = List.replicate 8 0#8 := by decide

theorem DataNull.write {bs : List (BitVec 8)} (h : DataNull bs) (off : Nat) (hoff : off + 8 ≤ 400) :
    DataNull (splice bs off (unpack64 0#64)) := by
  rw [unpack64_zero]
  refine ⟨?_, fun i hi j hj => splice_get_zero _ _ _ _ (by rw [h.1]; omega) (h.2 i hi j hj)⟩
  have := h.1
  simp [splice, this]; omega

theorem DataNull.read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : DataNull bs) (hm : m ⊨ (a ↦ₛ bs) ∗ F) (i : Nat) (hi : i < 17) :
    m.read64 (a + BitVec.ofNat 64 (24 * i + 8)) = 0#64 ∧
      m.canRead (a + BitVec.ofNat 64 (24 * i + 8)) 8 = true := by
  have hl : 24 * i + 8 + 8 ≤ bs.length := by rw [h.1]; omega
  have e : bs = bs.take (24 * i + 8) ++ unpack64 0#64 ++ bs.drop (24 * i + 8 + 8) := by
    apply List.ext_getElem?
    intro k
    rw [unpack64_zero, List.append_assoc, List.getElem?_append]
    split
    · rename_i hk
      rw [List.getElem?_take_of_lt (by simp at hk; omega)]
    · rename_i hk
      simp only [List.length_take, not_lt] at hk
      rw [List.getElem?_append]
      split
      · rename_i hk2
        simp only [List.length_take, List.length_replicate] at hk2 ⊢
        rw [List.getElem?_replicate, if_pos (by omega)]
        have := h.2 i hi (k - (24 * i + 8)) (by omega)
        rwa [show 24 * i + 8 + (k - (24 * i + 8)) = k by omega] at this
      · rename_i hk2
        simp only [List.length_take, List.length_replicate, not_lt] at hk2 ⊢
        rw [List.getElem?_drop]
        congr 1; omega
  rw [e, pointsToBytes_append, pointsToBytes_append, ← pointsTo64_eq_bytes] at hm
  have elen : (bs.take (24 * i + 8)).length = 24 * i + 8 := by rw [List.length_take]; omega
  rw [elen] at hm
  have hm' : m ⊨ ((a + BitVec.ofNat 64 (24 * i + 8)) ↦₆₄ 0#64) ∗
      ((a ↦ₛ bs.take (24 * i + 8)) ∗
        ((a + BitVec.ofNat 64 (bs.take (24 * i + 8) ++ unpack64 0#64).length) ↦ₛ
          bs.drop (24 * i + 8 + 8)) ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  exact ⟨(sat64_read hm').1, (sat64_read hm').2.1⟩

/-- The block at `p`: its 400 bytes with the data pointers zero, beside `F`. -/
def Blk (p : BitVec 64) (F : SepProp) (m : Memory) : Prop :=
  ∃ bs : List (BitVec 8), DataNull bs ∧ m ⊨ (p ↦ₛ bs) ∗ F

theorem Blk.zero {p : BitVec 64} {F : SepProp} {m : Memory} (h : Blk p F m) (off : Nat)
    (hoff : off + 8 ≤ 400) :
    m.canWrite (p + BitVec.ofNat 64 off) 8 = true ∧
      Blk p F (m.write64 (p + BitVec.ofNat 64 off) 0#64) := by
  obtain ⟨bs, hd, hm⟩ := h
  have := sat_write64' hm off (by rw [hd.1]; omega) 0#64
  exact ⟨this.1, _, hd.write off hoff, this.2⟩

/-- The loop invariant between two of the sixteen entry blocks, at text offset `K`: `x19 = p`, the
state's data pointers zero, the pool and the callee stack. -/
def FreeInv (env : LibEnv) (ex : String → Option (State → State)) (r0 : BitVec 5 → BitVec 64)
    (v0 : BitVec 5 → BitVec 128) (p A : BitVec 64) (F : SepProp) (tr : List TraceEvent) (K : Nat)
    (st : State) : Prop :=
  st.status = .Running ∧ st.pc = env.pl.base + BitVec.ofNat 64 K ∧ st.sp = A ∧
    st.regs.regs 19#5 = p ∧ (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 30 → k ≠ 29#5 →
      st.regs.regs k = r0 k) ∧
    (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (st.vregs.regs k).truncate 64 = (v0 k).truncate 64) ∧
    (P env.pl ex).CodeLoaded st.mem ∧
    st.trace = tr ∧ Blk p (env.A.pool (Libc.AllocLog.allocLog tr) ∗ memRegion (A - 4096#64) 4096 ∗ F) st.mem

/-- One entry: `ldr x0, [x19, #data i]; stp xzr, xzr, [x19, #e]; str xzr, [x19, #e + 16];
bl free`, with `e = 24 (i - 1)`. -/
theorem free_entry (hE : EnvOk cpu env ex) {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {p A : BitVec 64} {F : SepProp} {tr : List TraceEvent} {Q : State → Prop}
    (hal : A &&& 0b1111#64 = 0#64) (K i : Nat) (hi : 1 ≤ i ∧ i < 17)
    (f1 : ∀ m, (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m
      (env.pl.base + BitVec.ofNat 64 K) = some (.ldr .W64 .X64 false (.gpr 0#5)
        (.Offset (.gpr 19#5) (BitVec.ofNat 64 (24 * i + 8)))))
    (f2 : ∀ m, (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m
      (env.pl.base + BitVec.ofNat 64 (K + 4)) = some (.stp .W64 .xzr .xzr
        (.Offset (.gpr 19#5) (BitVec.ofNat 64 (24 * (i - 1))))))
    (f3 : ∀ m, (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m
      (env.pl.base + BitVec.ofNat 64 (K + 4 + 4)) = some (.str .X64 .xzr
        (.Offset (.gpr 19#5) (BitVec.ofNat 64 (24 * (i - 1) + 16)))))
    (f4 : ∀ m, (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m
      (env.pl.base + BitVec.ofNat 64 (K + 4 + 4 + 4)) = some (.bl (env.pl.ρ "free" -
        (env.pl.base + BitVec.ofNat 64 (K + 4 + 4 + 4)))))
    (st : State) (h : FreeInv env ex r0 v0 p A F tr K st)
    (hk : ∀ st', FreeInv env ex r0 v0 p A F tr (K + 16) st' → Reach cpu (P env.pl ex) st' Q) :
    Reach cpu (P env.pl ex) st Q := by
  obtain ⟨hrun, hpc, hsp, h19, hkept, hv, hCL, htr, hblk⟩ := h
  have hP := placeable hE
  refine Reach.congr (mkS_self st) ?_
  rw [hpc, hsp]
  obtain ⟨r, er⟩ : ∃ r, r = st.regs.regs := ⟨_, rfl⟩
  rw [← er]
  rw [← er] at h19 hkept
  -- ldr
  have hrd : st.mem.read64 (p + BitVec.ofNat 64 (24 * i + 8)) = 0#64 ∧
      st.mem.canRead (p + BitVec.ofNat 64 (24 * i + 8)) 8 = true := by
    obtain ⟨bs, hd, hm⟩ := hblk
    exact hd.read hm i hi.2
  refine Reach.mk hrun (f1 _ hCL) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [h19]; exact hrd.2), h19, hrd.1, pc4]
  have g19 : upd r 0#5 0#64 19#5 = p := by rw [upd_ne _ _ (by decide), h19]
  -- stp xzr, xzr
  have z1 := hblk.zero (24 * (i - 1)) (by omega)
  have z2 := z1.2.zero (24 * (i - 1) + 8) (by omega)
  have e8 : p + BitVec.ofNat 64 (24 * (i - 1) + 8) = p + BitVec.ofNat 64 (24 * (i - 1)) + 8#64 := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have z1' := hblk.zero (24 * (i - 1) + 8) (by omega)
  refine Reach.mkC hrun hCL (f2 _ hCL) fun hCL2 => ?_
  rw [ex_stp64_xzr _ (by decide) _ (by rw [g19]; exact z1.1) (by rw [g19, ← e8]; exact z1'.1),
    g19, ← e8] at hCL2 ⊢
  rw [mkS_mem] at hCL2
  rw [pc4]
  have b2 := z2.2
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = (st.mem.write64 (p + BitVec.ofNat 64 (24 * (i - 1))) 0#64).write64
      (p + BitVec.ofNat 64 (24 * (i - 1) + 8)) 0#64 := ⟨_, rfl⟩
  rw [← em2] at hCL2 b2 ⊢
  -- str xzr
  have z3 := b2.zero (24 * (i - 1) + 16) (by omega)
  refine Reach.mkC hrun hCL2 (f3 _ hCL2) fun hCL3 => ?_
  rw [ex_str64_xzr _ (by decide) _ (by rw [g19]; exact z3.1), g19] at hCL3 ⊢
  rw [mkS_mem] at hCL3
  rw [pc4]
  obtain ⟨m3, em3⟩ : ∃ m3, m3 = m2.write64 (p + BitVec.ofNat 64 (24 * (i - 1) + 16)) 0#64 := ⟨_, rfl⟩
  have b3 := z3.2
  rw [← em3] at hCL3 b3 ⊢
  -- bl free(NULL)
  obtain ⟨bs, hd, hm⟩ := b3
  have hpre : m3 ⊨ (env.A.pool (Libc.AllocLog.allocLog tr) ∗ memRegion (A - 4096#64) 4096) ∗ ((p ↦ₛ bs) ∗ F) :=
    Satisfies.of_eq hm (by ac_rfl)
  refine bl_hook' hE extern_free (Libc.AllocLog.freeSpec env.A) (0#64, [], tr) (free_hook (hooksOk hE))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) ((p ↦ₛ bs) ∗ F) hrun (f4 _ hCL3) hal
    hCL3 ?_ fun sf r1 r2 r3 r4 r5 r6 hq => ?_
  · show m3 ⊨ (⌜_ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog tr) ∗ (if (0#64 : BitVec 64) = 0#64 then emp
        else env.A.live 0#64 ([] : List (BitVec 8)).length ∗ ((0#64 : BitVec 64) ↦ₛ []))) ∗ stackAt A externStack) ∗ _
    rw [if_pos rfl, sepConj_emp, show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl,
      sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, htr⟩, hpre⟩
    simp [Reg.x0]
  have hq0 : sf.mem ⊨ ((⌜sf.trace = tr⌝ ∗ env.A.pool (Libc.AllocLog.allocLog tr)) ∗
      memRegion (A - 4096#64) 4096) ∗ ((p ↦ₛ bs) ∗ F) := hq
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hq0
  obtain ⟨htr', hq'⟩ := hq0
  refine hk sf ⟨r1, ?_, r3, ?_, ?_, ?_, r6, htr', bs, hd, Satisfies.of_eq hq' (by ac_rfl)⟩
  · rw [r2, pc4]
  · rw [r4 19#5 (by decide) (by decide), g19]
  · intro k k1 k2 k3
    have n0 : k ≠ 0#5 := by intro h; subst h; simp at k1
    rw [r4 k (by omega) k2, upd_ne _ _ n0]
    exact hkept k k1 k2 k3
  · intro k k1 k2; rw [r5 k k1 k2]; exact hv k k1 k2

theorem leVal_zero : ∀ (l : List (BitVec 8)), leVal l = 0 → l = List.replicate l.length 0#8
  | [], _ => rfl
  | b :: l, h => by
    have h' : b.toNat + 256 * leVal l = 0 := h
    have e1 : b = 0#8 := BitVec.eq_of_toNat_eq (by simp; omega)
    have e2 := leVal_zero l (by omega)
    rw [List.length_cons, List.replicate_succ, e1, ← e2]

theorem DataNull.of_ok {bs : List (BitVec 8)} {q : List (BitVec 32)} (h : ErrBytesOk bs q) :
    DataNull bs := by
  obtain ⟨hl, _, _, htf, hd, _⟩ := h
  refine ⟨hl, fun i hi j hj => ?_⟩
  have h8 : u64At bs (24 * i + 8) = 0 := by
    by_cases h16 : i < 16
    · exact hd i h16
    · have : i = 16 := by omega
      subst this; exact htf
  have e := leVal_zero _ h8
  have hlen : ((bs.drop (24 * i + 8)).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, hl]; omega
  rw [hlen] at e
  have := congrArg (fun l => l[j]?) e
  simp only [List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_replicate, if_pos hj]
    at this
  exact this

/-- A call of `err_state_free(s)`, `s` a block whose data pointers are zero. -/
theorem errFree_call (hE : EnvOk cpu env ex) {sb : State} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    {p : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m) (h0 : r 0#5 = p)
    (hp : p ≠ 0#64) (hd : DataNull bs)
    (hm : m ⊨ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ env.A.live p bs.length ∗ (p ↦ₛ bs) ∗ memRegion (sp - 4128#64) 4128 ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = r 30#5 → sf.sp = sp → KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (P env.pl ex).CodeLoaded sf.mem →
      ∀ bs' : List (BitVec 8), bs'.length = bs.length →
      sf.trace = sb.trace ++ [(Libc.AllocLog.AllocEv.free p bs').toTrace] →
      (sf.mem ⊨ env.A.pool (Libc.AllocLog.allocLog sf.trace) ∗ memRegion (sp - 4128#64) 4128 ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 5528) r sp ps m v) Q := by
  have hP := placeable hE
  obtain ⟨A, eA⟩ : ∃ A, A = sp + 0xffffffffffffffe0#64 := ⟨_, rfl⟩
  have hAal : A &&& 15#64 = 0#64 := by rw [al16_iff] at hal ⊢; bv_omega
  -- the frame: callee stack below the saved registers
  have h1 : m ⊨ memRegion (sp - 4128#64) (4096 + 32) ∗
      (env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ env.A.live p bs.length ∗ (p ↦ₛ bs) ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  have h2 := sat_split (n := 4096) (k := 32) (by omega) h1
  rw [show sp - 4128#64 + BitVec.ofNat 64 4096 = A by rw [eA]; bv_omega] at h2
  have h3 : m ⊨ memRegion A (16 + 16) ∗ (memRegion (sp - 4128#64) 4096 ∗
      env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ env.A.live p bs.length ∗ (p ↦ₛ bs) ∗ F) := Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_split (n := 16) (k := 16) (by omega) h3
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at h4
  obtain ⟨c0, c1, h5⟩ := sat_cells2 h4
  have h6 : m ⊨ memRegion (A + 16#64) 16 ∗ ((A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗
      memRegion (sp - 4128#64) 4096 ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ env.A.live p bs.length ∗ (p ↦ₛ bs) ∗ F) :=
    Satisfies.of_eq h5 (by ac_rfl)
  obtain ⟨c2, c3, h7⟩ := sat_cells2 h6
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (memRegion (sp - 4128#64) 4096 ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗
      env.A.live p bs.length ∗ (p ↦ₛ bs) ∗ F) := ⟨_, rfl⟩
  rw [← eG] at h7
  have s29 : m ⊨ (A ↦₆₄ c0) ∗ (((A + 8#64) ↦₆₄ c1) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h7 (by ac_rfl)
  have s30 : m ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ c0) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h7 (by ac_rfl)
  have w29 := sat64_write s29 (r 29#5)
  have w30 : m.write64 A (r 29#5) ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ r 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w29 (by ac_rfl)
  have w30' := sat64_write w30 (r 30#5)
  have w19 : (m.write64 A (r 29#5)).write64 (A + 8#64) (r 30#5) ⊨ ((A + 16#64) ↦₆₄ c2) ∗
      ((A ↦₆₄ r 29#5) ∗ ((A + 8#64) ↦₆₄ r 30#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) :=
    Satisfies.of_eq w30' (by ac_rfl)
  have w19' := sat64_write w19 (r 19#5)
  -- cbz x0 (not taken); prologue
  refine Reach.mk hrun (c_5528 hP hCL) ?_
  rw [ex_cbz _ (by decide), h0, if_neg hp, pc4]
  refine Reach.mkC hrun hCL (c_5532 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal
    (by rw [← eA]; exact (sat64_read s29).2.2) (by rw [← eA]; exact (sat64_read s30).2.2)] at hCL1 ⊢
  rw [mkS_mem] at hCL1
  rw [← eA] at hCL1
  rw [← eA, pc4]
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = (m.write64 A (r 29#5)).write64 (A + 8#64) (r 30#5) := ⟨_, rfl⟩
  rw [← em1] at hCL1 w19 w19' ⊢
  -- ldr x8, [x0, #8]
  have hrd : m1.read64 (p + 8#64) = 0#64 ∧ m1.canRead (p + 8#64) 8 = true := by
    have hb : m1 ⊨ (p ↦ₛ bs) ∗ (((A + 16#64) ↦₆₄ c2) ∗ (A ↦₆₄ r 29#5) ∗ ((A + 8#64) ↦₆₄ r 30#5) ∗
        ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ memRegion (sp - 4128#64) 4096 ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗
        env.A.live p bs.length ∗ F) := Satisfies.of_eq w19 (by rw [eG]; ac_rfl)
    exact hd.read hb 0 (by omega)
  refine Reach.mk hrun (c_5536 hP hCL1) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [h0]; exact hrd.2), h0, hrd.1, pc4]
  -- str x19, [sp, #16]
  refine Reach.mkC hrun hCL1 (c_5540 hP hCL1) fun hCL2 => ?_
  rw [ex_str64_sp _ (by decide) _ hAal (sat64_read w19).2.2] at hCL2 ⊢
  rw [mkS_mem] at hCL2
  rw [pc4, show upd r 8#5 0#64 19#5 = r 19#5 from upd_ne _ _ (by decide)]
  rw [show upd r 8#5 0#64 19#5 = r 19#5 from upd_ne _ _ (by decide)] at hCL2
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = m1.write64 (A + 16#64) (r 19#5) := ⟨_, rfl⟩
  rw [← em2] at hCL2 w19' ⊢
  -- mov x19, x0; mov x29, sp; mov x0, x8
  refine Reach.mk hrun (c_5544 hP hCL2) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4, show upd r 8#5 0#64 0#5 = p by
    rw [upd_ne _ _ (by decide), h0]]
  refine Reach.mk hrun (c_5548 hP hCL2) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  refine Reach.mk hrun (c_5552 hP hCL2) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- bl free(NULL)
  have hpre : m2 ⊨ (env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ memRegion (sp - 4128#64) 4096) ∗ ((p ↦ₛ bs) ∗
      (env.A.live p bs.length ∗ (A ↦₆₄ r 29#5) ∗ ((A + 8#64) ↦₆₄ r 30#5) ∗
        ((A + 16#64) ↦₆₄ r 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ F)) :=
    Satisfies.of_eq w19' (by rw [eG]; ac_rfl)
  have estk : stackAt A externStack = memRegion (sp - 4128#64) 4096 := by
    unfold stackAt externStack
    rw [show A - BitVec.ofNat 64 4096 = sp - 4128#64 by rw [eA]; bv_omega]
  refine bl_hook' hE extern_free (Libc.AllocLog.freeSpec env.A) (0#64, [], sb.trace) (free_hook (hooksOk hE))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) ((p ↦ₛ bs) ∗
      (env.A.live p bs.length ∗ (A ↦₆₄ r 29#5) ∗ ((A + 8#64) ↦₆₄ r 30#5) ∗
        ((A + 16#64) ↦₆₄ r 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ F)) hrun (c_5556 hP hCL2) hAal hCL2
    ?_ fun st r1 r2 r3 r4 r5 r6 hq => ?_
  · show m2 ⊨ (⌜_ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ (if (0#64 : BitVec 64) = 0#64 then emp
        else env.A.live 0#64 ([] : List (BitVec 8)).length ∗ ((0#64 : BitVec 64) ↦ₛ []))) ∗ stackAt A externStack) ∗ _
    rw [if_pos rfl, sepConj_emp, estk, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, rfl⟩, hpre⟩
    simp [Reg.x0]
  have hq0 : st.mem ⊨ ((⌜st.trace = sb.trace⌝ ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace)) ∗
      memRegion (sp - 4128#64) 4096) ∗ ((p ↦ₛ bs) ∗
      (env.A.live p bs.length ∗ (A ↦₆₄ r 29#5) ∗ ((A + 8#64) ↦₆₄ r 30#5) ∗
        ((A + 16#64) ↦₆₄ r 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ F)) := by
    rw [← estk]; exact hq
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hq0
  obtain ⟨hstr, hq'⟩ := hq0
  obtain ⟨F', eF⟩ : ∃ F' : SepProp, F' = (env.A.live p bs.length ∗ (A ↦₆₄ r 29#5) ∗
      ((A + 8#64) ↦₆₄ r 30#5) ∗ ((A + 16#64) ↦₆₄ r 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ F) := ⟨_, rfl⟩
  rw [← eF] at hq'
  have estk' : memRegion (A - 4096#64) 4096 = memRegion (sp - 4128#64) 4096 := by
    rw [show A - 4096#64 = sp - 4128#64 by rw [eA]; bv_omega]
  have h0st : FreeInv env ex (upd r 29#5 (A + (0x000#12).zeroExtend 64)) v p A F' sb.trace 5560 st := by
    refine ⟨r1, by rw [r2, pc4], r3, ?_, ?_, r5, r6, hstr, bs, hd, ?_⟩
    · rw [r4 19#5 (by decide) (by decide)]
      simp (disch := decide) only [upd_ne, upd_same]
    · intro k k1 k2 k3
      have n0 : k ≠ 0#5 := by intro h; subst h; simp at k1
      have n8 : k ≠ 8#5 := by intro h; subst h; simp at k1
      have n19 : k ≠ 19#5 := by intro h; subst h; simp at k1
      have n30 : k ≠ 30#5 := by intro h; subst h; simp at k2
      rw [r4 k (by omega) k2]
      simp (disch := assumption) only [upd_ne]
    · rw [estk']
      exact Satisfies.of_eq hq' (by ac_rfl)
  
  refine free_entry hE hAal 5560 1 (by omega) (fun _ h => c_5560 hP h) (fun _ h => c_5564 hP h)
    (fun _ h => c_5568 hP h) (fun _ h => c_5572 hP h) st h0st fun st1 h1 => ?_
  refine free_entry hE hAal 5576 2 (by omega) (fun _ h => c_5576 hP h) (fun _ h => c_5580 hP h)
    (fun _ h => c_5584 hP h) (fun _ h => c_5588 hP h) st1 h1 fun st2 h2 => ?_
  refine free_entry hE hAal 5592 3 (by omega) (fun _ h => c_5592 hP h) (fun _ h => c_5596 hP h)
    (fun _ h => c_5600 hP h) (fun _ h => c_5604 hP h) st2 h2 fun st3 h3 => ?_
  refine free_entry hE hAal 5608 4 (by omega) (fun _ h => c_5608 hP h) (fun _ h => c_5612 hP h)
    (fun _ h => c_5616 hP h) (fun _ h => c_5620 hP h) st3 h3 fun st4 h4 => ?_
  refine free_entry hE hAal 5624 5 (by omega) (fun _ h => c_5624 hP h) (fun _ h => c_5628 hP h)
    (fun _ h => c_5632 hP h) (fun _ h => c_5636 hP h) st4 h4 fun st5 h5 => ?_
  refine free_entry hE hAal 5640 6 (by omega) (fun _ h => c_5640 hP h) (fun _ h => c_5644 hP h)
    (fun _ h => c_5648 hP h) (fun _ h => c_5652 hP h) st5 h5 fun st6 h6 => ?_
  refine free_entry hE hAal 5656 7 (by omega) (fun _ h => c_5656 hP h) (fun _ h => c_5660 hP h)
    (fun _ h => c_5664 hP h) (fun _ h => c_5668 hP h) st6 h6 fun st7 h7 => ?_
  refine free_entry hE hAal 5672 8 (by omega) (fun _ h => c_5672 hP h) (fun _ h => c_5676 hP h)
    (fun _ h => c_5680 hP h) (fun _ h => c_5684 hP h) st7 h7 fun st8 h8 => ?_
  refine free_entry hE hAal 5688 9 (by omega) (fun _ h => c_5688 hP h) (fun _ h => c_5692 hP h)
    (fun _ h => c_5696 hP h) (fun _ h => c_5700 hP h) st8 h8 fun st9 h9 => ?_
  refine free_entry hE hAal 5704 10 (by omega) (fun _ h => c_5704 hP h) (fun _ h => c_5708 hP h)
    (fun _ h => c_5712 hP h) (fun _ h => c_5716 hP h) st9 h9 fun st10 h10 => ?_
  refine free_entry hE hAal 5720 11 (by omega) (fun _ h => c_5720 hP h) (fun _ h => c_5724 hP h)
    (fun _ h => c_5728 hP h) (fun _ h => c_5732 hP h) st10 h10 fun st11 h11 => ?_
  refine free_entry hE hAal 5736 12 (by omega) (fun _ h => c_5736 hP h) (fun _ h => c_5740 hP h)
    (fun _ h => c_5744 hP h) (fun _ h => c_5748 hP h) st11 h11 fun st12 h12 => ?_
  refine free_entry hE hAal 5752 13 (by omega) (fun _ h => c_5752 hP h) (fun _ h => c_5756 hP h)
    (fun _ h => c_5760 hP h) (fun _ h => c_5764 hP h) st12 h12 fun st13 h13 => ?_
  refine free_entry hE hAal 5768 14 (by omega) (fun _ h => c_5768 hP h) (fun _ h => c_5772 hP h)
    (fun _ h => c_5776 hP h) (fun _ h => c_5780 hP h) st13 h13 fun st14 h14 => ?_
  refine free_entry hE hAal 5784 15 (by omega) (fun _ h => c_5784 hP h) (fun _ h => c_5788 hP h)
    (fun _ h => c_5792 hP h) (fun _ h => c_5796 hP h) st14 h14 fun st15 h15 => ?_
  refine free_entry hE hAal 5800 16 (by omega) (fun _ h => c_5800 hP h) (fun _ h => c_5804 hP h)
    (fun _ h => c_5808 hP h) (fun _ h => c_5812 hP h) st15 h15 fun st16 h16 => ?_
  -- epilogue and the tail call
  obtain ⟨hr16, hpc16, hsp16, h19, hkept, hv, hCL16, htr16, bs', hd', hm16⟩ := h16
  refine Reach.congr (mkS_self st16) ?_
  rw [hpc16, hsp16]
  obtain ⟨rf, erf⟩ : ∃ rf, rf = st16.regs.regs := ⟨_, rfl⟩
  rw [← erf]
  rw [← erf] at h19 hkept
  rw [estk', eF] at hm16
  have g19 : st16.mem ⊨ ((A + 16#64) ↦₆₄ r 19#5) ∗ ((p ↦ₛ bs') ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗
      memRegion (sp - 4128#64) 4096 ∗ env.A.live p bs.length ∗ (A ↦₆₄ r 29#5) ∗
      ((A + 8#64) ↦₆₄ r 30#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ F) := Satisfies.of_eq hm16 (by ac_rfl)
  have g29 : st16.mem ⊨ (A ↦₆₄ r 29#5) ∗ ((p ↦ₛ bs') ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗
      memRegion (sp - 4128#64) 4096 ∗ env.A.live p bs.length ∗ ((A + 16#64) ↦₆₄ r 19#5) ∗
      ((A + 8#64) ↦₆₄ r 30#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ F) := Satisfies.of_eq hm16 (by ac_rfl)
  have g30 : st16.mem ⊨ ((A + 8#64) ↦₆₄ r 30#5) ∗ ((p ↦ₛ bs') ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗
      memRegion (sp - 4128#64) 4096 ∗ env.A.live p bs.length ∗ ((A + 16#64) ↦₆₄ r 19#5) ∗
      (A ↦₆₄ r 29#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ F) := Satisfies.of_eq hm16 (by ac_rfl)
  refine Reach.mk hr16 (c_5816 hP hCL16) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4, h19]
  refine Reach.mk hr16 (c_5820 hP hCL16) ?_
  rw [ex_ldr64_sp _ (by decide) _ hAal (sat64_read g19).2.1, (sat64_read g19).1, pc4]
  refine Reach.mk hr16 (c_5824 hP hCL16) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hAal (sat64_read g29).2.1
    (sat64_read g30).2.1, (sat64_read g29).1, (sat64_read g30).1, pc4]
  rw [show A + 0x20#64 = sp by rw [eA]; bv_omega]
  refine Reach.mk hr16 (c_5828 hP hCL16) ?_
  rw [ex_b, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  -- reassemble the frame; the hook's stack is its upper part
  have hlen : bs'.length = bs.length := by rw [hd'.1, hd.1]
  have f1 : st16.mem ⊨ (A ↦₆₄ r 29#5) ∗ ((A + 8#64) ↦₆₄ r 30#5) ∗ ((p ↦ₛ bs') ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗
      memRegion (sp - 4128#64) 4096 ∗ env.A.live p bs.length ∗ ((A + 16#64) ↦₆₄ r 19#5) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ F) := Satisfies.of_eq hm16 (by ac_rfl)
  have f2 := sat_cells2_region f1
  have f3 : st16.mem ⊨ ((A + 16#64) ↦₆₄ r 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
      (memRegion A 16 ∗ (p ↦ₛ bs') ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ memRegion (sp - 4128#64) 4096 ∗
        env.A.live p bs.length ∗ F) := Satisfies.of_eq f2 (by ac_rfl)
  have f4 := sat_cells2_region f3
  have f5 : st16.mem ⊨ memRegion A 16 ∗ memRegion (A + 16#64) 16 ∗ ((p ↦ₛ bs') ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗
      memRegion (sp - 4128#64) 4096 ∗ env.A.live p bs.length ∗ F) := Satisfies.of_eq f4 (by ac_rfl)
  have f6 := sat_merge (n := 16) (k := 16) rfl (by omega) (by omega) f5
  have f7 : st16.mem ⊨ memRegion (sp - 4128#64) 4096 ∗ memRegion A (16 + 16) ∗ ((p ↦ₛ bs') ∗
      env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ env.A.live p bs.length ∗ F) := Satisfies.of_eq f6 (by ac_rfl)
  have f8 := sat_merge (n := 4096) (k := 32) (by rw [eA]; bv_omega) (by omega) (by omega) f7
  have f9 := sat_split (n := 32) (k := 4096) (by omega) (a := sp - 4128#64) f8
  rw [show sp - 4128#64 + BitVec.ofNat 64 32 = sp - 4096#64 by bv_omega] at f9
  have f10 : st16.mem ⊨ (p ↦ₛ bs') ∗ (memRegion (sp - 4128#64) 32 ∗ memRegion (sp - 4096#64) 4096 ∗
      env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ env.A.live p bs.length ∗ F) := Satisfies.of_eq f9 (by ac_rfl)
  have estk0 : stackAt sp externStack = memRegion (sp - 4096#64) 4096 := rfl
  obtain ⟨r', er'⟩ : ∃ r' : BitVec 5 → BitVec 64,
      r' = upd (upd (upd (upd rf 0#5 p) 19#5 (r 19#5)) 29#5 (r 29#5)) 30#5 (r 30#5) := ⟨_, rfl⟩
  rw [← er']
  refine hook_entry (linkOk hE) extern_free (Libc.AllocLog.freeSpec env.A) (p, bs', sb.trace)
    (free_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (memRegion (sp - 4128#64) 32 ∗ F) hr16 hal hCL16 ?_ fun sf hret hpost => ?_
  · show st16.mem ⊨ (⌜_ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog sb.trace) ∗ (if p = 0#64 then emp
        else env.A.live p bs'.length ∗ (p ↦ₛ bs'))) ∗ stackAt sp externStack) ∗ _
    rw [if_neg hp, estk0, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, htr16⟩, ?_⟩
    · rw [er']; simp (disch := decide) [Reg.x0, upd_ne]
    · rw [hlen]; exact Satisfies.of_eq f10 (by ac_rfl)
  have hpost00 : sf.mem ⊨ ((if p = 0#64 then ⌜sf.trace = sb.trace⌝ ∗ env.A.pool (Libc.AllocLog.allocLog sb.trace)
      else ⌜sf.trace = sb.trace ++ [(Libc.AllocLog.AllocEv.free p bs').toTrace]⌝ ∗
      env.A.pool (Libc.AllocLog.allocLog sb.trace ++ [Libc.AllocLog.AllocEv.free p bs'])) ∗
      memRegion (sp - 4096#64) 4096) ∗ (memRegion (sp - 4128#64) 32 ∗ F) := hpost
  rw [if_neg hp] at hpost00
  have hpost0 := hpost00
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost0
  obtain ⟨htrf, hpost'⟩ := hpost0
  have hlog : Libc.AllocLog.allocLog sf.trace = Libc.AllocLog.allocLog sb.trace ++ [Libc.AllocLog.AllocEv.free p bs'] := by
    rw [htrf]; exact allocLog_snoc _ _ (by intro p n h; cases h)
  have p1 : sf.mem ⊨ memRegion (sp - 4128#64) 32 ∗ memRegion (sp - 4096#64) 4096 ∗
      (env.A.pool (Libc.AllocLog.allocLog sf.trace) ∗ F) := by
    rw [hlog]; exact Satisfies.of_eq hpost' (by ac_rfl)
  have p2 := sat_merge (n := 32) (k := 4096) (by bv_omega) (by omega) (by omega) p1
  have p3 : sf.mem ⊨ env.A.pool (Libc.AllocLog.allocLog sf.trace) ∗ memRegion (sp - 4128#64) 4128 ∗ F :=
    Satisfies.of_eq p2 (by ac_rfl)
  refine hcont sf hret.running ?_ hret.sp ?_ ?_ hret.code bs' hlen htrf p3
  · rw [hret.pc, er', upd_same]
  · intro k k1 k2
    rw [hret.kept k k1 k2, er']
    have n0 : k ≠ 0#5 := by intro h; subst h; simp at k1
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at k2
    by_cases n29 : k = 29#5
    · subst n29; rw [upd_ne _ _ (by decide), upd_same]
    by_cases n19 : k = 19#5
    · subst n19; rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_same]
    simp (disch := assumption) only [upd_ne]
    have a1 : k.toNat ≠ 19 := fun h => n19 (BitVec.eq_of_toNat_eq (by simpa using h))
    have a2 : k.toNat ≠ 29 := fun h => n29 (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [hkept k (by omega) k2 n29]
    simp (disch := assumption) only [upd_ne]
  · intro k k1 k2; rw [hret.vkept k k1 k2]; exact hv k k1 k2

end AeadNoLeaksTl
end

section
/-! `CRYPTO_set_thread_local` (text offset 11484). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

theorem fr_set : fr "CRYPTO_set_thread_local" = 4192 := by decide

theorem addr_errFree (pl : Placement) : addr pl errFreeSym = pl.base + BitVec.ofNat 64 5528 :=
  fnAddr_of (by decide +kernel)

/-- The eight saved doublewords of the frame at `A`. -/
def Saved (A : BitVec 64) (r0 : BitVec 5 → BitVec 64) (c : BitVec 64) : SepProp :=
  (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 24#64) ↦₆₄ c) ∗
    ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗
    ((A + 56#64) ↦₆₄ r0 19#5)

/-- What stays beside the thread-local layer through the run: the callee stack, the saved
registers, the lent data and the caller frame. -/
def Base (env : LibEnv) (A : BitVec 64) (r0 : BitVec 5 → BitVec 64) (c : BitVec 64) (R : SepProp) :
    SepProp :=
  memRegion (A - 4128#64) 4128 ∗ Saved A r0 c ∗ Lent env.pl ∗ R

/-- The pure part of the postcondition of `CRYPTO_set_thread_local` for the blocks `o'` the library
holds after the call, which returned `w` in `w0`. -/
def SetPure (env : LibEnv) (o : TlBlocks) (e : BitVec 64) (o' : TlBlocks) (s0 st : State) (w : BitVec 32) : Prop :=
  o.Le o' ∧ Libc.AllocLog.LogsNet s0 st (o.blocks ++ [(e, errStateSize)]) o'.blocks ∧
    (if w = 1#32 then o'.errAddr = e ∧ o'.hasState = true
     else w = 0#32 ∧ o'.hasState = false ∧
       (env.reliable = false ∨ NoRoom env s0 (if o = .none then [arraySize] else [])))

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- The epilogue at 11680. -/
theorem set_epilogue (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o o' : TlBlocks) (e A c : BitVec 64)
    (w : BitVec 32) (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 64#64)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hk : ∀ k : BitVec 5, 24 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hw : (r 0#5).truncate 32 = w)
    (hpure : SetPure env o e o' s0 st w)
    (hm : m ⊨ tlState env o' ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
      Base env A s0.regs.regs c R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 11680) r A ps m v)
      (Outcome env.pl (setTlSpec 4192 cpu env) (o, e) R s0) := by
  have hP := placeable hE
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0] at hk hm
  obtain ⟨M, eM⟩ : ∃ M : SepProp, M = (tlState env o' ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
      memRegion (A - 4128#64) 4128 ∗ Lent env.pl ∗ R) := ⟨_, rfl⟩
  have h0 : m ⊨ Saved A r0 c ∗ M := Satisfies.of_eq hm (by rw [eM]; unfold Base; ac_rfl)
  unfold Saved at h0
  have g20 : m ⊨ ((A + 48#64) ↦₆₄ r0 20#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 56#64) ↦₆₄ r0 19#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g19 : m ⊨ ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g23 : m ⊨ ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g22 : m ⊨ ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
      ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g21 : m ⊨ ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
      ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g29 : m ⊨ (A ↦₆₄ r0 29#5) ∗ (((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
      ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g30 : m ⊨ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (((A + 40#64) ↦₆₄ r0 21#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
      ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have e56 : A + 48#64 + 8#64 = A + 56#64 := by bv_omega
  have e40 : A + 32#64 + 8#64 = A + 40#64 := by bv_omega
  refine Reach.mk hrun (c_11680 hP hCL) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal (sat64_read g20).2.1
    (by rw [e56]; exact (sat64_read g19).2.1), e56, (sat64_read g20).1, (sat64_read g19).1, pc4]
  refine Reach.mk hrun (c_11684 hP hCL) ?_
  rw [ex_ldr64_sp _ (by decide) _ hal (sat64_read g23).2.1, (sat64_read g23).1, pc4]
  refine Reach.mk hrun (c_11688 hP hCL) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal (sat64_read g22).2.1
    (by rw [e40]; exact (sat64_read g21).2.1), e40, (sat64_read g22).1, (sat64_read g21).1, pc4]
  refine Reach.mk hrun (c_11692 hP hCL) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hal (sat64_read g29).2.1
    (sat64_read g30).2.1, (sat64_read g29).1, (sat64_read g30).1, pc4]
  rw [show A + 0x40#64 = s0.sp by rw [esp]]
  refine Reach.mk hrun (c_11696 hP hCL) ?_
  rw [ex_ret]
  refine Reach.done (outcome_of_done (done_of_mkS hrun ?_ rfl ?_ hv ?_))
  · rw [upd_same, er0]
  · intro k hk1 hk2
    rw [← er0]
    by_cases h19 : k = 19#5
    · subst h19; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h20 : k = 20#5
    · subst h20; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h21 : k = 21#5
    · subst h21; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h22 : k = 22#5
    · subst h22; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h23 : k = 23#5
    · subst h23; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h29 : k = 29#5
    · subst h29; simp (disch := decide) only [upd_ne, upd_same]
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at hk2
    simp (disch := assumption) only [upd_ne]
    have a : ∀ j : Nat, j < 32 → k ≠ BitVec.ofNat 5 j → k.toNat ≠ j := fun j hj h e =>
      h (BitVec.eq_of_toNat_eq (by simp [e, Nat.mod_eq_of_lt hj]))
    have a1 := a 19 (by omega) h19
    have a2 := a 20 (by omega) h20
    have a3 := a 21 (by omega) h21
    have a4 := a 22 (by omega) h22
    have a5 := a 23 (by omega) h23
    have a6 := a 29 (by omega) h29
    exact hk k (by omega) (by omega)
  · have eframe : stackFrame s0 4192 = memRegion (A - 4128#64) 4192 := by
      show memRegion (s0.sp - BitVec.ofNat 64 4192) 4192 = _
      rw [esp, show A + 64#64 - BitVec.ofNat 64 4192 = A - 4128#64 by bv_omega]
    show m ⊨ (∃∗ o'' : TlBlocks, ⌜_⌝ ∗ tlState env o'' ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      Libc.errnoAny env.ea ∗ stackFrame s0 4192) ∗ Lent env.pl ∗ R
    have ew : (mkS st (r0 30#5) r s0.sp ps m v).readReg32 .x0 = w := hw
    have ew' : ∀ rr : BitVec 5 → BitVec 64, rr 0#5 = r 0#5 → ∀ pc sp,
        (mkS st pc rr sp ps m v).readReg32 .x0 = w := fun rr h _ _ => by
      simp [State.readReg32, Reg.x0, h]; exact hw
    rw [ew' _ (by simp (disch := decide) only [upd_ne]) _ _, eframe]
    -- put the frame back together
    have a1 : m ⊨ ((A + 48#64) ↦₆₄ r0 20#5) ∗ ((A + 48#64 + 8#64) ↦₆₄ r0 19#5) ∗
        ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
        ((A + 16#64 + 8#64) ↦₆₄ c) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
        ((A + 32#64 + 8#64) ↦₆₄ r0 21#5) ∗ M) :=
      Satisfies.of_eq h0 (by
        rw [e56, e40, show A + 16#64 + 8#64 = A + 24#64 by bv_omega]; ac_rfl)
    have a2 := sat_cells2_region a1
    have a3 : m ⊨ ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 32#64 + 8#64) ↦₆₄ r0 21#5) ∗
        ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
        ((A + 16#64 + 8#64) ↦₆₄ c) ∗ memRegion (A + 48#64) 16 ∗ M) := Satisfies.of_eq a2 (by ac_rfl)
    have a4 := sat_cells2_region a3
    have a5 : m ⊨ ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c) ∗
        ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ memRegion (A + 32#64) 16 ∗
        memRegion (A + 48#64) 16 ∗ M) := Satisfies.of_eq a4 (by ac_rfl)
    have a6 := sat_cells2_region a5
    have a7 : m ⊨ (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (memRegion (A + 16#64) 16 ∗
        memRegion (A + 32#64) 16 ∗ memRegion (A + 48#64) 16 ∗ M) := Satisfies.of_eq a6 (by ac_rfl)
    have a8 := sat_cells2_region a7
    have b1 : m ⊨ memRegion (A + 32#64) 16 ∗ memRegion (A + 48#64) 16 ∗ (memRegion A 16 ∗
        memRegion (A + 16#64) 16 ∗ M) := Satisfies.of_eq a8 (by ac_rfl)
    have b2 := sat_merge (n := 16) (k := 16) (by bv_omega) (by omega) (by omega) b1
    have b3 : m ⊨ memRegion A 16 ∗ memRegion (A + 16#64) 16 ∗ (memRegion (A + 32#64) (16 + 16) ∗
        M) := Satisfies.of_eq b2 (by ac_rfl)
    have b4 := sat_merge (n := 16) (k := 16) rfl (by omega) (by omega) b3
    have b5 : m ⊨ memRegion A (16 + 16) ∗ memRegion (A + 32#64) (16 + 16) ∗ M :=
      Satisfies.of_eq b4 (by ac_rfl)
    have b6 := sat_merge (n := 32) (k := 32) rfl (by omega) (by omega) b5
    rw [eM] at b6
    have b7 : m ⊨ memRegion (A - 4128#64) 4128 ∗ memRegion A (32 + 32) ∗ (tlState env o' ∗
        env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq b6 (by ac_rfl)
    have b8 := sat_merge (n := 4128) (k := 64) (by bv_omega) (by omega) (by omega) b7
    rw [sepExists_sepConj, sat_sepExists]
    refine ⟨o', ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨hpure, Satisfies.of_eq b8 (by ac_rfl)⟩

end AeadNoLeaksTl
end

section
/-! Writing a doubleword inside a block held under `UserSpace.within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl.W

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw ProofLib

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

theorem within_merge (P Q : SepProp) :
    UserSpace.within P ∗ UserSpace.within Q ⊢ UserSpace.within (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, hp, hq⟩, heapOk_union.mpr ⟨o1, o2⟩⟩

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1

def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact heapOk_empty

theorem Range_add_ofNat {a : BitVec 64} {n o k : Nat} (h : UserSpace.Range a n) (hk : o + k ≤ n) :
    UserSpace.Range (a + BitVec.ofNat 64 o) k := by
  unfold UserSpace.Range at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := a.isLt
  have : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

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

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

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

theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

theorem write64 {a x : BitVec 64} {F : SepProp} {m : Memory} (v : BitVec 64)
    (h : m ⊨ UserSpace.within (a ↦₆₄ x) ∗ F) :
    m.write64 a v ⊨ UserSpace.within (a ↦₆₄ v) ∗ F := by
  rw [pointsTo64_eq_bytes] at h ⊢
  have hr := rng_bytes h (by simp)
  have h' := sat_sep_mono h (within_elim _)
  rw [← pointsTo64_eq_bytes] at h'
  have w := sat64_write h' v
  rw [pointsTo64_eq_bytes] at w
  exact within_pre (Bnd_bytes _ _ (by simpa using hr)) w

end AeadNoLeaksTl.W
end

section
section
/-! # The library's blocks are distinct from each other and from any block owned beside them -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

theorem ne_of_sep {m : Memory} {a q : BitVec 64} {bs cs : List (BitVec 8)} {F : SepProp}
    (hb : bs ≠ []) (hc : cs ≠ []) (h : m ⊨ (a ↦ₛ bs) ∗ (q ↦ₛ cs) ∗ F) : a ≠ q := by
  cases bs with
  | nil => exact absurd rfl hb
  | cons b bs =>
    cases cs with
    | nil => exact absurd rfl hc
    | cons c cs => exact ne_of_sep_bytes h

/-- The cells and the token of an allocator block. -/
theorem sat_blockWith_cells {m : Memory} {A : Libc.AllocLog.Allocator} {p : BitVec 64}
    {bs : List (BitVec 8)} {F : SepProp} (h : m ⊨ Libc.AllocLog.blockWith A p bs ∗ F) :
    m ⊨ (p ↦ₛ bs) ∗ A.live p bs.length ∗ F := by
  unfold Libc.AllocLog.blockWith at h
  rw [sepConj_assoc, sat_pure_sep] at h
  have h1 := sat_sep_mono h.2 (W.within_elim _)
  exact Satisfies.of_eq h1 (by ac_rfl)

theorem blocks_sizeAt_single {a q : BitVec 64} {k : Nat} (h : a ≠ q) :
    Blocks.sizeAt [(a, k)] q = none := by
  simp [Blocks.sizeAt, h]

theorem sat_errState_cells {m : Memory} {A : Libc.AllocLog.Allocator} {e : BitVec 64} {F : SepProp}
    (h : m ⊨ errState A e ∗ F) :
    ∃ bs : List (BitVec 8), bs ≠ [] ∧ m ⊨ (e ↦ₛ bs) ∗ A.live e bs.length ∗ F := by
  unfold errState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨bs, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  obtain ⟨⟨q, hq⟩, h⟩ := h
  refine ⟨bs, ?_, sat_blockWith_cells h⟩
  intro hn; have := hq.1; rw [hn] at this; simp at this

end AeadNoLeaksTl

end
end

section
/-! The paths of `CRYPTO_set_thread_local` after the key is known. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem sat_drop_right {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨h1, h2, hd, rfl, a, _⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, a, Heap.Matches.of_union_left hm⟩

/-- The out-of-memory outcome `setTlSpec` allows: the process ends, the allocator having no room for
the array `calloc(1, 40)` asks for (`o` holds no array). -/
theorem set_oom {s0 sf : State} {o : TlBlocks} {e : BitVec 64} {R F : SepProp} (hs : sf.status = .OutOfMemory)
    (hno : NoRoom env s0 (if o = .none then [arraySize] else []))
    (h : sf.mem ⊨ R ∗ F) : Outcome env.pl (setTlSpec 4192 cpu env) (o, e) R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  show sf.mem ⊨ ⌜NoRoom env s0 (if o = .none then [arraySize] else [])⌝ ∗ R
  rw [sat_pure_sep]
  exact ⟨hno, sat_drop_right h⟩

theorem keeps_unwrap {α : Type} {m : Memory} {S : Spec α} {x : α} {s0 sf : State} {F : SepProp}
    (h : m ⊨ (S.keepsTrace).post x s0 sf ∗ F) : sf.trace = s0.trace ∧ m ⊨ S.post x s0 sf ∗ F := by
  have h' := h
  simp only [Spec.keepsTrace] at h'
  rw [sepConj_assoc, sat_pure_sep] at h'
  exact h'

/-- The registers of the paths after `mov x20, x2`. -/
structure Regs (env : LibEnv) (r : BitVec 5 → BitVec 64) (s : BitVec 64) : Prop where
  r19 : r 19#5 = s
  r20 : r 20#5 = env.pl.base + BitVec.ofNat 64 5528
  r21 : r 21#5 = 0#64

/-- The registers `19`–`28` after a call. -/
theorem Regs.of_kept {r r' : BitVec 5 → BitVec 64} {s : BitVec 64} {sf : State} (h : Regs env r s)
    (hk : KeptRegs sf r') (e : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → r' k = r k) :
    Regs env sf.regs.regs s :=
  ⟨by rw [hk _ (by decide) (by decide), e _ (by decide) (by decide)]; exact h.r19,
    by rw [hk _ (by decide) (by decide), e _ (by decide) (by decide)]; exact h.r20,
    by rw [hk _ (by decide) (by decide), e _ (by decide) (by decide)]; exact h.r21⟩

/-- `upd` at a register below `x19` keeps `x19`–`x28`. -/
theorem upd_hi (r : BitVec 5 → BitVec 64) (j : BitVec 5) (x : BitVec 64)
    (hj : j.toNat < 19 ∨ j.toNat = 30) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → upd r j x k = r k := by
  intro k k1 k2
  apply upd_ne
  intro e; subst e; omega

/-- The failure path at 11668: `destructor(value)`, return 0; the library keeps the blocks `ok`. -/
theorem set_fail (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o ok : TlBlocks) (e A c : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 64#64)
    (hle : o.Le ok) (hkeep : ok.hasState = false)
    (hfail : env.reliable = false ∨ NoRoom env s0 (if o = .none then [arraySize] else []))
    (hne : ok.blocks.sizeAt e = none) (hnd : (ok.blocks.map Prod.fst).Nodup)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hreg : Regs env r e)
    (hk : ∀ k : BitVec 5, 24 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hLN : Libc.AllocLog.LogsNet s0 st (o.blocks ++ [(e, errStateSize)]) (ok.blocks ++ [(e, errStateSize)]))
    (hm : m ⊨ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ tlState env ok ∗
      Libc.errnoAny env.ea ∗ Base env A s0.regs.regs c R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 11668) r A ps m v)
      (Outcome env.pl (setTlSpec 4192 cpu env) (o, e) R s0) := by
  have hP := placeable hE
  unfold errState at hm
  rw [sepExists_sepConj, sat_sepExists] at hm
  obtain ⟨bs, hm⟩ := hm
  unfold Libc.AllocLog.blockWith at hm
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨hbs, hm⟩ := hm
  rw [sat_pure_sep] at hm
  obtain ⟨⟨hs0, _⟩, hm⟩ := hm
  replace hm := sat_sep_mono hm (within_elim _)
  simp only [sepConj_assoc] at hm
  obtain ⟨q, hq⟩ := hbs
  refine Reach.mk hrun (c_11668 hP hCL) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (c_11672 hP hCL) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  rw [upd_ne _ _ (by decide), hreg.r20]
  have hm' : m ⊨ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ env.A.live e bs.length ∗ (e ↦ₛ bs) ∗
      memRegion (A - 4128#64) 4128 ∗
      (tlState env ok ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm (by unfold Base; ac_rfl)
  refine errFree_call hE hrun hal hCL (p := e) ?_ hs0 (DataNull.of_ok hq) hm'
    fun sf r1 r2 r3 r4 r5 r6 bs' hlen htrf hq' => ?_
  · rw [upd_ne _ _ (by decide), upd_same, hreg.r19]
  rw [upd_same] at r2
  rw [← mkS_self sf, r2, r3]
  have hCf := r6
  refine Reach.mk r1 (c_11676 hP hCf) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  have hl : bs'.length = errStateSize := by rw [hlen]; exact hq.1
  have hLN2 : Libc.AllocLog.LogsNet st sf (ok.blocks ++ [(e, errStateSize)]) ok.blocks := by
    have := logsNet_free ok.blocks hnd e bs' hne htrf
    rwa [hl] at this
  refine set_epilogue hE s0 R o ok e A c 0#32 hal esp sf _ _ sf.mem _ r1 hCf ?_ ?_ ?_ ?_ ?_
  · intro k k1 k2
    have n0 : k ≠ 0#5 := by intro h; subst h; simp at k1
    rw [upd_ne _ _ n0, r4 k (by omega) (by omega),
      upd_hi _ _ _ (Or.inr rfl) k (by omega) (by omega),
      upd_hi _ _ _ (Or.inl (by decide)) k (by omega) (by omega)]
    exact hk k k1 k2
  · intro k k1 k2; rw [r5 k k1 k2]; exact hv k k1 k2
  · rw [upd_same]; rfl
  · refine ⟨hle, logsNet_trans hLN hLN2, ?_⟩
    rw [if_neg (by decide)]
    exact ⟨rfl, hkeep, hfail⟩
  · exact Satisfies.of_eq hq' (by unfold Base; ac_rfl)

/-- The path at 11572: store the destructor under the lock, then the value. -/
theorem set_lock (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o : TlBlocks) (e A c : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 64#64) (k : BitVec 32) (w : BitVec 64)
    (hw0 : w ≠ 0#64) (hwe : w ≠ e) (ho : o = TlBlocks.none ∨ o = TlBlocks.array w)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hreg : Regs env r e) (h22 : r 22#5 = w)
    (hk : ∀ k : BitVec 5, 24 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hLN : Libc.AllocLog.LogsNet s0 st (o.blocks ++ [(e, errStateSize)]) ((TlBlocks.array w).blocks ++ [(e, errStateSize)]))
    (hm : m ⊨ tlD env (.array w) ∗ tlL env ∗ tlP env (.array w) (.key k) ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      Libc.errnoAny env.ea ∗ Base env A s0.regs.regs c R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 11572) r A ps m v)
      (Outcome env.pl (setTlSpec 4192 cpu env) (o, e) R s0) := by
  have hP := placeable hE
  have hle : o.Le (TlBlocks.array w) := by
    rcases ho with rfl | rfl
    · exact trivial
    · exact Or.inl rfl
  -- the stack below the frame
  have hsplit : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4128#64) 4128 ∗ F) →
      mm ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4128#64) 32 ∗ F := by
    intro mm F h
    have h' := sat_split (n := 32) (k := 4096) (by omega) h
    rw [show A - 4128#64 + BitVec.ofNat 64 32 = A - 4096#64 by bv_omega] at h'
    exact Satisfies.of_eq h' (by ac_rfl)
  have hmerge : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4096#64) 4096 ∗
      memRegion (A - 4128#64) 32 ∗ F) → mm ⊨ memRegion (A - 4128#64) 4128 ∗ F := by
    intro mm F h
    have h' : mm ⊨ memRegion (A - 4128#64) 32 ∗ memRegion (A - 4096#64) 4096 ∗ F :=
      Satisfies.of_eq h (by ac_rfl)
    exact sat_merge (n := 32) (k := 4096) (by bv_omega) (by omega) (by omega) h'
  -- the lock
  have hL : ∀ (mm : Memory) (F : SepProp), (mm ⊨ tlL env ∗ F) →
      mm ⊨ env.T.mutexUnlocked (env.pl.ρ lockSym) ∗ F := by
    intro mm F h
    unfold tlL at h
    rw [sepExists_sepConj, sat_sepExists] at h
    obtain ⟨z, h⟩ := h
    cases z with
    | false => simpa using h
    | true =>
      simp only [if_true] at h
      refine sat_sep_mono h ?_
      have := env.T.mutex_init (env.pl.ρ lockSym)
      rwa [mutexBytes hE] at this
  have hmL : m ⊨ env.T.mutexUnlocked (env.pl.ρ lockSym) ∗ (tlD env (.array w) ∗ tlP env (.array w) (.key k) ∗
      errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Base env A s0.regs.regs c R) :=
    hL _ _ (Satisfies.of_eq hm (by ac_rfl))
  refine a_11572 hP hrun hCL ?_
  have hlk : "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]" = lockSym := rfl
  rw [hlk]
  -- bl pthread_mutex_lock
  obtain ⟨spec, hs, hpre', hpan, hexit, hoom, hpost'⟩ :=
    maybeReliableK (env := env) (Libc.mutexLockSpec env.T.toPthread) (Libc.mutexLockNoFailSpec env.T.toPthread)
      (mutexLock_hook (hooksOk hE)) (fun h => mutexLockNoFail_hook (reliableHooks hE h)) rfl rfl
      rfl rfl (fun _ _ sf => sf.readReg32 .x0 = 0#32) (fun _ _ _ => rfl)
  have hF1 : m ⊨ env.T.mutexUnlocked (env.pl.ρ lockSym) ∗ memRegion (A - 4096#64) 4096 ∗
      (memRegion (A - 4128#64) 32 ∗ tlD env (.array w) ∗ tlP env (.array w) (.key k) ∗ errState env.A e ∗
      env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) := by
    have h1 : m ⊨ memRegion (A - 4128#64) 4128 ∗ (env.T.mutexUnlocked (env.pl.ρ lockSym) ∗
        tlD env (.array w) ∗ tlP env (.array w) (.key k) ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq hmL (by unfold Base; ac_rfl)
    exact Satisfies.of_eq (hsplit _ _ h1) (by ac_rfl)
  refine bl_hook' hE extern_mutex_lock spec (env.pl.ρ lockSym) hs
    (fun _ _ _ => by rw [hpan]; rfl) (fun _ _ _ _ => by rw [hexit]; rfl)
    (fun _ _ _ => by rw [hoom]; rfl)
    (memRegion (A - 4128#64) 32 ∗ tlD env (.array w) ∗ tlP env (.array w) (.key k) ∗ errState env.A e ∗
      env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R)
    hrun (c_11580 hP hCL) hal hCL ?_ fun sg g1 g2 g3 g4 g5 g6 hq => ?_
  · rw [hpre']
    show m ⊨ (⌜_⌝ ∗ env.T.mutexUnlocked (env.pl.ρ lockSym) ∗ stackAt A externStack) ∗ _
    rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
      sat_pure_sep]
    exact ⟨by simp [Reg.x0, mkS_readGpr, upd_apply], Satisfies.of_eq hF1 (by ac_rfl)⟩
  obtain ⟨hok, hq⟩ := hpost' _ _ _ _ _ hq
  obtain ⟨htr1, hq⟩ := keeps_unwrap hq
  have htr1 : sg.trace = st.trace := htr1
  have hq1 : sg.mem ⊨ ((if sg.readReg32 .x0 = 0#32 then env.T.mutexLocked (env.pl.ρ lockSym)
      else env.T.mutexUnlocked (env.pl.ρ lockSym)) ∗ memRegion (A - 4096#64) 4096) ∗
      (memRegion (A - 4128#64) 32 ∗ tlD env (.array w) ∗ tlP env (.array w) (.key k) ∗ errState env.A e ∗
      env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) := hq
  rw [← mkS_self sg, g2, g3, pc4]
  have hRg : Regs env sg.regs.regs e :=
    hreg.of_kept g4 (upd_hi _ _ _ (Or.inl (by decide)))
  have h22g : sg.regs.regs 22#5 = w := by
    rw [g4 _ (by decide) (by decide), upd_hi _ _ _ (Or.inl (by decide)) _ (by decide) (by decide),
      h22]
  have hkg : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = s0.regs.regs j := by
    intro j j1 j2
    rw [g4 j (by omega) (by omega), upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2]
    exact hk j j1 j2
  have hvg : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [g5 j j1 j2]; exact hv j j1 j2
  refine Reach.mk g1 (c_11584 hP g6) ?_
  rw [ex_cbnz32 _ (by decide)]
  have ew : (sg.regs.regs 0#5).truncate 32 = sg.readReg32 .x0 := rfl
  rw [ew]
  by_cases hz : sg.readReg32 .x0 = 0#32
  case neg =>
    rw [if_neg hz, show env.pl.base + BitVec.ofNat 64 11584 + 0x54#64 =
      env.pl.base + BitVec.ofNat 64 11668 from pc_add _ _ 84]
    have hrel : env.reliable = false := by
      cases h : env.reliable with
      | false => rfl
      | true => exact absurd (hok h) hz
    rw [if_neg hz] at hq1
    have hne : (TlBlocks.array w).blocks.sizeAt e = none := blocks_sizeAt_single hwe
    have hnd : ((TlBlocks.array w).blocks.map Prod.fst).Nodup := by simp [TlBlocks.blocks]
    refine set_fail hE s0 R o (.array w) e A c hal esp hle rfl (Or.inl hrel) hne hnd sg _ _ sg.mem _ g1 g6
      hRg hkg hvg (logsNet_of_trace htr1 hLN) ?_
    rw [htr1]
    have h1 : sg.mem ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4128#64) 32 ∗
        (env.T.mutexUnlocked (env.pl.ρ lockSym) ∗ tlD env (.array w) ∗ tlP env (.array w) (.key k) ∗
        errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗
        Lent env.pl ∗ R) := Satisfies.of_eq hq1 (by ac_rfl)
    have h2 := hmerge _ _ h1
    have h3 : sg.mem ⊨ tlL env ∗ (tlD env (.array w) ∗ tlP env (.array w) (.key k) ∗
        errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Base env A s0.regs.regs c R) := by
      have h4 : sg.mem ⊨ env.T.mutexUnlocked (env.pl.ρ lockSym) ∗ (tlD env (.array w) ∗
          tlP env (.array w) (.key k) ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
          Base env A s0.regs.regs c R) := Satisfies.of_eq h2 (by unfold Base; ac_rfl)
      unfold tlL
      rw [sepExists_sepConj, sat_sepExists]
      exact ⟨false, h4⟩
    have h5 : sg.mem ⊨ tlD env (.array w) ∗ tlL env ∗ tlP env (.array w) (.key k) ∗
        (errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
          Base env A s0.regs.regs c R) := Satisfies.of_eq h3 (by ac_rfl)
    have h6 := tlState_fold (by simp) h5
    exact Satisfies.of_eq h6 (by ac_rfl)
  case pos =>
    rw [if_pos hz, pc4]
    rw [if_pos hz] at hq1
    refine a_11588 hP g1 g6 ?_
    refine a_11596 hP g1 g6 ?_
    have hds : "_ZN4bsslL13g_destructorsE [crypto_thread_pthread_cc]" = destructorsSym := rfl
    rw [hds, hlk]
    -- the destructor slot
    have h1 : sg.mem ⊨ tlD env (.array w) ∗ (env.T.mutexLocked (env.pl.ρ lockSym) ∗
        memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4128#64) 32 ∗ tlP env (.array w) (.key k) ∗
        errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗
        Lent env.pl ∗ R) := Satisfies.of_eq hq1 (by ac_rfl)
    unfold tlD at h1
    rw [sepExists_sepConj, sat_sepExists] at h1
    obtain ⟨d, h1⟩ := h1
    rw [sepConj_assoc, sat_pure_sep] at h1
    obtain ⟨_, h1⟩ := h1
    rw [pointsToBytes_append, leN8, ← pointsTo64_eq_bytes,
      show (unpack64 d).length = 8 from rfl, sepConj_assoc] at h1
    obtain ⟨dst, edst⟩ : ∃ x, x = env.pl.ρ destructorsSym := ⟨_, rfl⟩
    rw [← edst] at h1 ⊢
    have h21 : extendVal .W64 (sg.regs.regs 21#5) .UXTW 3 = 0#64 :=
      extendVal_uxtw0 _ (by rw [hRg.r21]; rfl)
    refine Reach.mkC g1 g6 (c_11604 hP g6) fun hCL1 => ?_
    have ea8 : ∀ x : BitVec 64, upd (upd sg.regs.regs 8#5 dst) 0#5 x 8#5 +
        extendVal .W64 (upd (upd sg.regs.regs 8#5 dst) 0#5 x 21#5) .UXTW 3 = dst := by
      intro x
      rw [upd_ne _ _ (by decide), upd_same, upd_ne _ _ (by decide), upd_ne _ _ (by decide), h21,
        BitVec.add_zero]
    have h20 : ∀ x : BitVec 64, upd (upd sg.regs.regs 8#5 dst) 0#5 x 20#5 =
        env.pl.base + BitVec.ofNat 64 5528 := by
      intro x
      rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide)]
      exact hRg.r20
    rw [ex_str64_uxtw _ _ _ (by decide) (by decide) (by decide)
      (by rw [ea8]; exact (sat64_read h1).2.2), ea8, h20, pc4] at hCL1 ⊢
    rw [mkS_mem] at hCL1
    have w1 := sat64_write h1 (env.pl.base + BitVec.ofNat 64 5528)
    obtain ⟨m1, em1⟩ : ∃ m1, m1 = sg.mem.write64 dst (env.pl.base + BitVec.ofNat 64 5528) :=
      ⟨_, rfl⟩
    rw [← em1] at w1 hCL1 ⊢
    -- the destructor slot again
    have h2 : m1 ⊨ tlD env (.both w e) ∗ (env.T.mutexLocked (env.pl.ρ lockSym) ∗
        memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4128#64) 32 ∗ tlP env (.array w) (.key k) ∗
        errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗
        Lent env.pl ∗ R) := by
      unfold tlD
      rw [sepExists_sepConj, sat_sepExists]
      refine ⟨env.pl.base + BitVec.ofNat 64 5528, ?_⟩
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨Or.inr (addr_errFree env.pl).symm, fun _ => (addr_errFree env.pl).symm⟩, ?_⟩
      rw [pointsToBytes_append, leN8, ← pointsTo64_eq_bytes,
        show (unpack64 (env.pl.base + BitVec.ofNat 64 5528)).length = 8 from rfl, sepConj_assoc,
        ← edst]
      exact w1
    -- bl pthread_mutex_unlock
    have hF2 : m1 ⊨ env.T.mutexLocked (env.pl.ρ lockSym) ∗ memRegion (A - 4096#64) 4096 ∗
        (memRegion (A - 4128#64) 32 ∗ tlD env (.both w e) ∗ tlP env (.array w) (.key k) ∗ errState env.A e ∗
        env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq h2 (by ac_rfl)
    refine bl_hook' hE extern_mutex_unlock (Libc.mutexUnlockSpec env.T.toPthread).keepsTrace (env.pl.ρ lockSym)
      (mutexUnlock_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
      (memRegion (A - 4128#64) 32 ∗ tlD env (.both w e) ∗ tlP env (.array w) (.key k) ∗ errState env.A e ∗
        env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R)
      g1 (c_11608 hP hCL1) hal hCL1 ?_ fun sh q1 q2 q3 q4 q5 q6 hu => ?_
    · show m1 ⊨ (⌜_⌝ ∗ env.T.mutexLocked (env.pl.ρ lockSym) ∗ stackAt A externStack) ∗ _
      rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
        sat_pure_sep]
      exact ⟨by simp [Reg.x0, mkS_readGpr, upd_apply], Satisfies.of_eq hF2 (by ac_rfl)⟩
    obtain ⟨htr2, hu⟩ := keeps_unwrap hu
    have htr2 : sh.trace = st.trace := htr2.trans htr1
    have hu' : sh.mem ⊨ ((⌜sh.readReg32 .x0 = 0#32⌝ ∗ env.T.mutexUnlocked (env.pl.ρ lockSym)) ∗
        memRegion (A - 4096#64) 4096) ∗ (memRegion (A - 4128#64) 32 ∗ tlD env (.both w e) ∗
        tlP env (.array w) (.key k) ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
        Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) := hu
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hu'
    obtain ⟨_, hu'⟩ := hu'
    rw [← mkS_self sh, q2, q3, pc4]
    have hRh : Regs env sh.regs.regs e := hRg.of_kept q4 (fun j j1 j2 => by
      rw [upd_hi _ _ _ (Or.inl (by decide)) j j1 j2, upd_hi _ _ _ (Or.inl (by decide)) j j1 j2])
    have h22h : sh.regs.regs 22#5 = w := by
      rw [q4 _ (by decide) (by decide), upd_ne _ _ (by decide), upd_ne _ _ (by decide), h22g]
    have hkh : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → sh.regs.regs j = s0.regs.regs j := by
      intro j j1 j2
      rw [q4 j (by omega) (by omega), upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2,
        upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2]
      exact hkg j j1 j2
    have hvh : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
        (sh.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
      intro j j1 j2; rw [q5 j j1 j2]; exact hvg j j1 j2
    -- the value
    have ez0 : zeros arraySize = leN 8 (0#64).toNat ++ zeros 32 := by decide
    have h3 : sh.mem ⊨ Libc.AllocLog.blockWith env.A w (leN 8 (0#64).toNat ++ zeros 32) ∗
        (env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) w ∗
        env.T.mutexUnlocked (env.pl.ρ lockSym) ∗ memRegion (A - 4096#64) 4096 ∗
        memRegion (A - 4128#64) 32 ∗ tlD env (.both w e) ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq hu' (by simp only [tlP, tlB, TlBlocks.arrayAddr, ez0]; ac_rfl)
    unfold Libc.AllocLog.blockWith at h3
    rw [sepConj_assoc, sat_pure_sep] at h3
    obtain ⟨hwa, h3⟩ := h3
    replace h3 := sat_sep_mono h3 (W.within_split _ _)
    rw [pointsToBytes_append, leN8, ← pointsTo64_eq_bytes,
      show (unpack64 0#64).length = 8 from rfl, sepConj_assoc] at h3
    obtain ⟨F3, eF3⟩ : ∃ F : SepProp, F = (env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) w ∗
        env.T.mutexUnlocked (env.pl.ρ lockSym) ∗ memRegion (A - 4096#64) 4096 ∗
        memRegion (A - 4128#64) 32 ∗ tlD env (.both w e) ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) := ⟨_, rfl⟩
    rw [← eF3] at h3
    have h4 : sh.mem ⊨ UserSpace.within ((w ↦₆₄ 0#64) ∗ ((w + BitVec.ofNat 64 8) ↦ₛ zeros 32)) ∗
        (UserSpace.within (env.A.live w (unpack64 0#64 ++ zeros 32).length) ∗ F3) := by
      exact Satisfies.of_eq h3 (by ac_rfl)
    replace h4 := sat_sep_mono h4 (W.within_split _ _)
    rw [sepConj_assoc] at h4
    refine Reach.mk q1 (c_11612 hP q6) ?_
    rw [ex_movz32 _ (by decide), pc4]
    have h21h : extendVal .W64 (sh.regs.regs 21#5) .UXTW 3 = 0#64 :=
      extendVal_uxtw0 _ (by rw [hRh.r21]; rfl)
    refine Reach.mkC q1 q6 (c_11616 hP q6) fun hCL2 => ?_
    have ea22 : ∀ x : BitVec 64, upd sh.regs.regs 0#5 x 22#5 +
        extendVal .W64 (upd sh.regs.regs 0#5 x 21#5) .UXTW 3 = w := by
      intro x
      rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), h22h, h21h, BitVec.add_zero]
    have h19 : ∀ x : BitVec 64, upd sh.regs.regs 0#5 x 19#5 = e := by
      intro x; rw [upd_ne _ _ (by decide)]; exact hRh.r19
    rw [ex_str64_uxtw _ _ _ (by decide) (by decide) (by decide)
      (by rw [ea22]; exact (sat64_read (sat_sep_mono h4 (W.within_elim _))).2.2), ea22, h19, pc4]
      at hCL2 ⊢
    rw [mkS_mem] at hCL2
    have w2 := W.write64 e h4
    obtain ⟨m2, em2⟩ : ∃ m2, m2 = sh.mem.write64 w e := ⟨_, rfl⟩
    rw [← em2] at w2 hCL2 ⊢
    refine Reach.mk q1 (c_11620 hP hCL2) ?_
    rw [ex_b, show env.pl.base + BitVec.ofNat 64 (11608 + 4 + 4 + 4) + 0x3c#64 =
      env.pl.base + BitVec.ofNat 64 11680 from pc_add _ _ 60]
    have hle' : o.Le (TlBlocks.both w e) := by
      rcases ho with rfl | rfl
      · exact trivial
      · exact Or.inr ⟨e, rfl⟩
    refine set_epilogue hE s0 R o (.both w e) e A c 1#32 hal esp sh _ _ m2 _ q1 hCL2 ?_ hvh ?_ ?_ ?_
    · intro j j1 j2
      have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
      rw [upd_ne _ _ n0]
      exact hkh j j1 j2
    · rw [upd_same]; rfl
    · refine ⟨hle', logsNet_of_trace htr2 hLN, ?_⟩
      rw [if_pos rfl]
      exact ⟨rfl, rfl⟩
    · rw [← sepConj_assoc] at w2
      have w3 := sat_sep_mono w2 (W.within_merge _ _)
      have elen : (unpack64 0#64 ++ zeros 32).length = (leN 8 e.toNat ++ zeros 32).length := by
        rw [leN8]; rfl
      rw [pointsTo64_eq_bytes, show w + BitVec.ofNat 64 8 =
        w + BitVec.ofNat 64 (unpack64 e).length from rfl, ← pointsToBytes_append, ← leN8, elen]
        at w3
      have w4 : m2 ⊨ (UserSpace.within (env.A.live w (leN 8 e.toNat ++ zeros 32).length) ∗
          UserSpace.within (w ↦ₛ (leN 8 e.toNat ++ zeros 32))) ∗ F3 :=
        Satisfies.of_eq w3 (by ac_rfl)
      have w5 := sat_sep_mono w4 (W.within_merge _ _)
      have w6 : m2 ⊨ Libc.AllocLog.blockWith env.A w (leN 8 e.toNat ++ zeros 32) ∗ F3 := by
        unfold Libc.AllocLog.blockWith
        rw [sepConj_assoc, sat_pure_sep]
        exact ⟨hwa, w5⟩
      rw [eF3] at w6
      have w7 : m2 ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4128#64) 32 ∗
          (Libc.AllocLog.blockWith env.A w (leN 8 e.toNat ++ zeros 32) ∗
          env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
          (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) w ∗
          env.T.mutexUnlocked (env.pl.ρ lockSym) ∗ tlD env (.both w e) ∗ errState env.A e ∗
          env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
          Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :=
        Satisfies.of_eq w6 (by ac_rfl)
      have w8 := hmerge _ _ w7
      have w9 : m2 ⊨ env.T.mutexUnlocked (env.pl.ρ lockSym) ∗
          (Libc.AllocLog.blockWith env.A w (leN 8 e.toNat ++ zeros 32) ∗
          env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
          (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) w ∗
          tlD env (.both w e) ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
          Libc.errnoAny env.ea ∗ Base env A s0.regs.regs c R) :=
        Satisfies.of_eq w8 (by unfold Base; ac_rfl)
      have w10 : m2 ⊨ tlL env ∗
          (Libc.AllocLog.blockWith env.A w (leN 8 e.toNat ++ zeros 32) ∗
          env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
          (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) w ∗
          tlD env (.both w e) ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
          Libc.errnoAny env.ea ∗ Base env A s0.regs.regs c R) := by
        unfold tlL
        rw [sepExists_sepConj, sat_sepExists]
        exact ⟨false, w9⟩
      have w11 : m2 ⊨ tlD env (.both w e) ∗ tlL env ∗ tlP env (.both w e) (.key k) ∗
          (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
            Base env A s0.regs.regs c R) := by
        refine Satisfies.of_eq w10 ?_
        simp only [tlP, tlB, TlBlocks.arrayAddr]
        ac_rfl
      have w12 := tlState_fold (by simp) w11
      rw [htr2]
      exact Satisfies.of_eq w12 (by ac_rfl)

end AeadNoLeaksTl
end

section
/-! The first call for a thread (`calloc`, `pthread_setspecific`) and the contract of
`CRYPTO_set_thread_local`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem tlP_key0 (env : LibEnv) (k : BitVec 32) :
    tlP env .none (.key k) = (env.T.onceDone (env.pl.ρ onceSym) ∗
      (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ (env.pl.ρ keySym ↦₃₂ k) ∗
      env.T.tsd k (addr env.pl tldSym) 0#64) := by
  simp only [tlP, tlB, TlBlocks.arrayAddr, sepConj_emp]

/-- A block of the allocator and the error state `e` owned beside it are at different addresses. -/
theorem block_ne_err {m : Memory} {A : Libc.AllocLog.Allocator} {p e : BitVec 64} {z : List (BitVec 8)}
    {F : SepProp} (hz : z ≠ []) (h : m ⊨ Libc.AllocLog.blockWith A p z ∗ errState A e ∗ F) : p ≠ e := by
  have h1 := sat_blockWith_cells h
  have h2 : m ⊨ errState A e ∗ ((p ↦ₛ z) ∗ A.live p z.length ∗ F) := Satisfies.of_eq h1 (by ac_rfl)
  obtain ⟨cs, hcs, h3⟩ := sat_errState_cells h2
  have h4 : m ⊨ (p ↦ₛ z) ∗ (e ↦ₛ cs) ∗ (A.live e cs.length ∗ A.live p z.length ∗ F) :=
    Satisfies.of_eq h3 (by ac_rfl)
  exact ne_of_sep hz hcs h4

/-- The path at 11624: `calloc` the thread's value array and set it. -/
theorem set_alloc (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (e A c : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 64#64) (k : BitVec 32)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hreg : Regs env r e) (h23 : r 23#5 = pageOf (env.pl.ρ keySym))
    (hk : ∀ k : BitVec 5, 24 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (htr0 : st.trace = s0.trace)
    (hm : m ⊨ tlD env .none ∗ tlL env ∗ tlP env .none (.key k) ∗ errState env.A e ∗
      env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ Base env A s0.regs.regs c R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 11624) r A ps m v)
      (Outcome env.pl (setTlSpec 4192 cpu env) (.none, e) R s0) := by
  have hP := placeable hE
  have hsplit : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4128#64) 4128 ∗ F) →
      mm ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4128#64) 32 ∗ F := by
    intro mm F h
    have h' := sat_split (n := 32) (k := 4096) (by omega) h
    rw [show A - 4128#64 + BitVec.ofNat 64 32 = A - 4096#64 by bv_omega] at h'
    exact Satisfies.of_eq h' (by ac_rfl)
  have hmerge : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4096#64) 4096 ∗
      memRegion (A - 4128#64) 32 ∗ F) → mm ⊨ memRegion (A - 4128#64) 4128 ∗ F := by
    intro mm F h
    have h' : mm ⊨ memRegion (A - 4128#64) 32 ∗ memRegion (A - 4096#64) 4096 ∗ F :=
      Satisfies.of_eq h (by ac_rfl)
    exact sat_merge (n := 32) (k := 4096) (by bv_omega) (by omega) (by omega) h'
  -- errno
  unfold Libc.errnoAny at hm
  have hm0 : m ⊨ (∃∗ e : BitVec 32, Glibc.errnoAt env.ea e) ∗ (tlD env .none ∗
      tlL env ∗ tlP env .none (.key k) ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      Base env A s0.regs.regs c R) := Satisfies.of_eq hm (by ac_rfl)
  rw [sepExists_sepConj, sat_sepExists] at hm0
  obtain ⟨e0, hm1⟩ := hm0
  refine Reach.mk hrun (c_11624 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_11628 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  have hF1 : m ⊨ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Glibc.errnoAt env.ea e0) ∗
      memRegion (A - 4096#64) 4096 ∗
      (R ∗ memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗ tlP env .none (.key k) ∗
      errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) := by
    have h1 : m ⊨ memRegion (A - 4128#64) 4128 ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        Glibc.errnoAt env.ea e0 ∗ R ∗ tlD env .none ∗ tlL env ∗
        tlP env .none (.key k) ∗ errState env.A e ∗ Saved A s0.regs.regs c ∗
        Lent env.pl) := Satisfies.of_eq hm1 (by unfold Base; ac_rfl)
    exact Satisfies.of_eq (hsplit _ _ h1) (by ac_rfl)
  refine Reach.mk hrun (c_11632 hP hCL) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine hook_entry_gen (linkOk hE) extern_calloc (Libc.AllocLog.callocSpec env.A env.ea)
    (1, 40, e0, st.trace) (calloc_hook (hooksOk hE)) rfl
    (R ∗ memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗ tlP env .none (.key k) ∗
      errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) hrun hal hCL ?_
    (fun sg hret hq => ?_) (fun sf ho hn => ?_)
  · show m ⊨ (⌜_ ∧ _ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Glibc.errnoAt env.ea e0) ∗
      stackAt A externStack) ∗ _
    rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
      sat_pure_sep]
    exact ⟨⟨by simp [Reg.x0, mkS_readGpr, upd_apply], by simp [Reg.x1, mkS_readGpr, upd_apply], rfl⟩,
      Satisfies.of_eq hF1 (by ac_rfl)⟩
  case refine_3 =>
    rcases ho with ⟨hr, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hs', h⟩
    · exact absurd hr.2.2 hn
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · have h' := (sat_pure_sep.mp (show sf.mem ⊨ ⌜¬ env.A.fits (Libc.AllocLog.allocLog st.trace) (1 * 40)⌝ ∗ _ from h))
      refine set_oom hs' ?_ h'.2
      rw [if_pos rfl]
      intro hfit
      exact h'.1 (by rw [htr0] at *; exact hfit.1)
  have g1 := hret.running
  have g6 := hret.code
  have g2 : sg.pc = env.pl.base + BitVec.ofNat 64 11636 := by
    rw [hret.pc]; simp
  have g3 := hret.sp
  have g4 : KeptRegs sg (upd (upd r 0#5 ((((1#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64))
      1#5 ((((0x28#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64)) := by
    intro j j1 j2
    rw [hret.kept j j1 j2, upd_ne]
    intro h; subst h; simp at j2
  have g5 := hret.vkept
  rw [← mkS_self sg, g2, g3]
  have hRg : Regs env sg.regs.regs e := hreg.of_kept g4 (fun j j1 j2 => by
    rw [upd_hi _ _ _ (Or.inl (by decide)) j j1 j2, upd_hi _ _ _ (Or.inl (by decide)) j j1 j2])
  have h23g : sg.regs.regs 23#5 = pageOf (env.pl.ρ keySym) := by
    rw [g4 _ (by decide) (by decide), upd_ne _ _ (by decide), upd_ne _ _ (by decide), h23]
  have hkg : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = s0.regs.regs j := by
    intro j j1 j2
    rw [g4 j (by omega) (by omega), upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2,
      upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2]
    exact hk j j1 j2
  have hvg : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [g5 j j1 j2]; exact hv j j1 j2
  obtain ⟨p, ep⟩ : ∃ p, p = sg.readReg64 .x0 := ⟨_, rfl⟩
  have e0r : sg.regs.regs 0#5 = p := by rw [ep]; simp [Reg.x0, readGpr_eq]
  have hq' : sg.mem ⊨ ((if sg.readReg64 .x0 = 0#64 then
          ⌜sg.trace = st.trace ∧ (1 * 40 = 0 ∨ 2 ^ 64 ≤ 1 * 40 ∨ ¬ env.A.fits (Libc.AllocLog.allocLog st.trace) (1 * 40))⌝ ∗
            env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
            ∃∗ e' : BitVec 32, ⌜(1 * 40 ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ 1 * 40 → e' = Libc.ENOMEM)⌝ ∗
              Glibc.errnoAt env.ea e'
        else ⌜1 * 40 < 2 ^ 64 ∧ sg.trace = st.trace ++ [(Libc.AllocLog.AllocEv.malloc (sg.readReg64 .x0) (1 * 40)).toTrace] ∧
            Libc.AllocLog.liveAfter (Libc.AllocLog.allocLog st.trace) (sg.readReg64 .x0) = none⌝ ∗
          env.A.pool (Libc.AllocLog.allocLog st.trace ++ [.malloc (sg.readReg64 .x0) (1 * 40)]) ∗
          Libc.AllocLog.blockWith env.A (sg.readReg64 .x0) (List.replicate (1 * 40) 0#8) ∗
            Libc.errnoAny env.ea) ∗
      memRegion (A - 4096#64) 4096) ∗ (R ∗ memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗
      tlP env .none (.key k) ∗ errState env.A e ∗ Saved A s0.regs.regs c ∗
      Lent env.pl) := hq
  rw [← ep] at hq'
  refine Reach.mk g1 (c_11636 hP g6) ?_
  rw [ex_cbz _ (by decide), e0r]
  by_cases hz : p = 0#64
  · rw [if_pos hz, show env.pl.base + BitVec.ofNat 64 11636 + 0x20#64 =
      env.pl.base + BitVec.ofNat 64 11668 from pc_add _ _ 32]
    rw [if_pos hz] at hq'
    have h1 : sg.mem ⊨ ⌜sg.trace = st.trace ∧ (1 * 40 = 0 ∨ 2 ^ 64 ≤ 1 * 40 ∨
        ¬ env.A.fits (Libc.AllocLog.allocLog st.trace) (1 * 40))⌝ ∗ ((∃∗ e' : BitVec 32,
          ⌜(1 * 40 ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ 1 * 40 → e' = Libc.ENOMEM)⌝ ∗ Glibc.errnoAt env.ea e') ∗
        (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
        memRegion (A - 4128#64) 32 ∗ tlD env .none ∗
        tlL env ∗ tlP env .none (.key k) ∗ errState env.A e ∗ Saved A s0.regs.regs c ∗
        Lent env.pl)) := Satisfies.of_eq hq' (by ac_rfl)
    rw [sat_pure_sep] at h1
    obtain ⟨⟨htg, hfit⟩, h1⟩ := h1
    rw [sepExists_sepConj, sat_sepExists] at h1
    obtain ⟨e', h1⟩ := h1
    rw [sepConj_assoc, sat_pure_sep] at h1
    obtain ⟨_, h1⟩ := h1
    have h2 : sg.mem ⊨ Libc.errnoAny env.ea ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        memRegion (A - 4096#64) 4096 ∗ R ∗
        memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗ tlP env .none (.key k) ∗
        errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) := by
      unfold Libc.errnoAny
      rw [sepExists_sepConj, sat_sepExists]
      exact ⟨e', h1⟩
    have h3 := hmerge _ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ R ∗
      tlD env .none ∗ tlL env ∗
      tlP env .none (.key k) ∗ errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl)
      (Satisfies.of_eq h2 (by ac_rfl))
    have hno : NoRoom env s0 (if (TlBlocks.none = TlBlocks.none) then [arraySize] else []) := by
      rw [if_pos rfl]
      intro hf
      rcases hfit with h | h | h
      · omega
      · omega
      · exact h (by rw [htr0]; exact hf.1)
    have hLN : Libc.AllocLog.LogsNet s0 sg (TlBlocks.none.blocks ++ [(e, errStateSize)])
        (TlBlocks.none.blocks ++ [(e, errStateSize)]) :=
      logsNet_nil _ (by simp [TlBlocks.blocks]) (htg.trans htr0)
    refine set_fail hE s0 R .none .none e A c hal esp trivial rfl (Or.inr hno)
      (by simp [TlBlocks.blocks, Libc.AllocLog.Blocks.sizeAt]) (by simp [TlBlocks.blocks]) sg _ _ sg.mem _ g1 g6 hRg hkg hvg
      hLN ?_
    have h4 : sg.mem ⊨ tlD env .none ∗ tlL env ∗ tlP env .none (.key k) ∗
        (errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗ Libc.errnoAny env.ea ∗
          Base env A s0.regs.regs c R) := by
      rw [htg]; exact Satisfies.of_eq h3 (by unfold Base; ac_rfl)
    exact Satisfies.of_eq (tlState_fold (ph := .key k) (by simp) h4) (by ac_rfl)
  rw [if_neg hz, pc4]
  rw [if_neg hz] at hq'
  simp only [Nat.one_mul] at hq'
  have h1 : sg.mem ⊨ ⌜40 < 2 ^ 64 ∧ sg.trace = st.trace ++ [(Libc.AllocLog.AllocEv.malloc p 40).toTrace] ∧
      Libc.AllocLog.liveAfter (Libc.AllocLog.allocLog st.trace) p = none⌝ ∗
      (Libc.AllocLog.blockWith env.A p (List.replicate 40 0#8) ∗
      env.A.pool (Libc.AllocLog.allocLog st.trace ++ [.malloc p 40]) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗ tlP env .none (.key k) ∗
      errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) :=
    Satisfies.of_eq hq' (by ac_rfl)
  rw [sat_pure_sep] at h1
  obtain ⟨⟨hlt, htg, hlive⟩, h1⟩ := h1
  have hlog : Libc.AllocLog.allocLog sg.trace =
      Libc.AllocLog.allocLog st.trace ++ [.malloc p 40] := by
    rw [htg]; exact allocLog_snoc _ _ (by intro p' n h; cases h; norm_num)
  rw [← hlog] at h1
  have hwe : p ≠ e := by
    refine block_ne_err (m := sg.mem) (A := env.A) (z := List.replicate 40 0#8) (by simp)
      (F := env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗ tlP env .none (.key k) ∗
      Saved A s0.regs.regs c ∗ Lent env.pl) ?_
    exact Satisfies.of_eq h1 (by ac_rfl)
  have hsz : Libc.AllocLog.Blocks.sizeAt [(e, errStateSize)] p = none := blocks_sizeAt_single hwe.symm
  have hnd1 : (([(e, errStateSize)] : Libc.AllocLog.Blocks).map Prod.fst).Nodup := by simp
  have hL1 : Libc.AllocLog.LogsNet s0 sg [(e, errStateSize)] ((p, 40) :: [(e, errStateSize)]) :=
    logsNet_malloc_cons _ hnd1 p 40 (by norm_num) hsz (by rw [← htr0]; exact hlive) (by rw [← htr0]; exact htg)
  -- mov x22, x0 ; ldr w0, [x23] ; mov x1, x22 ; bl pthread_setspecific
  refine Reach.mk g1 (c_11640 hP g6) ?_
  rw [ex_mov _ _ (by decide) (by decide), e0r, pc4]
  have hky : "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]" = keySym := rfl
  have gky : sg.mem ⊨ (env.pl.ρ keySym ↦₃₂ k) ∗ (env.T.tsd k (addr env.pl tldSym) 0#64 ∗
      env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
      Libc.AllocLog.blockWith env.A p (List.replicate 40 0#8) ∗
      Libc.errnoAny env.ea ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗ errState env.A e ∗
      Saved A s0.regs.regs c ∗ Lent env.pl) :=
    Satisfies.of_eq h1 (by rw [tlP_key0]; ac_rfl)
  refine Reach.mk g1 (c_11644 hP g6) ?_
  rw [hky, ex_ldr32_gpr _ _ (by decide) (by decide) _
    (by rw [upd_ne _ _ (by decide), h23g, pageOf_add_lo]; exact (sat32_read gky).2.1),
    upd_ne _ _ (by decide), h23g, pageOf_add_lo, (sat32_read gky).1, pc4]
  refine Reach.mk g1 (c_11648 hP g6) ?_
  rw [ex_mov _ _ (by decide) (by decide), upd_ne _ _ (by decide), upd_same, pc4]
  obtain ⟨spec2, hs2, hpre2, hpan2, hexit2, hoom2, hpost2⟩ :=
    maybeReliableK (env := env) (Libc.setSpecificSpec env.T.toPthread) (Libc.setSpecificNoFailSpec env.T.toPthread)
      (setSpecific_hook (hooksOk hE)) (fun h => setSpecificNoFail_hook (reliableHooks hE h)) rfl rfl
      rfl rfl (fun _ _ sf => sf.readReg32 .x0 = 0#32) (fun _ _ _ => rfl)
  have hF2 : sg.mem ⊨ env.T.tsd k (addr env.pl tldSym) 0#64 ∗ memRegion (A - 4096#64) 4096 ∗
      ((env.pl.ρ keySym ↦₃₂ k) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
      (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ Libc.AllocLog.blockWith env.A p (List.replicate 40 0#8) ∗
      Libc.errnoAny env.ea ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗ R ∗ memRegion (A - 4128#64) 32 ∗
      tlD env .none ∗ tlL env ∗
      errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) :=
    Satisfies.of_eq gky (by ac_rfl)
  refine Reach.mk g1 (c_11652 hP g6) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine hook_entry (linkOk hE) extern_setspecific spec2 (k, addr env.pl tldSym, 0#64, p) hs2
    (fun _ _ _ => by rw [hpan2]; rfl) (fun _ _ _ _ => by rw [hexit2]; rfl)
    (fun _ _ _ => by rw [hoom2]; rfl) rfl
    ((env.pl.ρ keySym ↦₃₂ k) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
      (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ Libc.AllocLog.blockWith env.A p (List.replicate 40 0#8) ∗
      Libc.errnoAny env.ea ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗ R ∗ memRegion (A - 4128#64) 32 ∗
      tlD env .none ∗ tlL env ∗
      errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) g1 hal g6 ?_
    fun sh hret2 hu => ?_
  · rw [hpre2]
    show sg.mem ⊨ (⌜_⌝ ∗ env.T.tsd k (addr env.pl tldSym) 0#64 ∗ stackAt A externStack) ∗ _
    rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
      sat_pure_sep]
    exact ⟨by constructor <;> simp [Reg.x0, Reg.x1, State.readReg32, mkS_readGpr, upd_apply],
      Satisfies.of_eq hF2 (by ac_rfl)⟩
  obtain ⟨hok2, hu⟩ := hpost2 _ _ _ _ _ hu
  obtain ⟨htrh, hu⟩ := keeps_unwrap hu
  have htrh : sh.trace = sg.trace := htrh
  have q1 := hret2.running
  have q6 := hret2.code
  have q2 : sh.pc = env.pl.base + BitVec.ofNat 64 11656 := by
    rw [hret2.pc]; simp
  have q3 := hret2.sp
  rw [← mkS_self sh, q2, q3]
  have q4 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → j ≠ 22#5 →
      sh.regs.regs j = sg.regs.regs j := by
    intro j j1 j2 j3
    have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
    have n1 : j ≠ 1#5 := by intro h; subst h; simp at j1
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [hret2.kept j (by omega) (by omega)]
    simp only [upd_ne _ _ n30, upd_ne _ _ n1, upd_ne _ _ n0, upd_ne _ _ j3]
  have q22 : sh.regs.regs 22#5 = p := by
    rw [hret2.kept _ (by decide) (by decide)]
    simp (disch := decide) only [upd_ne, upd_same]
  have hRh : Regs env sh.regs.regs e :=
    ⟨by rw [q4 _ (by decide) (by decide) (by decide)]; exact hRg.r19,
      by rw [q4 _ (by decide) (by decide) (by decide)]; exact hRg.r20,
      by rw [q4 _ (by decide) (by decide) (by decide)]; exact hRg.r21⟩
  have hkh : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → sh.regs.regs j = s0.regs.regs j := by
    intro j j1 j2
    have n22 : j ≠ 22#5 := by intro h; subst h; simp at j1
    rw [q4 j (by omega) j2 n22]; exact hkg j j1 j2
  have hvh : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sh.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [hret2.vkept j j1 j2]; exact hvg j j1 j2
  have hu' : sh.mem ⊨ ((if sh.readReg32 .x0 = 0#32 then env.T.tsd k (addr env.pl tldSym) p
      else env.T.tsd k (addr env.pl tldSym) 0#64) ∗ memRegion (A - 4096#64) 4096) ∗
      ((env.pl.ρ keySym ↦₃₂ k) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
      (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ Libc.AllocLog.blockWith env.A p (List.replicate 40 0#8) ∗
      Libc.errnoAny env.ea ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗ R ∗ memRegion (A - 4128#64) 32 ∗
      tlD env .none ∗ tlL env ∗
      errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) := hu
  have hLsh : Libc.AllocLog.LogsNet s0 sh [(e, errStateSize)] ((p, 40) :: [(e, errStateSize)]) :=
    logsNet_of_trace htrh hL1
  have ew : (sh.regs.regs 0#5).truncate 32 = sh.readReg32 .x0 := rfl
  refine Reach.mk q1 (c_11656 hP q6) ?_
  rw [ex_cbz32 _ (by decide), ew]
  by_cases hz2 : sh.readReg32 .x0 = 0#32
  · rw [if_pos hz2, show env.pl.base + BitVec.ofNat 64 11656 + 0xffffffffffffffac#64 =
      env.pl.base + BitVec.ofNat 64 11572 by bv_omega]
    rw [if_pos hz2] at hu'
    have h2 := hmerge _ (env.T.tsd k (addr env.pl tldSym) p ∗ (env.pl.ρ keySym ↦₃₂ k) ∗
      env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
      Libc.AllocLog.blockWith env.A p (List.replicate 40 0#8) ∗ Libc.errnoAny env.ea ∗
      env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      R ∗ tlD env .none ∗ tlL env ∗ errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl)
      (Satisfies.of_eq hu' (by ac_rfl))
    have ez : zeros arraySize = List.replicate 40 0#8 := by decide
    refine set_lock hE s0 R .none e A c hal esp k p hz hwe (Or.inl rfl) sh _ _ sh.mem _ q1 q6 hRh q22 hkh hvh
      hLsh ?_
    rw [htrh]
    refine Satisfies.of_eq h2 ?_
    simp only [tlP, tlB, TlBlocks.arrayAddr, ez]
    unfold Base
    show _ = _
    ac_rfl
  · rw [if_neg hz2, pc4]
    rw [if_neg hz2] at hu'
    have hrel : env.reliable = false := by
      cases h : env.reliable with
      | false => rfl
      | true => exact absurd (hok2 h) hz2
    -- mov x0, x22 ; bl free
    refine Reach.mk q1 (c_11660 hP q6) ?_
    rw [ex_mov _ _ (by decide) (by decide), q22, pc4]
    have h2 : sh.mem ⊨ Libc.AllocLog.blockWith env.A p (List.replicate 40 0#8) ∗
        (env.T.tsd k (addr env.pl tldSym) 0#64 ∗ memRegion (A - 4096#64) 4096 ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ Libc.errnoAny env.ea ∗
        env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗ R ∗
        memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗ errState env.A e ∗
        Saved A s0.regs.regs c ∗ Lent env.pl) := Satisfies.of_eq hu' (by ac_rfl)
    unfold Libc.AllocLog.blockWith at h2
    rw [sepConj_assoc, sat_pure_sep] at h2
    obtain ⟨_, h2⟩ := h2
    replace h2 := sat_sep_mono h2 (within_elim _)
    have hF3 : sh.mem ⊨ (env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
        (env.A.live p (List.replicate 40 0#8).length ∗ (p ↦ₛ List.replicate 40 0#8))) ∗
        memRegion (A - 4096#64) 4096 ∗ (env.T.tsd k (addr env.pl tldSym) 0#64 ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ Libc.errnoAny env.ea ∗ R ∗
        memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗ errState env.A e ∗
        Saved A s0.regs.regs c ∗ Lent env.pl) := Satisfies.of_eq h2 (by ac_rfl)
    refine Reach.mk q1 (c_11664 hP q6) ?_
    rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
    refine hook_entry (linkOk hE) extern_free (Libc.AllocLog.freeSpec env.A) (p, List.replicate 40 0#8, sh.trace)
      (free_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (env.T.tsd k (addr env.pl tldSym) 0#64 ∗ (env.pl.ρ keySym ↦₃₂ k) ∗
        env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        Libc.errnoAny env.ea ∗ R ∗ memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗
        errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) q1 hal q6 ?_
      fun sj hret3 hf => ?_
    · show sh.mem ⊨ (⌜_ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog sh.trace) ∗ (if p = 0#64 then emp else
        env.A.live p (List.replicate 40 0#8).length ∗ (p ↦ₛ List.replicate 40 0#8))) ∗
        stackAt A externStack) ∗ _
      rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
        sat_pure_sep, if_neg hz]
      refine ⟨⟨by simp [Reg.x0, mkS_readGpr, upd_apply], rfl⟩, ?_⟩
      rw [htrh]
      exact Satisfies.of_eq hF3 (by ac_rfl)
    have w1 := hret3.running
    have w6 := hret3.code
    have w2 : sj.pc = env.pl.base + BitVec.ofNat 64 11668 := by
      rw [hret3.pc]; simp
    have w3 := hret3.sp
    rw [← mkS_self sj, w2, w3]
    have w4 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → sj.regs.regs j = sh.regs.regs j := by
      intro j j1 j2
      have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
      have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
      rw [hret3.kept j (by omega) (by omega)]
      simp only [upd_ne _ _ n30, upd_ne _ _ n0]
    have hRj : Regs env sj.regs.regs e :=
      ⟨by rw [w4 _ (by decide) (by decide)]; exact hRh.r19,
        by rw [w4 _ (by decide) (by decide)]; exact hRh.r20,
        by rw [w4 _ (by decide) (by decide)]; exact hRh.r21⟩
    have hf0 : sj.mem ⊨ ((⌜sj.trace = sh.trace ++ [(Libc.AllocLog.AllocEv.free p (List.replicate 40 0#8)).toTrace]⌝ ∗
        env.A.pool (Libc.AllocLog.allocLog sh.trace ++ [Libc.AllocLog.AllocEv.free p (List.replicate 40 0#8)])) ∗
        memRegion (A - 4096#64) 4096) ∗
        (env.T.tsd k (addr env.pl tldSym) 0#64 ∗ (env.pl.ρ keySym ↦₃₂ k) ∗
        env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        Libc.errnoAny env.ea ∗ R ∗ memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗
        errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) := by
      have hf00 : sj.mem ⊨ ((if p = 0#64 then ⌜sj.trace = sh.trace⌝ ∗ env.A.pool (Libc.AllocLog.allocLog sh.trace)
          else ⌜sj.trace = sh.trace ++ [(Libc.AllocLog.AllocEv.free p (List.replicate 40 0#8)).toTrace]⌝ ∗
            env.A.pool (Libc.AllocLog.allocLog sh.trace ++ [Libc.AllocLog.AllocEv.free p (List.replicate 40 0#8)])) ∗
          memRegion (A - 4096#64) 4096) ∗
          (env.T.tsd k (addr env.pl tldSym) 0#64 ∗ (env.pl.ρ keySym ↦₃₂ k) ∗
          env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
          Libc.errnoAny env.ea ∗ R ∗ memRegion (A - 4128#64) 32 ∗ tlD env .none ∗ tlL env ∗
          errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl) := hf
      rw [if_neg hz] at hf00
      exact hf00
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hf0
    obtain ⟨htrj, hf'⟩ := hf0
    have hlogj : Libc.AllocLog.allocLog sj.trace = Libc.AllocLog.allocLog sg.trace ++
        [Libc.AllocLog.AllocEv.free p (List.replicate 40 0#8)] := by
      rw [htrj, htrh]; exact allocLog_snoc _ _ (by intro p' n h; cases h)
    have h5 := hmerge _ (env.A.pool (Libc.AllocLog.allocLog sj.trace) ∗ env.T.tsd k (addr env.pl tldSym) 0#64 ∗
      (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
      (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ Libc.errnoAny env.ea ∗ R ∗ tlD env .none ∗ tlL env ∗
      errState env.A e ∗ Saved A s0.regs.regs c ∗ Lent env.pl)
      (by rw [hlogj]; rw [htrh] at hf'; exact Satisfies.of_eq hf' (by ac_rfl))
    have hL2 : Libc.AllocLog.LogsNet sh sj ((p, 40) :: [(e, errStateSize)]) [(e, errStateSize)] := by
      have := logsNet_free_cons [(e, errStateSize)] hnd1 p (List.replicate 40 0#8) hsz
        htrj
      simpa only [List.length_replicate] using this
    have hLN : Libc.AllocLog.LogsNet s0 sj (TlBlocks.none.blocks ++ [(e, errStateSize)])
        (TlBlocks.none.blocks ++ [(e, errStateSize)]) := logsNet_trans hLsh hL2
    refine set_fail hE s0 R .none .none e A c hal esp trivial rfl (Or.inl hrel)
      (by simp [TlBlocks.blocks, Libc.AllocLog.Blocks.sizeAt]) (by simp [TlBlocks.blocks]) sj _ _ sj.mem _
      w1 w6 hRj ?_ ?_ hLN ?_
    · intro j j1 j2
      rw [w4 j (by omega) j2]; exact hkh j j1 j2
    · intro j j1 j2; rw [hret3.vkept j j1 j2]; exact hvh j j1 j2
    have h6 : sj.mem ⊨ tlD env .none ∗ tlL env ∗ tlP env .none (.key k) ∗
        (errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog sj.trace) ∗ Libc.errnoAny env.ea ∗
          Base env A s0.regs.regs c R) := by
      refine Satisfies.of_eq h5 ?_
      rw [tlP_key0]
      unfold Base
      ac_rfl
    exact Satisfies.of_eq (tlState_fold (ph := .key k) (by simp) h6) (by ac_rfl)

end AeadNoLeaksTl
end

section
/-! `CRYPTO_get_thread_local` and `CRYPTO_set_thread_local`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

/-- What the thread-local layer and a separate error state say about the library's blocks: no array at
`NULL`, and the array is not the error state. -/
theorem tlState_facts {env : LibEnv} {o : TlBlocks} {e : BitVec 64} {m : Memory} {F : SepProp}
    (h : m ⊨ tlState env o ∗ errState env.A e ∗ F) :
    (o.arrayAddr = 0#64 → o = .none) ∧ (∀ a, o = .array a → a ≠ e) := by
  obtain ⟨ph, h1⟩ := tlState_unfold (F := errState env.A e ∗ F) h
  cases ph with
  | fresh =>
    have h2 : m ⊨ ⌜o = TlBlocks.none⌝ ∗ _ := Satisfies.of_eq (Q := ⌜o = TlBlocks.none⌝ ∗ (tlD env o ∗ tlL env ∗
      ((env.pl.ρ onceSym ↦ₛ zeros 4) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4 ∗
        env.T.keyFree) ∗ errState env.A e ∗ F)) h1 (by simp only [tlP]; ac_rfl)
    have ho := (sat_pure_sep.mp h2).1
    subst ho
    exact ⟨fun _ => rfl, fun a h => by cases h⟩
  | noKey =>
    have h2 : m ⊨ ⌜env.reliable = false ∧ o = TlBlocks.none⌝ ∗ (tlD env o ∗ tlL env ∗
      (env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4 ∗
        env.T.keyFree) ∗ errState env.A e ∗ F) := Satisfies.of_eq h1 (by simp only [tlP]; ac_rfl)
    have ho := (sat_pure_sep.mp h2).1.2
    subst ho
    exact ⟨fun _ => rfl, fun a h => by cases h⟩
  | key k =>
    cases o with
    | none => exact ⟨fun _ => rfl, fun a h => by cases h⟩
    | array a =>
      have h2 : m ⊨ Libc.AllocLog.blockWith env.A a (zeros arraySize) ∗ errState env.A e ∗
          (tlD env (.array a) ∗ tlL env ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
            (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) a ∗ F) :=
        Satisfies.of_eq h1 (by simp only [tlP, tlB, TlBlocks.arrayAddr]; ac_rfl)
      have hne : a ≠ e := block_ne_err (z := zeros arraySize) (by decide) h2
      have h3 := sat_blockWith_cells (F := errState env.A e ∗ _) h2
      have hnz : a ≠ 0#64 := by
        unfold Libc.AllocLog.blockWith at h2
        rw [sepConj_assoc, sat_pure_sep] at h2
        exact h2.1.1
      exact ⟨fun h => absurd h hnz, fun a' h => by cases h; exact hne⟩
    | both a e' =>
      have h2 : m ⊨ Libc.AllocLog.blockWith env.A a (leN 8 e'.toNat ++ zeros 32) ∗ _ :=
        Satisfies.of_eq (Q := Libc.AllocLog.blockWith env.A a (leN 8 e'.toNat ++ zeros 32) ∗
          (tlD env (.both a e') ∗ tlL env ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
            (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) a ∗ errState env.A e' ∗ errState env.A e ∗ F))
          h1 (by simp only [tlP, tlB, TlBlocks.arrayAddr]; ac_rfl)
      have hnz : a ≠ 0#64 := by
        unfold Libc.AllocLog.blockWith at h2
        rw [sepConj_assoc, sat_pure_sep] at h2
        exact h2.1.1
      exact ⟨fun h => absurd h hnz, fun a' h => by cases h⟩

theorem setTl_dev : internalOkAll setTlSym (setTlSpec (fr "CRYPTO_set_thread_local")) := by
  refine internalOkAll_of 11484 (by decide +kernel) (by decide +kernel) (codeOkAll_of' ?_)
  rintro cpu env ex ⟨o, e⟩ R s0 ⟨hE, hpc, hrun, hpre, hal, hCL⟩
  have hP := placeable hE
  have hL := linkOk hE
  refine Reach.congr (mkS_self s0) ?_
  rw [hpc, fr_set] at *
  obtain ⟨sp, esp⟩ : ∃ sp, sp = s0.sp := ⟨_, rfl⟩
  rw [← esp] at hal ⊢
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0]
  replace hpre : s0.mem ⊨ (⌜s0.readReg32 .x0 = 0#32 ∧ s0.readReg64 .x1 = e ∧
        s0.readReg64 .x2 = addr env.pl errFreeSym ∧ o.hasState = false⌝ ∗ tlState env o ∗ errState env.A e ∗
        env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ memRegion (sp - 4192#64) 4192) ∗ Lent env.pl ∗ R := by
    rw [esp]; exact hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hw0, hx1, hx2, hhs⟩, hpre⟩ := hpre
  have hpre1 := hpre
  have hw0' : (r0 0#5).truncate 32 = 0#32 := by
    rw [er0]; simpa [State.readReg32, Reg.x0, readGpr_eq] using hw0
  have h1x : r0 1#5 = e := by
    rw [er0]; simpa [Reg.x1, readGpr_eq] using hx1
  have h2x : r0 2#5 = env.pl.base + BitVec.ofNat 64 5528 := by
    rw [← addr_errFree, er0]; simpa [Reg.x2, readGpr_eq] using hx2
  have h1 : s0.mem ⊨ memRegion (sp - 4192#64) (4128 + 64) ∗
      (tlState env o ∗ errState env.A e ∗
        env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hpre (by ac_rfl)
  have h2 := sat_split (n := 4128) (k := 64) (by omega) h1
  obtain ⟨A, eA⟩ : ∃ A, A = sp + 0xffffffffffffffc0#64 := ⟨_, rfl⟩
  have eA1 : sp - 4192#64 + BitVec.ofNat 64 4128 = A := by rw [eA]; bv_omega
  have eA2 : sp - 4192#64 = A - 4128#64 := by rw [eA]; bv_omega
  rw [eA1, eA2] at h2
  have hAal : A &&& 15#64 = 0#64 := by rw [al16_iff] at hal ⊢; bv_omega
  have esA : s0.sp = A + 64#64 := by rw [eA, ← esp]; bv_omega
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (memRegion (A - 4128#64) 4128 ∗
      tlState env o ∗ errState env.A e ∗
      env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗ R) := ⟨_, rfl⟩
  have h3 : s0.mem ⊨ memRegion A (16 + 48) ∗ G := by
    rw [eG]; exact Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_split (n := 16) (k := 48) (by omega) h3
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at h4
  obtain ⟨c0, c1, h5⟩ := sat_cells2 h4
  have h6 : s0.mem ⊨ memRegion (A + 16#64) (16 + 32) ∗ ((A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) :=
    Satisfies.of_eq h5 (by ac_rfl)
  have h7 := sat_split (n := 16) (k := 32) (by omega) h6
  rw [show A + 16#64 + BitVec.ofNat 64 16 = A + 32#64 by bv_omega] at h7
  obtain ⟨c2, c3, h8⟩ := sat_cells2 h7
  have h9 : s0.mem ⊨ memRegion (A + 32#64) (16 + 16) ∗ (((A + 16#64) ↦₆₄ c2) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ (A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) :=
    Satisfies.of_eq h8 (by ac_rfl)
  have h10 := sat_split (n := 16) (k := 16) (by omega) h9
  rw [show A + 32#64 + BitVec.ofNat 64 16 = A + 48#64 by bv_omega] at h10
  obtain ⟨c4, c5, h11⟩ := sat_cells2 h10
  have h12 : s0.mem ⊨ memRegion (A + 48#64) 16 ∗ (((A + 32#64) ↦₆₄ c4) ∗
      ((A + 32#64 + 8#64) ↦₆₄ c5) ∗ ((A + 16#64) ↦₆₄ c2) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
      (A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) := Satisfies.of_eq h11 (by ac_rfl)
  obtain ⟨c6, c7, h13⟩ := sat_cells2 h12
  have e24 : A + 16#64 + 8#64 = A + 24#64 := by bv_omega
  have e40 : A + 32#64 + 8#64 = A + 40#64 := by bv_omega
  have e56 : A + 48#64 + 8#64 = A + 56#64 := by bv_omega
  rw [e24, e40, e56] at h13
  -- the stores
  have s29 : s0.mem ⊨ (A ↦₆₄ c0) ∗ (((A + 8#64) ↦₆₄ c1) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗ ((A + 40#64) ↦₆₄ c5) ∗
      ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq h13 (by ac_rfl)
  have s30 : s0.mem ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ c0) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗ ((A + 40#64) ↦₆₄ c5) ∗
      ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq h13 (by ac_rfl)
  have w29 := sat64_write s29 (r0 29#5)
  have w30a : s0.mem.write64 A (r0 29#5) ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗
      ((A + 40#64) ↦₆₄ c5) ∗ ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) :=
    Satisfies.of_eq w29 (by ac_rfl)
  have w30 := sat64_write w30a (r0 30#5)
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = (s0.mem.write64 A (r0 29#5)).write64 (A + 8#64) (r0 30#5) :=
    ⟨_, rfl⟩
  rw [← em1] at w30
  have s22 : m1 ⊨ ((A + 32#64) ↦₆₄ c4) ∗ (((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ ((A + 40#64) ↦₆₄ c5) ∗
      ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq w30 (by ac_rfl)
  have s21 : m1 ⊨ ((A + 40#64) ↦₆₄ c5) ∗ (((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗
      ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq w30 (by ac_rfl)
  have w22 := sat64_write s22 (r0 22#5)
  have w21a : m1.write64 (A + 32#64) (r0 22#5) ⊨ ((A + 40#64) ↦₆₄ c5) ∗
      (((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ ((A + 48#64) ↦₆₄ c6) ∗
      ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq w22 (by ac_rfl)
  have w21 := sat64_write w21a (r0 21#5)
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = (m1.write64 (A + 32#64) (r0 22#5)).write64 (A + 40#64) (r0 21#5) :=
    ⟨_, rfl⟩
  rw [← em2] at w21
  have s20 : m2 ⊨ ((A + 48#64) ↦₆₄ c6) ∗ (((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq w21 (by ac_rfl)
  have s19 : m2 ⊨ ((A + 56#64) ↦₆₄ c7) ∗ (((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 48#64) ↦₆₄ c6) ∗ G) := Satisfies.of_eq w21 (by ac_rfl)
  have w20 := sat64_write s20 (r0 20#5)
  have w19a : m2.write64 (A + 48#64) (r0 20#5) ⊨ ((A + 56#64) ↦₆₄ c7) ∗
      (((A + 48#64) ↦₆₄ r0 20#5) ∗ ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w20 (by ac_rfl)
  have w19 := sat64_write w19a (r0 19#5)
  obtain ⟨m3, em3⟩ : ∃ m3, m3 = (m2.write64 (A + 48#64) (r0 20#5)).write64 (A + 56#64) (r0 19#5) :=
    ⟨_, rfl⟩
  rw [← em3] at w19
  have s23 : m3 ⊨ ((A + 16#64) ↦₆₄ c2) ∗ (((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗
      ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      (A ↦₆₄ r0 29#5) ∗ ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w19 (by ac_rfl)
  have w23 := sat64_write s23 (r0 23#5)
  -- stp x29, x30, [sp, #-64]!
  refine Reach.mkC hrun hCL (c_11484 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal
    (by rw [← eA]; exact (sat64_read s29).2.2) (by rw [← eA]; exact (sat64_read s30).2.2)] at hCL1 ⊢
  rw [mkS_mem] at hCL1
  rw [← eA] at hCL1
  rw [← em1] at hCL1
  rw [← eA, ← em1, pc4]
  -- stp x22, x21, [sp, #32]
  refine Reach.mkC hrun hCL1 (c_11488 hP hCL1) fun hCL2 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hAal (sat64_read s22).2.2
    (by rw [e40]; exact (sat64_read s21).2.2), e40] at hCL2 ⊢
  rw [mkS_mem, ← em2] at hCL2
  rw [← em2, pc4]
  refine Reach.mk hrun (c_11492 hP hCL2) ?_
  rw [ex_mov32 _ _ (by decide) (by decide), pc4, hw0']
  refine a_11496 hP hrun hCL2 ?_
  refine Reach.mkC hrun hCL2 (c_11504 hP hCL2) fun hCL3 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hAal (sat64_read s20).2.2
    (by rw [e56]; exact (sat64_read s19).2.2), e56] at hCL3 ⊢
  rw [mkS_mem] at hCL3
  simp (disch := decide) only [upd_ne] at hCL3 ⊢
  rw [← em3] at hCL3
  rw [← em3, pc4]
  refine Reach.mk hrun (c_11508 hP hCL3) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne]
  rw [h1x]
  refine a_11512 hP hrun hCL3 ?_
  refine Reach.mkC hrun hCL3 (c_11520 hP hCL3) fun hCL4 => ?_
  rw [ex_str64_sp _ (by decide) _ hAal (sat64_read s23).2.2] at hCL4 ⊢
  rw [mkS_mem] at hCL4
  simp (disch := decide) only [upd_ne] at hCL4 ⊢
  obtain ⟨m4, em4⟩ : ∃ m4, m4 = m3.write64 (A + 16#64) (r0 23#5) := ⟨_, rfl⟩
  rw [← em4] at hCL4 w23 ⊢
  rw [pc4]
  refine Reach.mk hrun (c_11524 hP hCL4) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  refine Reach.mk hrun (c_11528 hP hCL4) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne]
  rw [h2x]
  -- bl pthread_once
  have hF : m4 ⊨ tlState env o ∗ memRegion (A - 4096#64) 4096 ∗
      (memRegion (A - 4128#64) 32 ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗
        Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) := by
    have a1 : m4 ⊨ memRegion (A - 4128#64) (32 + 4096) ∗
        (tlState env o ∗ errState env.A e ∗
        env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) := by
      refine Satisfies.of_eq w23 ?_
      rw [eG]; unfold Saved; ac_rfl
    have a2 := sat_split (n := 32) (k := 4096) (by omega) a1
    rw [show A - 4128#64 + BitVec.ofNat 64 32 = A - 4096#64 by bv_omega] at a2
    exact Satisfies.of_eq a2 (by ac_rfl)
  refine once_call hE o hrun (c_11532 hP hCL4) hAal hCL4 (by simp [onceSym, upd_apply])
    (by simp [upd_apply]) hF fun sf r1 r2 r3 r4 r5 r6 r7 rt ph hph hq0 => ?_
  have hq : sf.mem ⊨ tlP env o ph ∗ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4128#64) 32 ∗
      tlD env o ∗ tlL env ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗
      Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R := Satisfies.of_eq hq0 (by ac_rfl)
  rw [← mkS_self sf, r2, r3, pc4]
  obtain ⟨rf, erf⟩ : ∃ rf, rf = sf.regs.regs := ⟨_, rfl⟩
  rw [← erf]
  have f19 : rf 19#5 = e := by
    rw [erf, r4 _ (by decide) (by decide)]; simp (disch := decide) only [upd_ne, upd_same]
  have f20 : rf 20#5 = env.pl.base + BitVec.ofNat 64 5528 := by
    rw [erf, r4 _ (by decide) (by decide)]; simp (disch := decide) only [upd_ne, upd_same]
  have f21 : rf 21#5 = 0#64 := by
    rw [erf, r4 _ (by decide) (by decide)]; simp (disch := decide) only [upd_ne, upd_same]
    rfl
  have fk : ∀ k : BitVec 5, 24 ≤ k.toNat → k.toNat < 29 → rf k = r0 k := by
    intro k k1 k2
    have n0 : k ≠ 0#5 := by intro h; subst h; simp at k1
    have n1 : k ≠ 1#5 := by intro h; subst h; simp at k1
    have n19 : k ≠ 19#5 := by intro h; subst h; simp at k1
    have n20 : k ≠ 20#5 := by intro h; subst h; simp at k1
    have n21 : k ≠ 21#5 := by intro h; subst h; simp at k1
    have n29 : k ≠ 29#5 := by intro h; subst h; simp at k2
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at k2
    rw [erf, r4 k (by omega) (by omega)]
    simp only [upd_ne _ _ n0, upd_ne _ _ n1, upd_ne _ _ n19, upd_ne _ _ n20, upd_ne _ _ n21,
      upd_ne _ _ n29, upd_ne _ _ n30]
  have fv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64 := fun k k1 k2 => r5 k k1 k2
  have h0 : (rf 0#5).truncate 32 = 0#32 := by
    rw [erf]; simpa [State.readReg32, Reg.x0, readGpr_eq] using r7
  refine Reach.mk r1 (c_11536 hP r6) ?_
  rw [ex_cbnz32 _ (by decide), h0, if_pos rfl, pc4]
  have hmerge : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4096#64) 4096 ∗
      memRegion (A - 4128#64) 32 ∗ F) → mm ⊨ memRegion (A - 4128#64) 4128 ∗ F := by
    intro mm F h
    have h' : mm ⊨ memRegion (A - 4128#64) 32 ∗ memRegion (A - 4096#64) 4096 ∗ F :=
      Satisfies.of_eq h (by ac_rfl)
    exact sat_merge (n := 32) (k := 4096) (by bv_omega) (by omega) (by omega) h'
  have hkc : "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]" = keyCreatedSym := rfl
  have hky : "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]" = keySym := rfl
  refine Reach.mk r1 (c_11540 hP r6) ?_
  rw [ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, pc4]
  simp only [Nat.reduceAdd]
  rw [adrp_val]
  have hfacts := tlState_facts (m := s0.mem) (F := env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (sp - 4192#64) 4192 ∗ Lent env.pl ∗ R) (e := e)
    (Satisfies.of_eq hpre1 (by ac_rfl))
  cases ph with
  | fresh => exact (hph rfl).elim
  | noKey =>
    have gkc : sf.mem ⊨ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ (⌜env.reliable = false ∧ o = TlBlocks.none⌝ ∗
        env.T.onceDone (env.pl.ρ onceSym) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree ∗ memRegion (A - 4096#64) 4096 ∗
        memRegion (A - 4128#64) 32 ∗ tlD env o ∗ tlL env ∗ errState env.A e ∗
        env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗
        Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq hq (by simp only [tlP]; ac_rfl)
    have hrel := (pure_of gkc).1
    have ho : o = TlBlocks.none := (pure_of gkc).2
    refine Reach.mk r1 (c_11544 hP r6) ?_
    rw [hkc, ex_ldr32_gpr _ _ (by decide) (by decide) _
      (by rw [upd_same, pageOf_add_lo]; exact (sat32_read gkc).2.1), upd_same, pageOf_add_lo,
      (sat32_read gkc).1, upd_upd, pc4]
    refine Reach.mk r1 (c_11548 hP r6) ?_
    rw [ex_cbz32 _ (by decide), upd_same, if_pos (by rfl)]
    rw [show env.pl.base + BitVec.ofNat 64 (11532 + 4 + 4 + 4 + 4) + 0x78#64 =
      env.pl.base + BitVec.ofNat 64 11668 from pc_add _ _ 120]
    subst ho
    have h2' := hmerge _ (tlP env .none .noKey ∗ tlD env .none ∗ tlL env ∗ errState env.A e ∗
      env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R)
      (Satisfies.of_eq hq (by ac_rfl))
    refine set_fail hE s0 R .none .none e A c3 hAal esA trivial rfl (Or.inl hrel)
      (by simp [TlBlocks.blocks, Libc.AllocLog.Blocks.sizeAt]) (by simp [TlBlocks.blocks]) sf _ _ sf.mem _ r1 r6
      ?_ ?_ fv (logsNet_nil _ (by simp [TlBlocks.blocks]) rt) ?_
    · exact ⟨by rw [upd_ne _ _ (by decide)]; exact f19, by rw [upd_ne _ _ (by decide)]; exact f20,
        by rw [upd_ne _ _ (by decide)]; exact f21⟩
    · intro k k1 k2
      have n8 : k ≠ 8#5 := by intro h; subst h; simp at k1
      rw [upd_ne _ _ n8, ← er0]; exact fk k k1 k2
    have h3' : sf.mem ⊨ tlD env .none ∗ tlL env ∗ tlP env .none .noKey ∗
        (errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog sf.trace) ∗ Libc.errnoAny env.ea ∗
          Base env A s0.regs.regs c3 R) := by
      rw [rt, ← er0]; unfold Base
      exact Satisfies.of_eq h2' (by ac_rfl)
    exact Satisfies.of_eq (tlState_fold (ph := .noKey) (by simp) h3') (by ac_rfl)
  | key k =>
    have gkc : sf.mem ⊨ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ (env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ tlB env o ∗
        memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4128#64) 32 ∗ tlD env o ∗ tlL env ∗
        errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗
        Saved A r0 c3 ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq hq (by simp only [tlP]; ac_rfl)
    have gky : sf.mem ⊨ (env.pl.ρ keySym ↦₃₂ k) ∗ (env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ tlB env o ∗
        memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4128#64) 32 ∗ tlD env o ∗ tlL env ∗
        errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗
        Saved A r0 c3 ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq hq (by simp only [tlP]; ac_rfl)
    refine Reach.mk r1 (c_11544 hP r6) ?_
    rw [hkc, ex_ldr32_gpr _ _ (by decide) (by decide) _
      (by rw [upd_same, pageOf_add_lo]; exact (sat32_read gkc).2.1), upd_same, pageOf_add_lo,
      (sat32_read gkc).1, upd_upd, pc4]
    refine Reach.mk r1 (c_11548 hP r6) ?_
    rw [ex_cbz32 _ (by decide), upd_same, if_neg (by decide), pc4]
    refine Reach.mk r1 (c_11552 hP r6) ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, pc4]
    simp only [Nat.reduceAdd]
    rw [adrp_val]
    refine Reach.mk r1 (c_11556 hP r6) ?_
    rw [hky, ex_ldr32_gpr _ _ (by decide) (by decide) _
      (by rw [upd_same, pageOf_add_lo]; exact (sat32_read gky).2.1), upd_same, pageOf_add_lo,
      (sat32_read gky).1, pc4]
    -- bl pthread_getspecific
    have hpre : sf.mem ⊨ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ memRegion (A - 4096#64) 4096 ∗
        ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ tlB env o ∗
        memRegion (A - 4128#64) 32 ∗ tlD env o ∗ tlL env ∗
        errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq gky (by ac_rfl)
    refine Reach.mk r1 (c_11560 hP r6) ?_
    rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
    refine hook_entry hL extern_getspecific (Libc.getSpecificSpec env.T.toPthread).keepsTrace
      (k, addr env.pl tldSym, o.arrayAddr)
      (getSpecific_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keySym ↦₃₂ k) ∗ tlB env o ∗
        memRegion (A - 4128#64) 32 ∗ tlD env o ∗ tlL env ∗
        errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R)
      r1 hAal r6 ?_ fun sg hret hpost => ?_
    · show sf.mem ⊨ (⌜_⌝ ∗ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ stackAt A externStack) ∗ _
      rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
        sat_pure_sep]
      exact ⟨by simp [Reg.x0, State.readReg32, upd_apply], Satisfies.of_eq hpre (by ac_rfl)⟩
    have hpost0 : sg.mem ⊨ (⌜sg.trace = sf.trace⌝ ∗ (((⌜sg.readReg64 .x0 = o.arrayAddr⌝ ∗
        env.T.tsd k (addr env.pl tldSym) o.arrayAddr)) ∗
        memRegion (A - 4096#64) 4096)) ∗ ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keySym ↦₃₂ k) ∗ tlB env o ∗
        memRegion (A - 4128#64) 32 ∗ tlD env o ∗ tlL env ∗
        errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) :=
      hpost
    rw [sepConj_assoc, sat_pure_sep] at hpost0
    obtain ⟨htrg, hpost'⟩ := hpost0
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost'
    obtain ⟨hx0, hpost'⟩ := hpost'
    have htrs : sg.trace = s0.trace := htrg.trans rt
    have hCLg := hret.code
    have gpc : sg.pc = env.pl.base + BitVec.ofNat 64 11564 := by
      rw [hret.pc]; simp
    rw [← mkS_self sg, gpc, hret.sp]
    obtain ⟨rg, erg⟩ : ∃ rg, rg = sg.regs.regs := ⟨_, rfl⟩
    rw [← erg]
    have g0 : rg 0#5 = o.arrayAddr := by
      rw [erg]; simpa [Reg.x0, readGpr_eq] using hx0
    have gkept : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → j ≠ 23#5 → rg j = rf j := by
      intro j j1 j2 j3
      have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
      have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
      have n8 : j ≠ 8#5 := by intro h; subst h; simp at j1
      rw [erg, hret.kept j (by omega) (by omega)]
      simp only [upd_ne _ _ n30, upd_ne _ _ n0, upd_ne _ _ n8, upd_ne _ _ j3]
    have g23 : rg 23#5 = pageOf (env.pl.ρ keySym) := by
      rw [erg, hret.kept _ (by decide) (by decide)]
      simp (disch := decide) only [upd_ne, upd_same]
    have gv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
        (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
      intro j j1 j2; rw [hret.vkept j j1 j2]; exact fv j j1 j2
    refine Reach.mk hret.running (c_11564 hP hCLg) ?_
    rw [ex_mov _ _ (by decide) (by decide), g0, pc4]
    refine Reach.mk hret.running (c_11568 hP hCLg) ?_
    rw [ex_cbz _ (by decide), upd_ne _ _ (by decide), g0]
    have hR : Regs env (upd rg 22#5 o.arrayAddr) e :=
      ⟨by rw [upd_ne _ _ (by decide), gkept _ (by decide) (by decide) (by decide)]; exact f19,
        by rw [upd_ne _ _ (by decide), gkept _ (by decide) (by decide) (by decide)]; exact f20,
        by rw [upd_ne _ _ (by decide), gkept _ (by decide) (by decide) (by decide)]; exact f21⟩
    have hK : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → upd rg 22#5 o.arrayAddr j = s0.regs.regs j := by
      intro j j1 j2
      have n22 : j ≠ 22#5 := by intro h; subst h; simp at j1
      have n23 : j ≠ 23#5 := by intro h; subst h; simp at j1
      rw [upd_ne _ _ n22, gkept j (by omega) j2 n23, ← er0]; exact fk j j1 j2
    have hm' := hmerge _ ((env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗
        env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keySym ↦₃₂ k) ∗ tlB env o ∗
        tlD env o ∗ tlL env ∗ errState env.A e ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗
        Saved A r0 c3 ∗ Lent env.pl ∗ R) (Satisfies.of_eq hpost' (by ac_rfl))
    by_cases hw : o.arrayAddr = 0#64
    · have ho : o = TlBlocks.none := hfacts.1 hw
      subst ho
      rw [if_pos hw]
      rw [show env.pl.base + BitVec.ofNat 64 (11564 + 4) + 0x38#64 =
        env.pl.base + BitVec.ofNat 64 11624 from pc_add _ _ 56]
      have hm'' : sg.mem ⊨ tlD env .none ∗ tlL env ∗ tlP env .none (.key k) ∗ errState env.A e ∗
          env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗ Libc.errnoAny env.ea ∗ Base env A s0.regs.regs c3 R := by
        rw [htrs]
        simp only [tlB, TlBlocks.arrayAddr, sepConj_emp, emp_sepConj] at hm'
        refine Satisfies.of_eq hm' ?_
        rw [← er0]; unfold Base; simp only [tlP, tlB, TlBlocks.arrayAddr, sepConj_emp, emp_sepConj]; ac_rfl
      exact set_alloc hE s0 R e A c3 hAal esA k sg _ _ sg.mem _ hret.running hCLg hR
        (by rw [upd_ne _ _ (by decide)]; exact g23) hK gv htrs hm''
    · have hne : o ≠ TlBlocks.none := fun h => hw (by rw [h]; rfl)
      rw [if_neg hw, pc4]
      rcases o with _ | a | ⟨a, e'⟩
      · exact absurd rfl hne
      · have hm'' : sg.mem ⊨ tlD env (.array a) ∗ tlL env ∗ tlP env (.array a) (.key k) ∗ errState env.A e ∗
            env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗ Libc.errnoAny env.ea ∗ Base env A s0.regs.regs c3 R := by
          rw [htrs]
          refine Satisfies.of_eq hm' ?_
          rw [← er0]; unfold Base; simp only [tlP, tlB, TlBlocks.arrayAddr]; ac_rfl
        exact set_lock hE s0 R (.array a) e A c3 hAal esA k a hw (hfacts.2 a rfl) (Or.inr rfl) sg _ _ sg.mem _
          hret.running hCLg hR (upd_same _ _ _) hK gv (logsNet_nil _ (by simp [TlBlocks.blocks, hfacts.2 a rfl]) htrs) hm''
      · simp [TlBlocks.hasState] at hhs

end AeadNoLeaksTl

end

open AeadNoLeaksBoringssl in
theorem solution :
    internalOkAll ChachaPolyBoringsslV2.getTlSym (getTlSpec (fr "CRYPTO_get_thread_local")) ∧
      internalOkAll ChachaPolyBoringsslV2.setTlSym (setTlSpec (fr "CRYPTO_set_thread_local")) :=
  ⟨AeadNoLeaksTl.getTl_dev, AeadNoLeaksTl.setTl_dev⟩
