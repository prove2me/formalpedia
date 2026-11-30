-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_ossl_gcm_cipher_final
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T09:11:33.125841+00:00
-- url     : https://prove2.me/submissions/64e0721e-8a6a-4e3f-8db7-1a46b8250fc0

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_14.hex_ce.Def_Arm64_Leakage
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Theorems.hex_bf.hex_3d.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_api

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

namespace AesGcmFw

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

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    opensslDebianAesGcmCtLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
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

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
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

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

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

open Arm64 Arm64.Obj AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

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

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmFw
end

section
/-! # Shared lemmas of the provider-function proofs

Stack frames as byte slices, reads of words inside owned bytes, the provider table in the data
object, and the instruction shapes the C code of the provider uses that `AesGcmDebianFw` lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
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

theorem frame32 (sp : BitVec 64) :
    stackFrameAt sp 32 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗ ((sp - 8#64) ↦₆₄ v3) :=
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

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrb (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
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

end AesCtGoal

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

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

theorem ex_tbz' (t : BitVec 5) (ht : t ≠ 31#5) (b : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) b off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD b = false then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD b <;> simp [execInstWithSvc, ht, h]

end exec

/-! ## Relocation pairs, through the words -/

/-! ## The engine of the provider context -/

theorem add_ofNat_eq (ctx : BitVec 64) (a b c : Nat) (h : a + b = c) :
    ctx + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ctx + BitVec.ofNat 64 c := by
  rw [add_add_ofNat, h]

theorem eng_split (ctx : BitVec 64) (eb : List (BitVec 8)) (h : eb.length = 712) :
    ((ctx + 248#64) ↦ₛ eb) =
      ((ctx + 248#64) ↦ₛ eb.take 448) ∗ ((ctx + 696#64) ↦ₛ (eb.drop 448).take 8) ∗
        ((ctx + 704#64) ↦ₛ (eb.drop 456).take 244) ∗ ((ctx + 948#64) ↦ₛ eb.drop 700) := by
  have e1 : ctx + 248#64 + BitVec.ofNat 64 448 = ctx + 696#64 :=
    add_ofNat_eq ctx 248 448 696 rfl
  have e2 : ctx + 696#64 + BitVec.ofNat 64 8 = ctx + 704#64 := add_ofNat_eq ctx 696 8 704 rfl
  have e3 : ctx + 704#64 + BitVec.ofNat 64 244 = ctx + 948#64 := add_ofNat_eq ctx 704 244 948 rfl
  rw [pointsToBytes_split _ eb 448 (by omega), e1,
    pointsToBytes_split _ (eb.drop 448) 8 (by simp; omega), e2, List.drop_drop,
    pointsToBytes_split _ (eb.drop (448 + 8)) 244 (by simp; omega), e3, List.drop_drop]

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

/-- The 8 bytes of `bs` at `off` as the word a load there returns. -/
theorem load64_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat = uAt 8 bs off := by
  obtain ⟨v, hv⟩ := bytes8_word ((bs.drop off).take 8) (by simp; omega)
  rw [read64_word h off v hn (by rw [← hv, unpack64_eq_leBytes]), ← uAt_unpack v]
  apply uAt_congr
  intro k hk
  rw [hv]
  simp only [List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_take, if_pos hk,
    List.getElem?_drop]

/-! ## The provider table in the data object -/

end AesCtGoal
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

namespace AesCtGoal

open Arm64 Leakage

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

/-- `stop₁` and `stop₂` agree on states with equal `pc`, `sp` and status. -/
def StopCompat (stop₁ stop₂ : State → Prop) : Prop :=
  ∀ s₁ s₂ : State, s₁.pc = s₂.pc → s₁.sp = s₂.sp → s₁.status = s₂.status → (stop₁ s₁ ↔ stop₂ s₂)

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

end AesCtGoal
end

section
/-! # Relational contracts: what a caller needs from a callee

`Leakage.ct_subroutine_ok` (the mission's `ctInternalOk` / `ctPublicOk`) cannot be used at a call:
it asks for two entry states that differ only in memory, and it says nothing about the states the
runs return in. The contracts here can be composed. Each is a continuation-passing statement about
two runs (`AesCtGoal.RelOk`): from two call states that agree on `pc`, `sp`, `x30` and the argument
registers, each satisfying the mission's precondition with related public data, the runs are
observationally equivalent provided they are so from any two return states meeting the post.

`Ret c f`: `f` is a return of the call entered at `c` (`pc = c.x30`, `sp` restored, running, code
loaded, `x19`–`x29` as at entry). The post gives each run's memory back with the caller's frame,
and says which public data of the results agree in the two runs. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- Both runs are at the entry of the function at text offset `off`, called alike. -/
structure Entry2 (pl : Placement) (ex : String → Option (State → State)) (off : Nat)
    (c1 c2 : State) : Prop where
  pc1 : c1.pc = pl.base + BitVec.ofNat 64 off
  pc2 : c2.pc = pl.base + BitVec.ofNat 64 off
  run1 : c1.status = .Running
  run2 : c2.status = .Running
  code1 : (P pl ex).CodeLoaded c1.mem
  code2 : (P pl ex).CodeLoaded c2.mem
  sp : c1.sp = c2.sp
  al : (c1.sp &&& 0b1111#64) = 0#64
  lr : c1.regs.regs 30#5 = c2.regs.regs 30#5

/-- The argument registers `x0 … x(n-1)` agree. -/
def ArgsEq (n : Nat) (c1 c2 : State) : Prop :=
  ∀ k : BitVec 5, k.toNat < n → c1.regs.regs k = c2.regs.regs k

/-- `f` is a return of the call entered at `c`. -/
structure Ret (pl : Placement) (ex : String → Option (State → State)) (c f : State) : Prop where
  pc : f.pc = c.regs.regs 30#5
  sp : f.sp = c.sp
  run : f.status = .Running
  code : (P pl ex).CodeLoaded f.mem
  kept : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f.regs.regs k = c.regs.regs k

/-- The relational contract of the function at text offset `off`: `pre` and `Pub` are the mission
statement's, `n` the number of argument registers, `Post x1 x2 c1 c2 F1 F2 f1 f2` what the return
states give, with the caller's frames `F1`, `F2`. -/
def CallCT {α : Type} (pl : Placement) (ex : String → Option (State → State)) (off n : Nat)
    (pre : Placement → α → State → SepProp) (Pub : α → α → Prop)
    (Post : α → α → State → State → SepProp → SepProp → State → State → Prop) : Prop :=
  ∀ stop1 stop2 : State → Prop, StopCompat stop1 stop2 →
  ∀ (c1 c2 : State) (x1 x2 : α) (F1 F2 : SepProp), Entry2 pl ex off c1 c2 → ArgsEq n c1 c2 →
    Pub x1 x2 →
    (c1.mem ⊨ pre pl x1 c1 ∗ lib.dataInit pl ∗ F1) →
    (c2.mem ⊨ pre pl x2 c2 ∗ lib.dataInit pl ∗ F2) →
    (∀ f1 f2, Ret pl ex c1 f1 → Ret pl ex c2 f2 → Post x1 x2 c1 c2 F1 F2 f1 f2 →
      ObsEquiv (P pl ex) arity stop1 stop2 f1 f2) →
    ObsEquiv (P pl ex) arity stop1 stop2 c1 c2

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop1 stop2 : State → Prop}

/-- Both runs execute instruction `i` at the same `pc`, revealing the same values. -/
theorem rstep (hc : StopCompat stop1 stop2) {s1 s2 : State} {pc sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hf1 : (P pl ex).fetchMem m1 pc = some i) (hf2 : (P pl ex).fetchMem m2 pc = some i)
    (hl : leakedValues i (mkS s1 pc r1 sp ps1 m1 v1) = leakedValues i (mkS s2 pc r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop1 stop2
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s1 pc r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s2 pc r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop1 stop2 (mkS s1 pc r1 sp ps1 m1 v1) (mkS s2 pc r2 sp ps2 m2 v2) :=
  oe_exec (i := i) hc rfl rfl h1 h2 hf1 hf2 hl h

/-- `rstep` for an unrelocated instruction of a code slice. -/
theorem rstepS (hc : StopCompat stop1 stop2) {s1 s2 : State} {sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL1 : (P pl ex).CodeLoaded m1)
    (hCL2 : (P pl ex).CodeLoaded m2)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[k]? = some w) (hoff : off = F + 4 * k ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop1 stop2
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) :=
  rstep hc h1 h2 (fetch_slice hP hCL1 S k off hw hoff hr hd)
    (fetch_slice hP hCL2 S k off hw hoff hr hd) hl h

/-- `rstepS` for a store: the continuation also gets the code still loaded in both memories. -/
theorem rstepC (hc : StopCompat stop1 stop2) {s1 s2 : State} {sp : BitVec 64}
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
      ObsEquiv (P pl ex) arity stop1 stop2
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  have f1 := fetch_slice hP hCL1 S k off hw hoff hr hd
  have f2 := fetch_slice hP hCL2 S k off hw hoff hr hd
  refine rstep hc h1 h2 f1 f2 hl (h ?_ ?_)
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s1 _ r1 sp ps1 m1 v1) h1 f1)
      (Steps.refl _)) hCL1
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s2 _ r2 sp ps2 m2 v2) h2 f2)
      (Steps.refl _)) hCL2

end step

end AesCtGoal
end

section
/-! # The relational contracts the provider functions need from their callees

Preconditions and `Pub` relations are those of the mission's statements (bundle
`AesGcmDebianCt_Spec`), unchanged. Each post gives back, per run, what the caller goes on to use,
and states the equalities between the two runs that a later call or branch needs.

The offsets are those of the functions in the library's text block. -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable (pl : Placement) (ex : String → Option (State → State))

/-! ## `aes_v8_set_encrypt_key` (called by `initkey`, with valid arguments) -/

/-! ## `CRYPTO_gcm128_init` -/

/-! ## `CRYPTO_gcm128_setiv` and `_aad` -/

/-! ## `CRYPTO_gcm128_tag` and `_finish` -/

/-! ## `generic_aes_gcm_cipher_update` -/

/-! ## The provider functions proved here and called by `ossl_gcm_one_shot` -/

end AesCtGoal
end

section
/-! # The engine bytes of a provider context: public data in and out of a `gcm128` call -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem ctxPubBytes_length {cb : List (BitVec 8)} (h : cb.length = 448) :
    (ctxPubBytes cb).length = 56 := by
  simp [ctxPubBytes, h]

/-- The round count of the engine's `AES_KEY` is the 4 bytes at 696. -/
theorem roundsOf_eng (eb : List (BitVec 8)) :
    roundsOf ((eb.drop 456).take 244) = uAt 4 ((eb.drop 696).take 4) 0 := by
  unfold roundsOf
  apply uAt_congr
  intro k hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, Nat.zero_add,
    if_pos hk, if_pos (show 240 + k < 244 by omega)]
  rw [show 456 + (240 + k) = 696 + k by omega]

/-- Equal public engine bytes: equal public context bytes, `ctr` pointer bytes and round count. -/
theorem engPub_split {eb1 eb2 : List (BitVec 8)} (h1 : eb1.length = 712) (h2 : eb2.length = 712)
    (h : engPubBytes eb1 = engPubBytes eb2) :
    ctxPubBytes (eb1.take 448) = ctxPubBytes (eb2.take 448) ∧
      (eb1.drop 448).take 8 = (eb2.drop 448).take 8 ∧
      (eb1.drop 696).take 4 = (eb2.drop 696).take 4 ∧
      roundsOf ((eb1.drop 456).take 244) = roundsOf ((eb2.drop 456).take 244) := by
  unfold engPubBytes at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨a, h⟩ := List.append_inj h (by
    rw [ctxPubBytes_length (by simp; omega), ctxPubBytes_length (by simp; omega)])
  obtain ⟨b, c⟩ := List.append_inj h (by simp; omega)
  refine ⟨a, b, c, ?_⟩
  rw [roundsOf_eng, roundsOf_eng, c]

/-- The engine after a call that rewrote only the `gcm128` context. -/
theorem engOk_update {pl : Placement} {ctx : BitVec 64} {eb cb : List (BitVec 8)}
    (h : EngOk pl ctx eb) (hc : CtxOk pl (ctx + 704#64) cb) :
    EngOk pl ctx (cb ++ eb.drop 448) := by
  obtain ⟨hl, _, hctr, hks⟩ := h
  have lc : cb.length = 448 := hc.1
  have t : (cb ++ eb.drop 448).take 448 = cb := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have d : (cb ++ eb.drop 448).drop 448 = eb.drop 448 := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  have d' : (cb ++ eb.drop 448).drop 456 = eb.drop 456 := by
    rw [show (456 : Nat) = 448 + 8 from rfl, ← List.drop_drop, d, List.drop_drop]
  refine ⟨by simp; omega, by rw [t]; exact hc, ?_, by rw [d']; exact hks⟩
  have : uAt 8 (cb ++ eb.drop 448) 448 = uAt 8 eb 448 := by
    apply uAt_congr
    intro k _
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), List.getElem?_drop, lc,
      show 448 + (448 + k - 448) = 448 + k by omega]
  rw [this]; exact hctr

theorem engPub_update {eb1 eb2 cb1 cb2 : List (BitVec 8)} (h1 : eb1.length = 712)
    (h2 : eb2.length = 712) (h : engPubBytes eb1 = engPubBytes eb2) (l1 : cb1.length = 448)
    (l2 : cb2.length = 448) (hc : ctxPubBytes cb1 = ctxPubBytes cb2) :
    engPubBytes (cb1 ++ eb1.drop 448) = engPubBytes (cb2 ++ eb2.drop 448) := by
  obtain ⟨_, b, c, _⟩ := engPub_split h1 h2 h
  have key : ∀ (eb cb : List (BitVec 8)), cb.length = 448 →
      engPubBytes (cb ++ eb.drop 448) =
        ctxPubBytes cb ++ (eb.drop 448).take 8 ++ (eb.drop 696).take 4 := by
    intro eb cb lc
    have t : (cb ++ eb.drop 448).take 448 = cb := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have d : (cb ++ eb.drop 448).drop 448 = eb.drop 448 := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    have d' : (cb ++ eb.drop 448).drop 696 = eb.drop 696 := by
      rw [show (696 : Nat) = 448 + 248 from rfl, ← List.drop_drop, d, List.drop_drop]
    unfold engPubBytes
    rw [t, d, d']
  rw [key _ _ l1, key _ _ l2, hc, b, c]

/-- The engine as the `gcm128` context and the rest. -/
theorem eng_split2 (ctx : BitVec 64) (eb : List (BitVec 8)) (h : eb.length = 712) :
    ((ctx + 248#64) ↦ₛ eb) =
      ((ctx + 248#64) ↦ₛ eb.take 448) ∗ ((ctx + 696#64) ↦ₛ (eb.drop 448).take 8) ∗
        ((ctx + 704#64) ↦ₛ (eb.drop 456).take 244) ∗ ((ctx + 948#64) ↦ₛ eb.drop 700) :=
  eng_split ctx eb h

theorem eng_join (ctx : BitVec 64) (eb cb : List (BitVec 8)) (h : eb.length = 712)
    (lc : cb.length = 448) :
    ((ctx + 248#64) ↦ₛ (cb ++ eb.drop 448)) =
      ((ctx + 248#64) ↦ₛ cb) ∗ ((ctx + 696#64) ↦ₛ (eb.drop 448).take 8) ∗
        ((ctx + 704#64) ↦ₛ (eb.drop 456).take 244) ∗ ((ctx + 948#64) ↦ₛ eb.drop 700) := by
  have t : (cb ++ eb.drop 448).take 448 = cb := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have d : (cb ++ eb.drop 448).drop 448 = eb.drop 448 := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  have d1 : (cb ++ eb.drop 448).drop 456 = eb.drop 456 := by
    rw [show (456 : Nat) = 448 + 8 from rfl, ← List.drop_drop, d, List.drop_drop]
  have d2 : (cb ++ eb.drop 448).drop 700 = eb.drop 700 := by
    rw [show (700 : Nat) = 448 + 252 from rfl, ← List.drop_drop, d, List.drop_drop]
  rw [eng_split ctx _ (by simp; omega), t, d, d1, d2]

/-! ## The statements' preconditions, unfolded -/

theorem gcmCtx_eq (pl : Placement) (ctx kp : BitVec 64) (cb : List (BitVec 8)) (roK : Bool)
    (ks : List (BitVec 8)) :
    gcmCtx pl ctx (kp, cb, roK, ks) =
      (⌜CtxOk pl kp cb ∧ KsOk ks⌝ ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks) := rfl

end AesCtGoal
end

section
/-! # The callee and wrapper contracts with the posts of bundle `AesGcmDebianCt_Calls`

The goal's six table entries are `ctCallOk` / `ctPublicCallOk` with the bundle's posts (decision
GOALC). The contracts here are `AesCtGoal.CallCT` (by text offset) with those posts, and
`ctCallOk_of_call` turns one into the bundle's judgment. -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable (pl : Placement) (ex : String → Option (State → State))

/-- `CRYPTO_gcm128_tag` with the milestone's post. -/
def TagCall2 (off : Nat) : Prop := CallCT pl ex off 3 gcmTagPre gcmTagPub (gcmTagPost pl)

/-- `CRYPTO_gcm128_finish` with the milestone's post. -/
def FinishCall2 (off : Nat) : Prop := CallCT pl ex off 3 gcmFinishPre gcmBytesPub (gcmFinishPost pl)

/-- `ossl_gcm_cipher_final` with the goal's post. -/
def ProvFinalCall2 (off : Nat) : Prop :=
  CallCT pl ex off 2 provFinalPre provFinalPub (provFinalPost pl)

variable {pl ex}

/-- A contract at a text offset is the bundle's `CallCT` at the function's address. -/
theorem bundleCallCT_of {α : Type} {name : String} {off n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : CallPost α}
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : AesCtGoal.CallCT pl ex off n pre Pub Post) :
    AesGcmDebianCt.CallCT pl ex (lib.fnAddr pl name) n pre Pub Post := by
  intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hp h₁ h₂ hk
  have hfa : lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := fnAddr_of hsym
  refine h stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂
    ⟨by rw [he.pc₁, hfa], by rw [he.pc₂, hfa], he.run₁, he.run₂, he.code₁, he.code₂, he.sp, he.al,
      he.lr⟩ ha hp h₁ h₂ ?_
  intro f₁ f₂ r₁ r₂ hq
  exact hk f₁ f₂ ⟨r₁.pc, r₁.sp, r₁.run, r₁.code, r₁.kept⟩ ⟨r₂.pc, r₂.sp, r₂.run, r₂.code, r₂.kept⟩ hq

/-- The bundle's `ctCallOk` from contracts at the function's text offset. -/
theorem ctCallOk_of_call {α : Type} {name : String} (off n : Nat)
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : Placement → CallPost α}
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst)
    (h : ∀ pl ex, EnvOk pl ex → AesCtGoal.CallCT pl ex off n pre Pub (Post pl)) :
    ctCallOk name n pre Pub Post :=
  ⟨hmem, fun pl ex hE => bundleCallCT_of hsym (h pl ex hE)⟩

/-- The converse: a bundle `CallCT` at the function's address is the contract at its offset. -/
theorem callCT_of_bundle {α : Type} {name : String} {off n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : CallPost α}
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : AesGcmDebianCt.CallCT pl ex (lib.fnAddr pl name) n pre Pub Post) :
    AesCtGoal.CallCT pl ex off n pre Pub Post := by
  intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hp h₁ h₂ hk
  have hfa : lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := fnAddr_of hsym
  refine h stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂
    ⟨by rw [he.pc1, hfa], by rw [he.pc2, hfa], he.run1, he.run2, he.code1, he.code2, he.sp, he.al,
      he.lr⟩ ha hp h₁ h₂ ?_
  intro f₁ f₂ r₁ r₂ hq
  exact hk f₁ f₂ ⟨r₁.pc, r₁.sp, r₁.run, r₁.code, r₁.kept⟩ ⟨r₂.pc, r₂.sp, r₂.run, r₂.code, r₂.kept⟩ hq

end AesCtGoal
end

section
/-! # `ossl_gcm_cipher_final`: constant time, from the relational contracts of `CRYPTO_gcm128_tag`
and `CRYPTO_gcm128_finish` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem sl_final : Slice 0x102e4 [0xd503233f#32, 0xa9be7bfd#32, 0x910003fd#32, 0xf9000bf3#32,
    0xaa0003f3#32, 0x39415000#32, 0x360001e0#32, 0x9103e260#32, 0xd2800202#32, 0x94000000#32,
    0xd2800201#32, 0x52800020#32, 0xf9000e61#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32,
    0xd2800001#32, 0xd2800002#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xf9400e62#32,
    0x9103e260#32, 0x94000000#32, 0x7100001f#32, 0xf9400bf3#32, 0x1a9f17e0#32, 0xa8c27bfd#32,
    0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

/-- The tag memory of `ossl_gcm_cipher_final`'s precondition. -/
def finalTagMem (pm : List (BitVec 8)) (ro : Bool) (a : BitVec 64) (t : List (BitVec 8)) :
    SepProp :=
  if encBit pm then ⌜t.length = 16⌝ ∗ (a ↦ₛ t)
  else if a ≠ 0 ∧ taglenOf pm ≤ 16 then ⌜t.length = taglenOf pm⌝ ∗ bytesIn ro a t
  else emp

theorem provFinalPre_eq (pl : Placement) (pm eb : List (BitVec 8)) (ro : Bool)
    (t : List (BitVec 8)) (s : State) :
    provFinalPre pl (pm, eb, ro, t) s =
      (⌜pm.length = 88⌝ ∗ (s.readReg64 .x0 ↦ₛ pm) ∗ provEng pl (s.readReg64 .x0) eb ∗
        finalTagMem pm ro (s.readReg64 .x1) t ∗ stackFrame s 4256) := rfl

/-- One run up to the first store of the body: the prologue's stores are possible, the parameters
are readable afterwards, and the memory splits into the saved registers, what a callee gets, and
the rest. -/
theorem final_side {pl : Placement} {c : State} {pm eb t : List (BitVec 8)} {ro : Bool}
    {F : SepProp}
    (hm : c.mem ⊨ provFinalPre pl (pm, eb, ro, t) c ∗ lib.dataInit pl ∗ F)
    (a b d : BitVec 64) :
    pm.length = 88 ∧ EngOk pl (c.readReg64 .x0) eb ∧
    c.mem.canWrite (c.sp - 32#64) 8 = true ∧ c.mem.canWrite (c.sp - 24#64) 8 = true ∧
    ((c.mem.write64 (c.sp - 32#64) a).write64 (c.sp - 24#64) b).canWrite (c.sp - 16#64) 8 = true ∧
    Readable (((c.mem.write64 (c.sp - 32#64) a).write64 (c.sp - 24#64) b).write64 (c.sp - 16#64) d)
      (c.readReg64 .x0) pm ∧
    ∃ o3 : BitVec 64,
    ((((c.mem.write64 (c.sp - 32#64) a).write64 (c.sp - 24#64) b).write64 (c.sp - 16#64) d) ⊨
      ((c.sp - 32#64) ↦₆₄ a) ∗ ((c.sp - 24#64) ↦₆₄ b) ∗ ((c.sp - 16#64) ↦₆₄ d) ∗
      (stackFrameAt (c.sp - 32#64) 4224 ∗ ((c.readReg64 .x0 + 248#64) ↦ₛ eb.take 448) ∗
        ((c.readReg64 .x0 + 704#64) ↦ₛ (eb.drop 456).take 244) ∗
        finalTagMem pm ro (c.readReg64 .x1) t ∗ lib.dataInit pl) ∗
      (((c.sp - 8#64) ↦₆₄ o3) ∗ (c.readReg64 .x0 ↦ₛ pm) ∗
        ((c.readReg64 .x0 + 696#64) ↦ₛ (eb.drop 448).take 8) ∗
        ((c.readReg64 .x0 + 948#64) ↦ₛ eb.drop 700) ∗ F)) := by
  rw [provFinalPre_eq] at hm
  unfold provEng at hm
  rw [region_frame c 4256 rfl (by omega) (by omega),
    frame_split c.sp 32 4224 4256 rfl rfl (by omega) rfl (by omega), frame32,
    show BitVec.ofNat 64 32 = 32#64 from rfl] at hm
  generalize finalTagMem pm ro (c.readReg64 .x1) t = C at hm ⊢
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨hpm, hm⟩ := hm
  have hm' : c.mem ⊨ ⌜EngOk pl (c.readReg64 .x0) eb⌝ ∗ ((c.readReg64 .x0 ↦ₛ pm) ∗
      ((c.readReg64 .x0 + 248#64) ↦ₛ eb) ∗ C ∗
      (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
        ((c.sp - 32#64) ↦₆₄ v0) ∗ ((c.sp - 24#64) ↦₆₄ v1) ∗ ((c.sp - 16#64) ↦₆₄ v2) ∗
        ((c.sp - 8#64) ↦₆₄ v3)) ∗
      stackFrameAt (c.sp - 32#64) 4224 ∗ lib.dataInit pl ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  rw [sat_pure_sep] at hm'
  obtain ⟨hE, hm'⟩ := hm'
  rw [eng_split2 _ eb hE.1] at hm'
  have hm2 : c.mem ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
        ((c.sp - 32#64) ↦₆₄ v0) ∗ ((c.sp - 24#64) ↦₆₄ v1) ∗ ((c.sp - 16#64) ↦₆₄ v2) ∗
        ((c.sp - 8#64) ↦₆₄ v3)) ∗
      (stackFrameAt (c.sp - 32#64) 4224 ∗ ((c.readReg64 .x0 + 248#64) ↦ₛ eb.take 448) ∗
        ((c.readReg64 .x0 + 704#64) ↦ₛ (eb.drop 456).take 244) ∗ C ∗ lib.dataInit pl ∗
        (c.readReg64 .x0 ↦ₛ pm) ∗ ((c.readReg64 .x0 + 696#64) ↦ₛ (eb.drop 448).take 8) ∗
        ((c.readReg64 .x0 + 948#64) ↦ₛ eb.drop 700) ∗ F) :=
    Satisfies.of_eq hm' (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨o0, o1, o2, o3, hm2⟩ := hm2
  simp only [sepConj_assoc] at hm2
  generalize hR : (stackFrameAt (c.sp - 32#64) 4224 ∗ ((c.readReg64 .x0 + 248#64) ↦ₛ eb.take 448) ∗
        ((c.readReg64 .x0 + 704#64) ↦ₛ (eb.drop 456).take 244) ∗ C ∗ lib.dataInit pl) = R
  generalize hS : (((c.readReg64 .x0 + 696#64) ↦ₛ (eb.drop 448).take 8) ∗
        ((c.readReg64 .x0 + 948#64) ↦ₛ eb.drop 700) ∗ F) = S
  have hm3 : c.mem ⊨ ((c.sp - 32#64) ↦₆₄ o0) ∗ ((c.sp - 24#64) ↦₆₄ o1) ∗
      ((c.sp - 16#64) ↦₆₄ o2) ∗ R ∗ ((c.sp - 8#64) ↦₆₄ o3) ∗ (c.readReg64 .x0 ↦ₛ pm) ∗ S := by
    subst hR hS
    exact Satisfies.of_eq hm2 (by ac_rfl)
  have c0 := sat64_read hm3
  have c1 := sat64_read (show c.mem ⊨ ((c.sp - 24#64) ↦₆₄ o1) ∗ (((c.sp - 32#64) ↦₆₄ o0) ∗
      ((c.sp - 16#64) ↦₆₄ o2) ∗ R ∗ ((c.sp - 8#64) ↦₆₄ o3) ∗ (c.readReg64 .x0 ↦ₛ pm) ∗ S) from
    Satisfies.of_eq hm3 (by ac_rfl))
  have w1 := sat64_write hm3 a
  have w1' : c.mem.write64 (c.sp - 32#64) a ⊨ ((c.sp - 24#64) ↦₆₄ o1) ∗ (((c.sp - 32#64) ↦₆₄ a) ∗
      ((c.sp - 16#64) ↦₆₄ o2) ∗ R ∗ ((c.sp - 8#64) ↦₆₄ o3) ∗ (c.readReg64 .x0 ↦ₛ pm) ∗ S) :=
    Satisfies.of_eq w1 (by ac_rfl)
  have w2 := sat64_write w1' b
  have w2' : (c.mem.write64 (c.sp - 32#64) a).write64 (c.sp - 24#64) b ⊨
      ((c.sp - 16#64) ↦₆₄ o2) ∗ (((c.sp - 32#64) ↦₆₄ a) ∗ ((c.sp - 24#64) ↦₆₄ b) ∗ R ∗
      ((c.sp - 8#64) ↦₆₄ o3) ∗ (c.readReg64 .x0 ↦ₛ pm) ∗ S) := Satisfies.of_eq w2 (by ac_rfl)
  have c2 := sat64_read w2'
  have w3 := sat64_write w2' d
  refine ⟨hpm, hE, c0.2.2, c1.2.2, c2.2.2, ?_, o3, ?_⟩
  · exact readable_of_rw (F := ((c.sp - 16#64) ↦₆₄ d) ∗ ((c.sp - 32#64) ↦₆₄ a) ∗
      ((c.sp - 24#64) ↦₆₄ b) ∗ R ∗ ((c.sp - 8#64) ↦₆₄ o3) ∗ S)
      (Satisfies.of_eq w3 (by ac_rfl))
  · exact Satisfies.of_eq w3 (by ac_rfl)

/-- The three saved registers, read back from a memory that kept them. -/
theorem final_saved {m : Memory} {sp a b d : BitVec 64} {Q F : SepProp}
    (h : m ⊨ Q ∗ ((sp - 32#64) ↦₆₄ a) ∗ ((sp - 24#64) ↦₆₄ b) ∗ ((sp - 16#64) ↦₆₄ d) ∗ F) :
    (m.read64 (sp - 32#64) = a ∧ m.canRead (sp - 32#64) 8 = true) ∧
      (m.read64 (sp - 24#64) = b ∧ m.canRead (sp - 24#64) 8 = true) ∧
      (m.read64 (sp - 16#64) = d ∧ m.canRead (sp - 16#64) 8 = true) := by
  have d0 := sat64_read (show m ⊨ ((sp - 32#64) ↦₆₄ a) ∗ (Q ∗ ((sp - 24#64) ↦₆₄ b) ∗
    ((sp - 16#64) ↦₆₄ d) ∗ F) from Satisfies.of_eq h (by ac_rfl))
  have d1 := sat64_read (show m ⊨ ((sp - 24#64) ↦₆₄ b) ∗ (Q ∗ ((sp - 32#64) ↦₆₄ a) ∗
    ((sp - 16#64) ↦₆₄ d) ∗ F) from Satisfies.of_eq h (by ac_rfl))
  have d2 := sat64_read (show m ⊨ ((sp - 16#64) ↦₆₄ d) ∗ (Q ∗ ((sp - 32#64) ↦₆₄ a) ∗
    ((sp - 24#64) ↦₆₄ b) ∗ F) from Satisfies.of_eq h (by ac_rfl))
  exact ⟨⟨d0.1, d0.2.1⟩, ⟨d1.1, d1.2.1⟩, ⟨d2.1, d2.2.1⟩⟩

/-- The final state of one run is a return of the call. -/
theorem final_ret {pl : Placement} {ex : String → Option (State → State)} {c fk : State}
    {r g : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hr : c.regs.regs = r) (hsp : c.sp = sp)
    (hrun : fk.status = .Running) (hCL : (P pl ex).CodeLoaded m)
    (h19 : g 19#5 = r 19#5) (h29 : g 29#5 = r 29#5)
    (h : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → g k = r k) :
    Ret pl ex c (mkS fk (r 30#5) g sp ps m v) := by
  refine ⟨by rw [hr]; rfl, hsp.symm, hrun, hCL, ?_⟩
  intro k h1 h2
  rw [hr]
  show g k = r k
  by_cases c19 : k = 19#5
  · subst c19; exact h19
  by_cases c29 : k = 29#5
  · subst c29; exact h29
  have n19 : k.toNat ≠ 19 := fun e => c19 (BitVec.eq_of_toNat_eq e)
  have n29 : k.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq e)
  exact h k (by omega) (by omega)

/-- The three saved registers, read back from a memory in the shape of the callees' returns. -/
theorem final_saved' {m : Memory} {sp a b d : BitVec 64} {X Y F : SepProp}
    (h : m ⊨ X ∗ Y ∗ ((sp - 32#64) ↦₆₄ a) ∗ ((sp - 24#64) ↦₆₄ b) ∗ ((sp - 16#64) ↦₆₄ d) ∗ F) :
    (m.read64 (sp - 32#64) = a ∧ m.canRead (sp - 32#64) 8 = true) ∧
      (m.read64 (sp - 24#64) = b ∧ m.canRead (sp - 24#64) 8 = true) ∧
      (m.read64 (sp - 16#64) = d ∧ m.canRead (sp - 16#64) 8 = true) :=
  final_saved (Q := X ∗ Y) (F := F) (Satisfies.of_eq h (by simp only [sepConj_assoc]))

/-! ## The `taglen` store -/

/-- The parameters after `ctx->taglen = 16`. -/
def finTaglen (pm : List (BitVec 8)) : List (BitVec 8) := splice pm 24 (unpack64 16#64)

theorem finTaglen_eq (pm : List (BitVec 8)) :
    finTaglen pm = pm.take 24 ++ leBytes 8 (16#64) ++ pm.drop 32 := by
  unfold finTaglen splice
  rw [unpack64_eq_leBytes, leBytes_length]

theorem finTaglen_length (pm : List (BitVec 8)) (h : pm.length = 88) :
    (finTaglen pm).length = 88 := by
  rw [finTaglen_eq]; simp [leBytes_length, h]

theorem finTaglen_encBit (pm : List (BitVec 8)) (h : pm.length = 88) :
    encBit (finTaglen pm) = encBit pm := by
  rw [finTaglen_eq]
  unfold encBit
  congr 1
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [leBytes_length, h]), List.getElem?_drop]
  simp [leBytes_length, h]

theorem finTaglen_taglen (pm : List (BitVec 8)) (h : pm.length = 88) :
    taglenOf (finTaglen pm) = 16 := by
  rw [finTaglen_eq]
  unfold taglenOf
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

/-- The store `str x1, [x19, #24]` with `x1 = 16`, in the shape of the return of
`CRYPTO_gcm128_tag`. -/
theorem final_store {m : Memory} {ctx : BitVec 64} {pm : List (BitVec 8)}
    {X Y A B D O S : SepProp} (hl : pm.length = 88)
    (h : m ⊨ X ∗ Y ∗ A ∗ B ∗ D ∗ O ∗ (ctx ↦ₛ pm) ∗ S) :
    m.canWrite (ctx + 0x18#64) 8 = true ∧
      (m.write64 (ctx + 0x18#64) 16#64 ⊨ X ∗ Y ∗ A ∗ B ∗ D ∗ O ∗ (ctx ↦ₛ finTaglen pm) ∗ S) := by
  have h' : m ⊨ (ctx ↦ₛ pm) ∗ (X ∗ Y ∗ A ∗ B ∗ D ∗ O ∗ S) := Satisfies.of_eq h (by ac_rfl)
  have w := sat_write64' h' 24 (by omega) 16#64
  exact ⟨w.1, Satisfies.of_eq w.2 (by ac_rfl)⟩

/-- The caller's memory at the return: the context bytes `cb` the callee gave back rebuild the
engine (`provEng` with `cb ++ eb.drop 448`), and the saved registers and the callee's frame
rebuild the 4256-byte frame. -/
theorem final_back {pl : Placement} {m : Memory} {ctx sp a b d o : BitVec 64}
    {pm eb cb : List (BitVec 8)} {T F : SepProp} (hE : EngOk pl ctx eb)
    (h : m ⊨ (gcmCtx pl (ctx + 248#64) (ctx + 704#64, cb, false, (eb.drop 456).take 244) ∗ T ∗
        stackFrameAt (sp - 32#64) 4224) ∗ lib.dataInit pl ∗ ((sp - 32#64) ↦₆₄ a) ∗
        ((sp - 24#64) ↦₆₄ b) ∗ ((sp - 16#64) ↦₆₄ d) ∗ ((sp - 8#64) ↦₆₄ o) ∗ (ctx ↦ₛ pm) ∗
        ((ctx + 696#64) ↦ₛ (eb.drop 448).take 8) ∗ ((ctx + 948#64) ↦ₛ eb.drop 700) ∗ F) :
    CtxOk pl (ctx + 704#64) cb ∧
      m ⊨ ((ctx ↦ₛ pm) ∗ provEng pl ctx (cb ++ eb.drop 448) ∗ T ∗ stackFrameAt sp 4256) ∗
        lib.dataInit pl ∗ F := by
  rw [gcmCtx_eq, bytesIn_false] at h
  simp only [sepConj_assoc] at h
  rw [sat_pure_sep] at h
  obtain ⟨⟨hC, _⟩, h⟩ := h
  refine ⟨hC, ?_⟩
  unfold provEng
  rw [frame_split sp 32 4224 4256 rfl rfl (by omega) rfl (by omega),
    show BitVec.ofNat 64 32 = 32#64 from rfl, eng_join _ eb cb hE.1 hC.1]
  have h4 : m ⊨ stackFrameAt sp 32 ∗ (((ctx + 248#64) ↦ₛ cb) ∗
      ((ctx + 696#64) ↦ₛ (eb.drop 448).take 8) ∗ ((ctx + 704#64) ↦ₛ (eb.drop 456).take 244) ∗
      ((ctx + 948#64) ↦ₛ eb.drop 700) ∗ (ctx ↦ₛ pm) ∗ T ∗ stackFrameAt (sp - 32#64) 4224 ∗
      lib.dataInit pl ∗ F) := by
    rw [frame32]
    simp only [sepExists_sepConj, sat_sepExists]
    exact ⟨a, b, d, o, Satisfies.of_eq h (by ac_rfl)⟩
  have h5 : m ⊨ ⌜EngOk pl ctx (cb ++ eb.drop 448)⌝ ∗ (stackFrameAt sp 32 ∗ (((ctx + 248#64) ↦ₛ cb) ∗
      ((ctx + 696#64) ↦ₛ (eb.drop 448).take 8) ∗ ((ctx + 704#64) ↦ₛ (eb.drop 456).take 244) ∗
      ((ctx + 948#64) ↦ₛ eb.drop 700) ∗ (ctx ↦ₛ pm) ∗ T ∗ stackFrameAt (sp - 32#64) 4224 ∗
      lib.dataInit pl ∗ F)) := sat_pure_sep.2 ⟨engOk_update hE hC, h4⟩
  exact Satisfies.of_eq h5 (by ac_rfl)

theorem final_call {pl : Placement} {ex : String → Option (State → State)} (hEnv : EnvOk pl ex)
    (htag : TagCall2 pl ex 0xf8a4) (hfin : FinishCall2 pl ex 0xf72c) :
    ProvFinalCall2 pl ex 0x102e4 := by
  intro stop1 stop2 hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨pm1, eb1, ro1, t1⟩ := x1
  obtain ⟨pm2, eb2, ro2, t2⟩ := x2
  obtain ⟨henc12, htl12, hpubE, hro⟩ := hpub
  subst hro
  have hP := placeable hEnv
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  have S1 := final_side hm1 (c1.regs.regs 29#5) (c1.regs.regs 30#5) (c1.regs.regs 19#5)
  have S2 := final_side hm2 (c2.regs.regs 29#5) (c2.regs.regs 30#5) (c2.regs.regs 19#5)
  have e10 : c1.readReg64 .x0 = c1.regs.regs 0#5 := rfl
  have e20 : c2.readReg64 .x0 = c2.regs.regs 0#5 := rfl
  have e11 : c1.readReg64 .x1 = c1.regs.regs 1#5 := rfl
  have e21 : c2.readReg64 .x1 = c2.regs.regs 1#5 := rfl
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a1 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  rw [← mkS_self c1, ← mkS_self c2, hpc1, hpc2, ← hsp]
  rw [e10, e11] at S1
  rw [e20, e21, ← hsp, a0, a1] at S2
  generalize hr1 : c1.regs.regs = r1 at S1 S2 a0 a1 hlr ⊢
  generalize hr2 : c2.regs.regs = r2 at S2 a0 a1 hlr ⊢
  generalize hmm1 : c1.mem = m1 at S1 hCL1 ⊢
  generalize hmm2 : c2.mem = m2 at S2 hCL2 ⊢
  generalize hspp : c1.sp = sp at S1 S2 hal ⊢
  generalize c1.pstate = ps1
  generalize c2.pstate = ps2
  generalize c1.vregs.regs = v1
  generalize c2.vregs.regs = v2
  obtain ⟨hpm1, hE1, c10, c11, c12, Rd1, o31, M1⟩ := S1
  obtain ⟨hpm2, hE2, c20, c21, c22, Rd2, o32, M2⟩ := S2
  have a8 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have a16 : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
  have aneg : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have hal' : (sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub sp 32 rfl (by decide) hal
  -- paciasp
  refine rstepS hc hrun1 hrun2 hP hCL1 hCL2 sl_final 0 0x102e4 0xd503233f#32 (.hint 0x19#7)
    (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_hint, ex_hint, pc4]
  -- stp x29, x30, [sp, #-32]!
  refine rstepC hc hrun1 hrun2 hP hCL1 hCL2 sl_final 1 0x102e8 0xa9be7bfd#32
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffe0#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact c10)
      (by rw [aneg, a8]; exact c11),
    ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact c20)
      (by rw [aneg, a8]; exact c21), pc4, aneg, a8]
  intro hC1 hC2
  rw [mkS_mem] at hC1 hC2
  generalize (m1.write64 (sp - 32#64) (r1 29#5)).write64 (sp - 24#64) (r1 30#5) = n1
    at c12 Rd1 M1 hC1 ⊢
  generalize (m2.write64 (sp - 32#64) (r2 29#5)).write64 (sp - 24#64) (r2 30#5) = n2
    at c22 Rd2 M2 hC2 ⊢
  -- mov x29, sp
  refine rstepS hc hrun1 hrun2 hP hC1 hC2 sl_final 2 0x102ec 0x910003fd#32
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_add_gpr_sp 29#5 (by decide), ex_add_gpr_sp 29#5 (by decide), pc4]
  -- str x19, [sp, #16]
  refine rstepC hc hrun1 hrun2 hP hC1 hC2 sl_final 3 0x102f0 0xf9000bf3#32
    (.str .X64 (.gpr 19#5) (.Offset .sp 0x10#64)) (by rfl) (by decide) (by decide +kernel)
    (by rfl) rfl ?_
  rw [ex_str64_sp 19#5 (by decide) _ hal' (by rw [a16]; exact c12),
    ex_str64_sp 19#5 (by decide) _ hal' (by rw [a16]; exact c22), pc4, a16]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hD1 hD2
  rw [mkS_mem] at hD1 hD2
  generalize n1.write64 (sp - 16#64) (r1 19#5) = q1 at Rd1 M1 hD1 ⊢
  generalize n2.write64 (sp - 16#64) (r2 19#5) = q2 at Rd2 M2 hD2 ⊢
  -- mov x19, x0
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_final 4 0x102f4 0xaa0003f3#32
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_mov 19#5 0#5 (by decide) (by decide), ex_mov 19#5 0#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, a0]
  -- ldrb w0, [x0, #84]
  have load : ∀ (m : Memory) (pm : List (BitVec 8)), pm.length = 88 → Readable m (r1 0#5) pm →
      m.canRead (r1 0#5 + 0x54#64) 1 = true ∧ m.read8 (r1 0#5 + 0x54#64) = pm.getD 84 0 ∧
      m.canRead (r1 0#5 + 0x18#64) 8 = true ∧ (m.read64 (r1 0#5 + 0x18#64)).toNat = taglenOf pm := by
    intro m pm hl h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := canRead_slice h 84 1 (by omega)
      simpa using this
    · have := read8_of h 84 (by omega)
      rw [show (0x54#64 : BitVec 64) = BitVec.ofNat 64 84 from rfl, this,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · have := canRead_slice h 24 8 (by omega)
      simpa using this
    · have := load64_at h 24 (by omega)
      rwa [show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
  obtain ⟨cb1, bv1, cw1, wv1⟩ := load q1 pm1 hpm1 Rd1
  obtain ⟨cb2, bv2, cw2, wv2⟩ := load q2 pm2 hpm2 Rd2
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_final 5 0x102f8 0x39415000#32
    (.ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x54#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) (by simp [leakedValues, evalAddrMode, upd, a0]) ?_
  rw [ex_ldrb 0#5 0#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact cb1),
    ex_ldrb 0#5 0#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, a0]; exact cb2), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, a0, bv1, bv2]
  -- tbz w0, #0
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_final 6 0x102fc 0x360001e0#32
    (.tbz .W32 false (.gpr 0#5) 0 0x3c#64) (by rfl) (by decide) (by decide +kernel)
    (by rfl) rfl ?_
  rw [ex_tbz' 0#5 (by decide), ex_tbz' 0#5 (by decide)]
  have hbit : ∀ pm : List (BitVec 8), ((pm.getD 84 0).zeroExtend 64).getLsbD 0 = encBit pm := by
    intro pm; simp [encBit]
  simp only [upd_apply, if_true, hbit, ← henc12]
  obtain ⟨pc1, pc2, pc3, prounds⟩ := engPub_split hE1.1 hE2.1 hpubE
  have hargs3 : ∀ k : BitVec 5, k.toNat < 3 → k = 0#5 ∨ k = 1#5 ∨ k = 2#5 := by
    intro k hk3
    have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 := by omega
    rcases this with h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
  -- the kept registers of a callee's return state
  have kept : ∀ (f : State) (c : State) (r g : BitVec 5 → BitVec 64), Ret pl ex c f →
      c.regs.regs 19#5 = r1 0#5 →
      (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → c.regs.regs k = r k) →
      f.regs.regs = g → g 19#5 = r1 0#5 ∧
        ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → g k = r k := by
    intro f c r g R h19 h hg
    subst hg
    refine ⟨by rw [R.kept 19#5 (by decide) (by decide), h19], fun k h1 h2 => ?_⟩
    rw [R.kept k (by omega) (by omega), h k h1 h2]
  cases henc : encBit pm1
  case false =>
    rw [if_pos rfl, show pl.base + BitVec.ofNat 64 (0x102fc : Nat) + 0x3c#64 =
      pl.base + BitVec.ofNat 64 0x10338 by rw [BitVec.add_assoc]; rfl]
    have henc2 : encBit pm2 = false := by rw [← henc12]; exact henc
    have hw12 : q2.read64 (r1 0#5 + 0x18#64) = q1.read64 (r1 0#5 + 0x18#64) :=
      BitVec.eq_of_toNat_eq (by rw [wv1, wv2, htl12])
    -- ldr x2, [x19, #24]
    refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_final 21 0x10338 0xf9400e62#32
      (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 19#5) 0x18#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) (by simp [leakedValues, evalAddrMode, upd]) ?_
    rw [ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) _
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact cw1),
      ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) _
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact cw2), pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, hw12]
    generalize q1.read64 (r1 0#5 + 0x18#64) = tl at wv1 ⊢
    -- add x0, x19, #0xf8
    refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_final 22 0x1033c 0x9103e260#32
      (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0xf8#12 false) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_add_imm 0#5 19#5 (by decide) (by decide), ex_add_imm 0#5 19#5 (by decide) (by decide),
      pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false,
      show BitVec.zeroExtend 64 (248#12) = 248#64 from rfl]
    -- bl CRYPTO_gcm128_finish
    have hrel : T.relocAt? 0x10340 =
        some { off := 0x10340, kind := .call26, sym := "CRYPTO_gcm128_finish" } := by decide +kernel
    have htgt : T.target pl { off := 0x10340, kind := .call26, sym := "CRYPTO_gcm128_finish" } =
        pl.base + BitVec.ofNat 64 0xf72c := target_symbol rfl rfl (by decide +kernel)
    have fb : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m
        (pl.base + BitVec.ofNat 64 0x10340) = some (.bl (T.target pl
          { off := 0x10340, kind := .call26, sym := "CRYPTO_gcm128_finish" } -
          (pl.base + BitVec.ofNat 64 0x10340))) := fun m h =>
      fetch_bl hP h hrel rfl (by decide +kernel) (wordAt_of_slice sl_final 23 (by decide))
    refine rstep hc hrun1 hrun2 (fb _ hD1) (fb _ hD2) rfl ?_
    rw [ex_bl, ex_bl, htgt, add_sub_self', pc4]
    rw [frame_split (sp - 32#64) 4176 48 4224 rfl rfl (by omega) rfl (by omega)] at M1 M2
    unfold finalTagMem at M1 M2
    rw [henc, if_neg (show ¬ (false = true) by decide)] at M1
    rw [henc2, if_neg (show ¬ (false = true) by decide), ← htl12] at M2
    rw [← htl12] at wv2
    refine hfin stop1 stop2 hc _ _
      ((r1 0#5 + 704#64, eb1.take 448, false, (eb1.drop 456).take 244), ro1, t1)
      ((r1 0#5 + 704#64, eb2.take 448, false, (eb2.drop 456).take 244), ro1, t2)
      (((sp - 32#64) ↦₆₄ r1 29#5) ∗ ((sp - 24#64) ↦₆₄ r1 30#5) ∗ ((sp - 16#64) ↦₆₄ r1 19#5) ∗
        ((sp - 8#64) ↦₆₄ o31) ∗ (r1 0#5 ↦ₛ pm1) ∗ ((r1 0#5 + 696#64) ↦ₛ (eb1.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb1.drop 700) ∗
        stackFrameAt (sp - 32#64 - BitVec.ofNat 64 4176) 48 ∗ F1)
      (((sp - 32#64) ↦₆₄ r2 29#5) ∗ ((sp - 24#64) ↦₆₄ r2 30#5) ∗ ((sp - 16#64) ↦₆₄ r2 19#5) ∗
        ((sp - 8#64) ↦₆₄ o32) ∗ (r1 0#5 ↦ₛ pm2) ∗ ((r1 0#5 + 696#64) ↦ₛ (eb2.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb2.drop 700) ∗
        stackFrameAt (sp - 32#64 - BitVec.ofNat 64 4176) 48 ∗ F2)
      ⟨rfl, rfl, hrun1, hrun2, hD1, hD2, rfl, hal', rfl⟩ ?_ ?_ ?_ ?_ ?_
    · intro k hk3
      rcases hargs3 k hk3 with rfl | rfl | rfl <;> simp [mkS, upd, a1]
    · exact ⟨⟨rfl, pc1, rfl, prounds⟩, rfl⟩
    · unfold gcmFinishPre
      dsimp only
      rw [gcmCtx_eq, region_frame _ 4176 rfl (by omega) (by omega)]
      simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, bytesIn_false,
        sepConj_assoc, wv1]
      generalize (if r1 1#5 ≠ 0 ∧ taglenOf pm1 ≤ 16 then
        ⌜t1.length = taglenOf pm1⌝ ∗ bytesIn ro1 (r1 1#5) t1 else emp) = C at M1 ⊢
      rw [sat_pure_sep]
      exact ⟨⟨hE1.2.1, hE1.2.2.2⟩, Satisfies.of_eq M1 (by ac_rfl)⟩
    · unfold gcmFinishPre
      dsimp only
      rw [gcmCtx_eq, region_frame _ 4176 rfl (by omega) (by omega)]
      simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, bytesIn_false,
        sepConj_assoc, wv1, a1]
      generalize (if r1 1#5 ≠ 0 ∧ taglenOf pm1 ≤ 16 then
        ⌜t2.length = taglenOf pm1⌝ ∗ bytesIn ro1 (r1 1#5) t2 else emp) = C at M2 ⊢
      rw [sat_pure_sep]
      exact ⟨⟨hE2.2.1, hE2.2.2.2⟩, Satisfies.of_eq M2 (by ac_rfl)⟩
    intro f1 f2 R1 R2 hpost
    obtain ⟨cb1, cb2, hcpub, P1, P2⟩ := hpost
    have N1 : f1.mem ⊨ (gcmCtx pl (r1 0#5 + 248#64)
          (r1 0#5 + 704#64, cb1, false, (eb1.drop 456).take 244) ∗
        (if r1 1#5 ≠ 0 ∧ tl.toNat ≤ 16 then bytesIn ro1 (r1 1#5) t1 else emp) ∗
        stackFrameAt (sp - 32#64) 4224) ∗ lib.dataInit pl ∗ ((sp - 32#64) ↦₆₄ r1 29#5) ∗
        ((sp - 24#64) ↦₆₄ r1 30#5) ∗ ((sp - 16#64) ↦₆₄ r1 19#5) ∗ ((sp - 8#64) ↦₆₄ o31) ∗
        (r1 0#5 ↦ₛ pm1) ∗ ((r1 0#5 + 696#64) ↦ₛ (eb1.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb1.drop 700) ∗ F1 :=
      Satisfies.of_eq P1 (by
        rw [region_frame _ 4176 rfl (by omega) (by omega),
          frame_split (sp - 32#64) 4176 48 4224 rfl rfl (by omega) rfl (by omega)]
        simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]
        ac_rfl)
    have N2 : f2.mem ⊨ (gcmCtx pl (r1 0#5 + 248#64)
          (r1 0#5 + 704#64, cb2, false, (eb2.drop 456).take 244) ∗
        (if r1 1#5 ≠ 0 ∧ tl.toNat ≤ 16 then bytesIn ro1 (r1 1#5) t2 else emp) ∗
        stackFrameAt (sp - 32#64) 4224) ∗ lib.dataInit pl ∗ ((sp - 32#64) ↦₆₄ r2 29#5) ∗
        ((sp - 24#64) ↦₆₄ r2 30#5) ∗ ((sp - 16#64) ↦₆₄ r2 19#5) ∗ ((sp - 8#64) ↦₆₄ o32) ∗
        (r1 0#5 ↦ₛ pm2) ∗ ((r1 0#5 + 696#64) ↦ₛ (eb2.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb2.drop 700) ∗ F2 :=
      Satisfies.of_eq P2 (by
        rw [region_frame _ 4176 rfl (by omega) (by omega),
          frame_split (sp - 32#64) 4176 48 4224 rfl rfl (by omega) rfl (by omega)]
        simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, a1]
        ac_rfl)
    clear P1 P2
    have D1 := final_saved' N1
    have D2 := final_saved' N2
    have g1 := R1.run
    have g2 := R2.run
    have G1 := R1.code
    have G2 := R2.code
    have p1 : f1.pc = pl.base + BitVec.ofNat 64 0x10344 := by rw [R1.pc]; simp [mkS, upd]
    have p2 : f2.pc = pl.base + BitVec.ofNat 64 0x10344 := by rw [R2.pc]; simp [mkS, upd]
    have s1 : f1.sp = sp - 32#64 := R1.sp
    have s2 : f2.sp = sp - 32#64 := R2.sp
    have k1 := kept f1 _ r1 _ R1 (by simp [mkS, upd]) (fun k h1 h2 => by
      have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp [mkS, upd, ne 30#5 (by decide), ne 29#5 (by decide), ne 19#5 (by decide),
        ne 2#5 (by decide), ne 0#5 (by decide)]) rfl
    have k2 := kept f2 _ r2 _ R2 (by simp [mkS, upd]) (fun k h1 h2 => by
      have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp [mkS, upd, ne 30#5 (by decide), ne 29#5 (by decide), ne 19#5 (by decide),
        ne 2#5 (by decide), ne 0#5 (by decide)]) rfl
    rw [← mkS_self f1, ← mkS_self f2, p1, p2, s1, s2]
    generalize f1.regs.regs = u1 at k1 ⊢
    generalize f2.regs.regs = u2 at k2 ⊢
    generalize f1.mem = z1 at D1 G1 N1 ⊢
    generalize f2.mem = z2 at D2 G2 N2 ⊢
    generalize f1.pstate = qs1
    generalize f2.pstate = qs2
    generalize f1.vregs.regs = w1
    generalize f2.vregs.regs = w2
    -- cmp w0, #0
    refine rstepS hc g1 g2 hP G1 G2 sl_final 24 0x10344 0x7100001f#32
      (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_cmp32_imm 0#5 (by decide), ex_cmp32_imm 0#5 (by decide), pc4]
    generalize (AddWithCarry32 ((u1 0#5).truncate 32) (~~~(0#32)) true).2 = fl1
    generalize (AddWithCarry32 ((u2 0#5).truncate 32) (~~~(0#32)) true).2 = fl2
    -- ldr x19, [sp, #16]
    refine rstepS hc g1 g2 hP G1 G2 sl_final 25 0x10348 0xf9400bf3#32
      (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 0x10#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_ldr64_sp 19#5 (by decide) _ hal' (by rw [a16]; exact D1.2.2.2),
      ex_ldr64_sp 19#5 (by decide) _ hal' (by rw [a16]; exact D2.2.2.2), pc4, a16, D1.2.2.1,
      D2.2.2.1]
    -- cset w0, eq
    refine rstepS hc g1 g2 hP G1 G2 sl_final 26 0x1034c 0x1a9f17e0#32
      (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_csinc32 0#5 (by decide), ex_csinc32 0#5 (by decide), pc4]
    generalize (if ConditionHolds .NE fl1 = true then 0#64 else 1#64) = res1
    generalize (if ConditionHolds .NE fl2 = true then 0#64 else 1#64) = res2
    -- ldp x29, x30, [sp], #32
    refine rstepS hc g1 g2 hP G1 G2 sl_final 27 0x10350 0xa8c27bfd#32
      (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' D1.1.2
        (by rw [a8]; exact D1.2.1.2),
      ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' D2.1.2
        (by rw [a8]; exact D2.2.1.2),
      pc4, a8, D1.1.1, D1.2.1.1, D2.1.1, D2.2.1.1, show sp - 32#64 + 32#64 = sp by bv_omega]
    refine rstepS hc g1 g2 hP G1 G2 sl_final 28 0x10354 0xd50323bf#32 (.hint 0x1d#7) (by rfl)
      (by decide) (by decide +kernel) (by rfl) rfl ?_
    rw [ex_hint, ex_hint, pc4]
    refine rstepS hc g1 g2 hP G1 G2 sl_final 29 0x10358 0xd2800001#32
      (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 1#5 (by decide), ex_movz64 1#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP G1 G2 sl_final 30 0x1035c 0xd2800002#32
      (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 2#5 (by decide), ex_movz64 2#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP G1 G2 sl_final 31 0x10360 0xd2800010#32
      (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 16#5 (by decide), ex_movz64 16#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP G1 G2 sl_final 32 0x10364 0xd2800011#32
      (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 17#5 (by decide), ex_movz64 17#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP G1 G2 sl_final 33 0x10368 0xd65f03c0#32 (.ret (.gpr 30#5)) (by rfl)
      (by decide) (by decide +kernel) (by rfl) rfl ?_
    rw [ex_ret, ex_ret]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    have B1 := final_back hE1 N1
    have B2 := final_back hE2 N2
    have hpubE' := engPub_update hE1.1 hE2.1 hpubE B1.1.1 B2.1.1 hcpub
    refine hk _ _ (final_ret hr1 hspp g1 G1 (by simp [upd]) (by simp [upd]) (fun k h1 h2 => ?_))
      (final_ret hr2 (hsp.symm.trans hspp) g2 G2 (by simp [upd]) (by simp [upd])
        (fun k h1 h2 => ?_))
      ⟨pm1, pm2, cb1 ++ eb1.drop 448, cb2 ++ eb2.drop 448, List.replicate 16 0,
        List.replicate 16 0, hpubE', hpm1, hpm2, rfl, rfl, by simp [henc], by simp [henc2],
        by simp, by simp, ?_, ?_⟩
    · have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp only [upd_apply, if_neg (ne 17#5 (by decide)), if_neg (ne 16#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide)),
        if_neg (ne 30#5 (by decide)), if_neg (ne 29#5 (by decide)), if_neg (ne 19#5 (by decide))]
      exact k1.2 k h1 h2
    · have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp only [upd_apply, if_neg (ne 17#5 (by decide)), if_neg (ne 16#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide)),
        if_neg (ne 30#5 (by decide)), if_neg (ne 29#5 (by decide)), if_neg (ne 19#5 (by decide))]
      exact k2.2 k h1 h2
    · rw [region_frame c1 4256 rfl (by omega) (by omega), e10, e11, hr1, hspp]
      unfold finalTagBack
      rw [henc, if_neg (show ¬ (false = true) by decide), ← wv1]
      exact B1.2
    · rw [region_frame c2 4256 rfl (by omega) (by omega), e20, e21, hr2, ← hsp, hspp, a0, a1]
      unfold finalTagBack
      rw [henc2, if_neg (show ¬ (false = true) by decide), ← htl12, ← wv1]
      exact B2.2
  case true =>
    rw [if_neg (show ¬ (true = false) by decide), pc4]
    have henc2 : encBit pm2 = true := by rw [← henc12]; exact henc
    -- add x0, x19, #0xf8
    refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_final 7 0x10300 0x9103e260#32
      (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0xf8#12 false) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_add_imm 0#5 19#5 (by decide) (by decide), ex_add_imm 0#5 19#5 (by decide) (by decide),
      pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false,
      show BitVec.zeroExtend 64 (248#12) = 248#64 from rfl]
    -- mov x2, #16
    refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_final 8 0x10304 0xd2800202#32
      (.moveWide .W64 .MOVZ (.gpr 2#5) 0x10#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 2#5 (by decide), ex_movz64 2#5 (by decide), pc4,
      show BitVec.zeroExtend 64 (16#16) = 16#64 from rfl]
    -- bl CRYPTO_gcm128_tag
    have hrel : T.relocAt? 0x10308 =
        some { off := 0x10308, kind := .call26, sym := "CRYPTO_gcm128_tag" } := by decide +kernel
    have htgt : T.target pl { off := 0x10308, kind := .call26, sym := "CRYPTO_gcm128_tag" } =
        pl.base + BitVec.ofNat 64 0xf8a4 := target_symbol rfl rfl (by decide +kernel)
    have fb : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m
        (pl.base + BitVec.ofNat 64 0x10308) = some (.bl (T.target pl
          { off := 0x10308, kind := .call26, sym := "CRYPTO_gcm128_tag" } -
          (pl.base + BitVec.ofNat 64 0x10308))) := fun m h =>
      fetch_bl hP h hrel rfl (by decide +kernel) (wordAt_of_slice sl_final 9 (by decide))
    refine rstep hc hrun1 hrun2 (fb _ hD1) (fb _ hD2) rfl ?_
    rw [ex_bl, ex_bl, htgt, add_sub_self', pc4]
    unfold finalTagMem at M1 M2
    rw [henc, if_pos rfl] at M1
    rw [henc2, if_pos rfl] at M2
    have pure : ∀ (m : Memory) (A B D R S : SepProp) (p : Prop) (X : SepProp),
        (m ⊨ A ∗ B ∗ D ∗ (R ∗ (⌜p⌝ ∗ X) ∗ lib.dataInit pl) ∗ S) →
        p ∧ (m ⊨ A ∗ B ∗ D ∗ (R ∗ X ∗ lib.dataInit pl) ∗ S) := by
      intro m A B D R S p X h
      have h' : m ⊨ ⌜p⌝ ∗ (A ∗ B ∗ D ∗ (R ∗ X ∗ lib.dataInit pl) ∗ S) :=
        Satisfies.of_eq h (by ac_rfl)
      rwa [sat_pure_sep] at h'
    have N1 : t1.length = 16 ∧ (q1 ⊨ ((sp - 32#64) ↦₆₄ r1 29#5) ∗ ((sp - 24#64) ↦₆₄ r1 30#5) ∗
        ((sp - 16#64) ↦₆₄ r1 19#5) ∗ (stackFrameAt (sp - 32#64) 4224 ∗
          ((r1 0#5 + 248#64) ↦ₛ eb1.take 448) ∗ ((r1 0#5 + 704#64) ↦ₛ (eb1.drop 456).take 244) ∗
          (r1 1#5 ↦ₛ t1) ∗ lib.dataInit pl) ∗ (((sp - 8#64) ↦₆₄ o31) ∗ (r1 0#5 ↦ₛ pm1) ∗
          ((r1 0#5 + 696#64) ↦ₛ (eb1.drop 448).take 8) ∗ ((r1 0#5 + 948#64) ↦ₛ eb1.drop 700) ∗
          F1)) := by
      have h := pure q1 ((sp - 32#64) ↦₆₄ r1 29#5) ((sp - 24#64) ↦₆₄ r1 30#5)
        ((sp - 16#64) ↦₆₄ r1 19#5) (stackFrameAt (sp - 32#64) 4224 ∗
        ((r1 0#5 + 248#64) ↦ₛ eb1.take 448) ∗ ((r1 0#5 + 704#64) ↦ₛ (eb1.drop 456).take 244))
        (((sp - 8#64) ↦₆₄ o31) ∗ (r1 0#5 ↦ₛ pm1) ∗
          ((r1 0#5 + 696#64) ↦ₛ (eb1.drop 448).take 8) ∗ ((r1 0#5 + 948#64) ↦ₛ eb1.drop 700) ∗
          F1)
        (t1.length = 16) (r1 1#5 ↦ₛ t1) (Satisfies.of_eq M1 (by ac_rfl))
      exact ⟨h.1, Satisfies.of_eq h.2 (by ac_rfl)⟩
    have N2 : t2.length = 16 ∧ (q2 ⊨ ((sp - 32#64) ↦₆₄ r2 29#5) ∗ ((sp - 24#64) ↦₆₄ r2 30#5) ∗
        ((sp - 16#64) ↦₆₄ r2 19#5) ∗ (stackFrameAt (sp - 32#64) 4224 ∗
          ((r1 0#5 + 248#64) ↦ₛ eb2.take 448) ∗ ((r1 0#5 + 704#64) ↦ₛ (eb2.drop 456).take 244) ∗
          (r1 1#5 ↦ₛ t2) ∗ lib.dataInit pl) ∗ (((sp - 8#64) ↦₆₄ o32) ∗ (r1 0#5 ↦ₛ pm2) ∗
          ((r1 0#5 + 696#64) ↦ₛ (eb2.drop 448).take 8) ∗ ((r1 0#5 + 948#64) ↦ₛ eb2.drop 700) ∗
          F2)) := by
      have h := pure q2 ((sp - 32#64) ↦₆₄ r2 29#5) ((sp - 24#64) ↦₆₄ r2 30#5)
        ((sp - 16#64) ↦₆₄ r2 19#5) (stackFrameAt (sp - 32#64) 4224 ∗
        ((r1 0#5 + 248#64) ↦ₛ eb2.take 448) ∗ ((r1 0#5 + 704#64) ↦ₛ (eb2.drop 456).take 244))
        (((sp - 8#64) ↦₆₄ o32) ∗ (r1 0#5 ↦ₛ pm2) ∗
          ((r1 0#5 + 696#64) ↦ₛ (eb2.drop 448).take 8) ∗ ((r1 0#5 + 948#64) ↦ₛ eb2.drop 700) ∗
          F2)
        (t2.length = 16) (r1 1#5 ↦ₛ t2) (Satisfies.of_eq M2 (by ac_rfl))
      exact ⟨h.1, Satisfies.of_eq h.2 (by ac_rfl)⟩
    clear M1 M2
    obtain ⟨ht1, M1⟩ := N1
    obtain ⟨ht2, M2⟩ := N2
    refine htag stop1 stop2 hc _ _
      ((r1 0#5 + 704#64, eb1.take 448, false, (eb1.drop 456).take 244), t1)
      ((r1 0#5 + 704#64, eb2.take 448, false, (eb2.drop 456).take 244), t2)
      (((sp - 32#64) ↦₆₄ r1 29#5) ∗ ((sp - 24#64) ↦₆₄ r1 30#5) ∗ ((sp - 16#64) ↦₆₄ r1 19#5) ∗
        ((sp - 8#64) ↦₆₄ o31) ∗ (r1 0#5 ↦ₛ pm1) ∗ ((r1 0#5 + 696#64) ↦ₛ (eb1.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb1.drop 700) ∗ F1)
      (((sp - 32#64) ↦₆₄ r2 29#5) ∗ ((sp - 24#64) ↦₆₄ r2 30#5) ∗ ((sp - 16#64) ↦₆₄ r2 19#5) ∗
        ((sp - 8#64) ↦₆₄ o32) ∗ (r1 0#5 ↦ₛ pm2) ∗ ((r1 0#5 + 696#64) ↦ₛ (eb2.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb2.drop 700) ∗ F2)
      ⟨rfl, rfl, hrun1, hrun2, hD1, hD2, rfl, hal', rfl⟩ ?_ ?_ ?_ ?_ ?_
    · intro k hk3
      rcases hargs3 k hk3 with rfl | rfl | rfl <;> simp [mkS, upd, a1]
    · exact ⟨rfl, pc1, rfl, prounds⟩
    · unfold gcmTagPre
      dsimp only
      rw [gcmCtx_eq, region_frame _ 4224 rfl (by omega) (by omega)]
      simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, bytesIn_false,
        sepConj_assoc]
      rw [sat_pure_sep]
      refine ⟨by rw [ht1]; rfl, ?_⟩
      rw [sat_pure_sep]
      exact ⟨⟨hE1.2.1, hE1.2.2.2⟩, Satisfies.of_eq M1 (by ac_rfl)⟩
    · unfold gcmTagPre
      dsimp only
      rw [gcmCtx_eq, region_frame _ 4224 rfl (by omega) (by omega)]
      simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, bytesIn_false,
        sepConj_assoc, a1]
      rw [sat_pure_sep]
      refine ⟨by rw [ht2]; rfl, ?_⟩
      rw [sat_pure_sep]
      exact ⟨⟨hE2.2.1, hE2.2.2.2⟩, Satisfies.of_eq M2 (by ac_rfl)⟩
    intro f1 f2 R1 R2 hpost
    obtain ⟨cb1, cb2, tg1, tg2, hcpub, hu1, hu2, P1, P2⟩ := hpost
    have N1 : f1.mem ⊨ (gcmCtx pl (r1 0#5 + 248#64)
          (r1 0#5 + 704#64, cb1, false, (eb1.drop 456).take 244) ∗ (r1 1#5 ↦ₛ tg1) ∗
        stackFrameAt (sp - 32#64) 4224) ∗ lib.dataInit pl ∗ ((sp - 32#64) ↦₆₄ r1 29#5) ∗
        ((sp - 24#64) ↦₆₄ r1 30#5) ∗ ((sp - 16#64) ↦₆₄ r1 19#5) ∗ ((sp - 8#64) ↦₆₄ o31) ∗
        (r1 0#5 ↦ₛ pm1) ∗ ((r1 0#5 + 696#64) ↦ₛ (eb1.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb1.drop 700) ∗ F1 :=
      Satisfies.of_eq P1 (by
        rw [region_frame _ 4224 rfl (by omega) (by omega)]
        simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    have N2 : f2.mem ⊨ (gcmCtx pl (r1 0#5 + 248#64)
          (r1 0#5 + 704#64, cb2, false, (eb2.drop 456).take 244) ∗ (r1 1#5 ↦ₛ tg2) ∗
        stackFrameAt (sp - 32#64) 4224) ∗ lib.dataInit pl ∗ ((sp - 32#64) ↦₆₄ r2 29#5) ∗
        ((sp - 24#64) ↦₆₄ r2 30#5) ∗ ((sp - 16#64) ↦₆₄ r2 19#5) ∗ ((sp - 8#64) ↦₆₄ o32) ∗
        (r1 0#5 ↦ₛ pm2) ∗ ((r1 0#5 + 696#64) ↦ₛ (eb2.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb2.drop 700) ∗ F2 :=
      Satisfies.of_eq P2 (by
        rw [region_frame _ 4224 rfl (by omega) (by omega)]
        simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, a1])
    clear P1 P2
    have g1 := R1.run
    have g2 := R2.run
    have G1 := R1.code
    have G2 := R2.code
    have p1 : f1.pc = pl.base + BitVec.ofNat 64 0x1030c := by rw [R1.pc]; simp [mkS, upd]
    have p2 : f2.pc = pl.base + BitVec.ofNat 64 0x1030c := by rw [R2.pc]; simp [mkS, upd]
    have s1 : f1.sp = sp - 32#64 := R1.sp
    have s2 : f2.sp = sp - 32#64 := R2.sp
    have k1 := kept f1 _ r1 _ R1 (by simp [mkS, upd]) (fun k h1 h2 => by
      have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp [mkS, upd, ne 30#5 (by decide), ne 29#5 (by decide), ne 19#5 (by decide),
        ne 2#5 (by decide), ne 0#5 (by decide)]) rfl
    have k2 := kept f2 _ r2 _ R2 (by simp [mkS, upd]) (fun k h1 h2 => by
      have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp [mkS, upd, ne 30#5 (by decide), ne 29#5 (by decide), ne 19#5 (by decide),
        ne 2#5 (by decide), ne 0#5 (by decide)]) rfl
    -- the store of `taglen` into the parameters
    have W1 := final_store hpm1 N1
    have W2 := final_store hpm2 N2
    clear N1 N2
    rw [← mkS_self f1, ← mkS_self f2, p1, p2, s1, s2]
    generalize f1.regs.regs = u1 at k1 ⊢
    generalize f2.regs.regs = u2 at k2 ⊢
    generalize f1.mem = z1 at W1 G1 ⊢
    generalize f2.mem = z2 at W2 G2 ⊢
    generalize f1.pstate = qs1
    generalize f2.pstate = qs2
    generalize f1.vregs.regs = w1
    generalize f2.vregs.regs = w2
    -- mov x1, #16
    refine rstepS hc g1 g2 hP G1 G2 sl_final 10 0x1030c 0xd2800201#32
      (.moveWide .W64 .MOVZ (.gpr 1#5) 0x10#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 1#5 (by decide), ex_movz64 1#5 (by decide), pc4,
      show BitVec.zeroExtend 64 (16#16) = 16#64 from rfl]
    -- mov w0, #1
    refine rstepS hc g1 g2 hP G1 G2 sl_final 11 0x10310 0x52800020#32
      (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz32' 0#5 (by decide), ex_movz32' 0#5 (by decide), pc4]
    -- str x1, [x19, #24]
    refine rstepC hc g1 g2 hP G1 G2 sl_final 12 0x10314 0xf9000e61#32
      (.str .X64 (.gpr 1#5) (.Offset (.gpr 19#5) 0x18#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) (by simp [leakedValues, evalAddrMode, upd, k1.1, k2.1]) ?_
    rw [ex_str64_gpr 1#5 19#5 (by decide) (by decide) _
        (by simp only [upd_apply, BitVec.reduceEq, if_false, k1.1]; exact W1.1),
      ex_str64_gpr 1#5 19#5 (by decide) (by decide) _
        (by simp only [upd_apply, BitVec.reduceEq, if_false, k2.1]; exact W2.1), pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, k1.1, k2.1]
    intro H1 H2
    rw [mkS_mem] at H1 H2
    have P1' := W1.2
    have P2' := W2.2
    generalize z1.write64 (r1 0#5 + 0x18#64) 16#64 = y1 at P1' H1 ⊢
    generalize z2.write64 (r1 0#5 + 0x18#64) 16#64 = y2 at P2' H2 ⊢
    have D1 := final_saved' P1'
    have D2 := final_saved' P2'
    -- ldr x19, [sp, #16]
    refine rstepS hc g1 g2 hP H1 H2 sl_final 13 0x10318 0xf9400bf3#32
      (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 0x10#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_ldr64_sp 19#5 (by decide) _ hal' (by rw [a16]; exact D1.2.2.2),
      ex_ldr64_sp 19#5 (by decide) _ hal' (by rw [a16]; exact D2.2.2.2), pc4, a16, D1.2.2.1,
      D2.2.2.1]
    -- ldp x29, x30, [sp], #32
    refine rstepS hc g1 g2 hP H1 H2 sl_final 14 0x1031c 0xa8c27bfd#32
      (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' D1.1.2
        (by rw [a8]; exact D1.2.1.2),
      ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' D2.1.2
        (by rw [a8]; exact D2.2.1.2),
      pc4, a8, D1.1.1, D1.2.1.1, D2.1.1, D2.2.1.1, show sp - 32#64 + 32#64 = sp by bv_omega]
    refine rstepS hc g1 g2 hP H1 H2 sl_final 15 0x10320 0xd50323bf#32 (.hint 0x1d#7) (by rfl)
      (by decide) (by decide +kernel) (by rfl) rfl ?_
    rw [ex_hint, ex_hint, pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_final 16 0x10324 0xd2800001#32
      (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 1#5 (by decide), ex_movz64 1#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_final 17 0x10328 0xd2800002#32
      (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 2#5 (by decide), ex_movz64 2#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_final 18 0x1032c 0xd2800010#32
      (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 16#5 (by decide), ex_movz64 16#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_final 19 0x10330 0xd2800011#32
      (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) (by rfl) (by decide) (by decide +kernel)
      (by rfl) rfl ?_
    rw [ex_movz64 17#5 (by decide), ex_movz64 17#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_final 20 0x10334 0xd65f03c0#32 (.ret (.gpr 30#5)) (by rfl)
      (by decide) (by decide +kernel) (by rfl) rfl ?_
    rw [ex_ret, ex_ret]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    have B1 := final_back hE1 P1'
    have B2 := final_back hE2 P2'
    have hpubE' := engPub_update hE1.1 hE2.1 hpubE B1.1.1 B2.1.1 hcpub
    refine hk _ _ (final_ret hr1 hspp g1 H1 (by simp [upd]) (by simp [upd]) (fun k h1 h2 => ?_))
      (final_ret hr2 (hsp.symm.trans hspp) g2 H2 (by simp [upd]) (by simp [upd])
        (fun k h1 h2 => ?_))
      ⟨finTaglen pm1, finTaglen pm2, cb1 ++ eb1.drop 448, cb2 ++ eb2.drop 448, tg1, tg2, hpubE',
        finTaglen_length pm1 hpm1, finTaglen_length pm2 hpm2, finTaglen_encBit pm1 hpm1,
        finTaglen_encBit pm2 hpm2, by rw [henc, if_pos rfl]; exact finTaglen_taglen pm1 hpm1,
        by rw [henc2, if_pos rfl]; exact finTaglen_taglen pm2 hpm2, hu1.trans ht1, hu2.trans ht2,
        ?_, ?_⟩
    · have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp only [upd_apply, if_neg (ne 17#5 (by decide)), if_neg (ne 16#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide)),
        if_neg (ne 30#5 (by decide)), if_neg (ne 29#5 (by decide)), if_neg (ne 19#5 (by decide))]
      exact k1.2 k h1 h2
    · have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp only [upd_apply, if_neg (ne 17#5 (by decide)), if_neg (ne 16#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide)),
        if_neg (ne 30#5 (by decide)), if_neg (ne 29#5 (by decide)), if_neg (ne 19#5 (by decide))]
      exact k2.2 k h1 h2
    · rw [region_frame c1 4256 rfl (by omega) (by omega), e10, e11, hr1, hspp]
      unfold finalTagBack
      rw [henc, if_pos rfl]
      exact B1.2
    · rw [region_frame c2 4256 rfl (by omega) (by omega), e20, e21, hr2, ← hsp, hspp, a0, a1]
      unfold finalTagBack
      rw [henc2, if_pos rfl]
      exact B2.2

/-- `ossl_gcm_cipher_final` is constant-time (the mission's conjunct), given the relational
contracts of `CRYPTO_gcm128_tag` and `CRYPTO_gcm128_finish`. -/
theorem final_ct (htag : ∀ pl ex, EnvOk pl ex → TagCall2 pl ex 0xf8a4)
    (hfin : ∀ pl ex, EnvOk pl ex → FinishCall2 pl ex 0xf72c) :
    ctPublicCallOk "ossl_gcm_cipher_final" 2 provFinalPre provFinalPub provFinalPost :=
  ⟨by unfold lib opensslDebianAesGcmCtLib; decide +kernel,
    ctCallOk_of_call 0x102e4 2 (by decide +kernel) (by decide +kernel)
      fun pl ex hE => final_call hE (htag pl ex hE) (hfin pl ex hE)⟩

end AesCtGoal
end

section
/-! # Piece: `ossl_gcm_cipher_final` from the milestones on `CRYPTO_gcm128_tag` and `_finish` -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw

theorem piece_final :
    ctPublicCallOk "ossl_gcm_cipher_final" 2 provFinalPre provFinalPub provFinalPost :=
  final_ct
    (fun pl ex hE => callCT_of_bundle (name := "CRYPTO_gcm128_tag") (by decide)
      (ctPublicCallOk_CRYPTO_gcm128_api.2.2.2.2.2.2.2.2.2.2 pl ex hE))
    (fun pl ex hE => callCT_of_bundle (name := "CRYPTO_gcm128_finish") (by decide)
      (ctPublicCallOk_CRYPTO_gcm128_api.2.2.2.2.2.2.2.1.2.2 pl ex hE))

end AesCtGoal
end

open AesGcmDebianCt Arm64 Arm64.Obj in
theorem solution : type_of% @AesCtGoal.piece_final := @AesCtGoal.piece_final
