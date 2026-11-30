-- Prove2me | solution 1 for AesGcmDebianCt.ctCallOk_generic_aes_gcm_cipher_update
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:43:51.346722+00:00
-- url     : https://prove2.me/submissions/2c68d949-8b58-4751-a078-667b2e07f19b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Theorems.hex_bf.hex_3d.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_api
import Theorems.hex_43.hex_c9.Thm_AesGcmDebianCt_ctPublicCallOk_armv8_aes_gcm_encrypt_decrypt_returns_len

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
theorem pointsToBytesRO_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ᵣ (b :: bs)) = (a ↦₈ᵣ b) ∗ ((a + 1#64) ↦ᵣ bs) := rfl
theorem pointsToBytesRO_nil (a : BitVec 64) : (a ↦ᵣ ([] : List (BitVec 8))) = emp := rfl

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

theorem pointsToBytesRO_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ᵣ (xs ++ ys)) = (a ↦ᵣ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ᵣ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytesRO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytesRO_cons, pointsToBytesRO_cons, ih, sepConj_assoc]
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
theorem gotLocal {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    GotLocalRelaxed pl := h.2.1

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

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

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

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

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
theorem hi_cmp (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h]; omega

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

theorem decode_ldr64 (w : BitVec 32) (hK : w &&& 0xffc00000#32 = 0xf9400000#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
        (((w.extractLsb' 10 12).zeroExtend 64) <<< 3))) := by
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
  have e30 : BitVec.extractLsb' 30 2 w = 3#2 := by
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

theorem ldrToAdd_class (A : BitVec 32) :
    ldrToAddWord A &&& 0xffc00000#32 = 0x91000000#32 ∧
      (ldrToAddWord A).extractLsb' 0 5 = A.extractLsb' 0 5 ∧
      (ldrToAddWord A).extractLsb' 5 5 = A.extractLsb' 5 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ldrToAddWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp

theorem decode_ldrLo12 {A : BitVec 32} (hA : A &&& 0xffc00000#32 = 0xf9400000#32) (Tg : BitVec 64)
    (hal : Lo12Aligned 3 Tg) :
    decode (lo12Word 3 A Tg) =
      some (.ldr .W64 .X64 false (Reg.fromZRBits (A.extractLsb' 0 5))
        (.Offset (Reg.fromSPBits (A.extractLsb' 5 5)) (Tg &&& 0xfff#64))) := by
  have hb := fun i => (show (A.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hA])
  have hm : lo12Word 3 A Tg &&& 0xffc00000#32 = 0xf9400000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have r0 : (lo12Word 3 A Tg).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 3 A Tg).extractLsb' 5 5 = A.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have himm : ((lo12Word 3 A Tg).extractLsb' 10 12).zeroExtend 64 <<< 3 = Tg &&& 0xfff#64 := by
    have hz : ∀ i, i < 3 → Tg.getLsbD i = false := by
      intro i hi
      have := congrArg (fun x => x.getLsbD i) hal
      simp only [lo12AlignMask, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
      interval_cases i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      exact hz _ (by omega)
  rw [decode_ldr64 _ hm, r0, r5, himm]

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

/-- The two relocated instructions of a GOT access, in the linker's three shapes. -/
theorem got_site {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧
    (pl.relax off = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some .nop ∧
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.adr false (.gpr n) (T.target pl r1 - (pl.base + BitVec.ofNat 64 (off + 4))))) ∧
    (pl.relax off = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
        some (.adr true (.gpr n)
          (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)))) ∧
    (pl.relax off = false → pl.relax (off + 4) = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.addSubImm .W64 .ADD (.gpr n) (.gpr n) ((T.target pl r1).extractLsb' 0 12) false)) ∧
    (pl.relax off = false → pl.relax (off + 4) = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.ldr .W64 .X64 false (.gpr n)
          (.Offset (.gpr n) (T.target pl r1 &&& 0xfff#64)))) := by
  have hg' := hg
  unfold CodeBlock.gotPairAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, a1⟩, a2⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0xf9400000#32 := by simpa [isLdr64UnsignedWord] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, hr2⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, a1, a2]
  have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
    intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have nr1 : T.relaxableAt off = false := by
    unfold CodeBlock.relaxableAt; rw [h1, h2]; simp [k1]
  have x1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [nr1]; rfl
  have x2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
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
  have gprev : (decide (4 ≤ off) && (T.gotPairAt (off - 4) && pl.relax (off - 4))) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have gprev' : (decide (4 ≤ off) && T.gotPairAt (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have g1 : r1.kind.isGotOrTlsIe = true := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = true := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [x1, hprev, g1, hnu, ht1, hw1, hg, Bool.and_assoc, gprev, gprev', Bool.true_and,
      Bool.false_eq_true, if_false, Bool.true_or, Bool.or_false]
    cases pl.relax off
    · simp only [Bool.false_eq_true, if_false]; rw [k1]; rfl
    · simp only [if_true]; rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) =
      if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else if pl.relax (off + 4) then lo12Word 0 (ldrToAddWord w2) (T.target pl r1)
      else lo12Word 3 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [x2, e4, d4, x1, g2, hnu, ht2, tt, hw2, hg, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.false_eq_true, if_false, Bool.or_true]
    cases pl.relax off
    · cases pl.relax (off + 4)
      · simp only [Bool.false_eq_true, if_false]; rw [k2]; rfl
      · simp only [Bool.false_eq_true, if_false, if_true]; rw [k2]; rfl
    · simp only [if_true]
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  refine ⟨hn, fun c1 => ?_, fun c1 => ?_, fun c1 c2 => ?_, fun c1 c2 => ?_⟩
  · simp only [c1, if_true] at f1 f2
    rw [decode_nopWord] at f1
    have hrg : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, Bool.and_self, if_true] at hr2
      exact hr2
    rw [decode_adrRelaxed _ hrg, rd2, fromZR_ne hn] at f2
    exact ⟨f1, f2⟩
  · simp only [c1, Bool.false_eq_true, if_false] at f1
    have hrg : AdrpInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
      rw [ht1, k1] at hr1
      simp only [CodeBlock.relocInRange, c1, Bool.and_false, Bool.false_eq_true, if_false] at hr1
      exact hr1
    rw [f1, decode_adrp cA hrg, hrd, fromZR_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false, if_true] at f2
    obtain ⟨q1, q2, q3⟩ := ldrToAdd_class w2
    rw [f2, decode_addLo12 q1, q2, q3, rd2, rn2, fromSP_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false] at f2
    have hrg : Lo12Aligned 3 (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, c2, Bool.and_false,
        Bool.false_eq_true, if_false] at hr2
      exact hr2
    rw [f2, decode_ldrLo12 cB _ hrg, rd2, rn2, fromZR_ne hn, fromSP_ne hn]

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

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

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

end AesGcmCtFw

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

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

theorem oe_congr {s₁ s₂ t₁ t₂ : State} (e1 : s₁ = t₁) (e2 : s₂ = t₂)
    (h : ObsEquiv p ar stop₁ stop₂ t₁ t₂) : ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  subst e1 e2; exact h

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

/-- A register index below `n`. -/
theorem argsEq_of_lt {n : Nat} {c₁ c₂ : State} (hn : n ≤ 32)
    (h : ∀ i < n, c₁.regs.regs (BitVec.ofNat 5 i) = c₂.regs.regs (BitVec.ofNat 5 i)) :
    ArgsEq n c₁ c₂ := by
  intro k hk
  have := h k.toNat hk
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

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

/-- `rstep` for an unrelocated instruction of a code slice. -/
theorem rstepS (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL1 : (P pl ex).CodeLoaded m1)
    (hCL2 : (P pl ex).CodeLoaded m2)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[k]? = some w) (hoff : off = F + 4 * k ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) :=
  rstep hc h1 h2 (fetch_slice hP hCL1 S k off hw hoff hr hd)
    (fetch_slice hP hCL2 S k off hw hoff hr hd) hl h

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
/-! `generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]`: text offsets `0xff40`–`0x101a4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_generic_aes_gcm_cipher_update : List (BitVec 32) := [0xd503233f#32, 0xa9bc7bfd#32, 0x910003fd#32, 0xa90153f3#32, 0xaa0003f3#32, 0xaa0203f4#32,
  0xa9025bf5#32, 0xaa0303f5#32, 0xaa0103f6#32, 0x39415000#32, 0xf9415e64#32, 0x36000540#32,
  0xb4001064#32, 0xa90363f7#32, 0xf107fc5f#32, 0x540009e9#32, 0x90000002#32, 0xf9400042#32,
  0x90000000#32, 0xf9400000#32, 0xeb02009f#32, 0xfa401084#32, 0x54000901#32, 0xf9413262#32,
  0x9103e277#32, 0x90000000#32, 0xf9400000#32, 0xeb00005f#32, 0x54000861#32, 0xb9427278#32,
  0xaa0303e2#32, 0xaa1703e0#32, 0x4b1803f8#32, 0x92400f18#32, 0xaa1803e3#32, 0x94000000#32,
  0x35000e40#32, 0xf9414263#32, 0x8b1802a1#32, 0xcb180282#32, 0x8b1802c0#32, 0xaa1703e4#32,
  0x9104e265#32, 0x94000000#32, 0x8b000318#32, 0xf9409a61#32, 0x8b1802d6#32, 0xf9415e64#32,
  0x8b000021#32, 0x8b1802b5#32, 0xcb180294#32, 0xf9009a61#32, 0x1400002b#32, 0xb4000a64#32,
  0xa90363f7#32, 0xf107fc5f#32, 0x54000769#32, 0x90000002#32, 0xf9400042#32, 0x90000000#32,
  0xf9400000#32, 0xeb02009f#32, 0xfa401084#32, 0x54000681#32, 0xf9413262#32, 0x9103e277#32,
  0x90000000#32, 0xf9400000#32, 0xeb00005f#32, 0x540005e1#32, 0xb9427278#32, 0xaa0303e2#32,
  0xaa1703e0#32, 0x4b1803f8#32, 0x92400f18#32, 0xaa1803e3#32, 0x94000000#32, 0x35000920#32,
  0xf9414263#32, 0x8b1802a1#32, 0xcb180282#32, 0x8b1802c0#32, 0xaa1703e4#32, 0x9104e265#32,
  0x94000000#32, 0x8b000318#32, 0xf9409a61#32, 0x8b1802d6#32, 0xf9415e64#32, 0x8b000021#32,
  0x8b1802b5#32, 0xcb180294#32, 0xf9009a61#32, 0x14000017#32, 0x9103e277#32, 0xaa1703e0#32,
  0xaa1403e3#32, 0xaa1503e2#32, 0xaa1603e1#32, 0x94000000#32, 0x7100001f#32, 0xa94363f7#32,
  0x1a9f17e0#32, 0xa94153f3#32, 0xa9425bf5#32, 0xa8c47bfd#32, 0xd50323bf#32, 0xd2800001#32,
  0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800010#32, 0xd2800011#32,
  0xd65f03c0#32, 0x9103e277#32, 0xaa1403e3#32, 0xaa1503e2#32, 0xaa1603e1#32, 0xaa1703e0#32,
  0x94000000#32, 0x7100001f#32, 0xa94363f7#32, 0x1a9f17e0#32, 0xa94153f3#32, 0xa9425bf5#32,
  0xa8c47bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32,
  0xd2800005#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xaa0203e3#32, 0x9103e260#32,
  0xaa1503e2#32, 0x94000000#32, 0x7100001f#32, 0x1a9f17e0#32, 0x17ffffd9#32, 0xaa0203e3#32,
  0x9103e260#32, 0xaa1503e2#32, 0x94000000#32, 0x7100001f#32, 0x1a9f17e0#32, 0x17ffffd2#32,
  0xa94363f7#32, 0x52800000#32, 0x17ffffcf#32]

theorem s_generic_aes_gcm_cipher_update : Slice 0xff40 w_generic_aes_gcm_cipher_update := by unfold Slice w_generic_aes_gcm_cipher_update; decide +kernel

end AesGcmCtFw
end

section
/-! # `generic_aes_gcm_cipher_update` on two runs: fetching, GOT pairs, calls, extra instructions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtUpd

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw

/-- The address of instruction `k` of the function. -/
def at_ (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (65344 + 4 * k)

theorem at_succ (pl : Placement) (k : Nat) : at_ pl k + 4#64 = at_ pl (k + 1) := by
  unfold at_
  rw [show 65344 + 4 * (k + 1) = (65344 + 4 * k) + 4 by omega, BitVec.ofNat_add (65344 + 4 * k) 4,
    BitVec.add_assoc]

theorem at_add (pl : Placement) (k j : Nat) (off : BitVec 64) (h : off = BitVec.ofNat 64 (4 * j)) :
    at_ pl k + off = at_ pl (k + j) := by
  subst h
  unfold at_
  rw [show 65344 + 4 * (k + j) = (65344 + 4 * k) + 4 * j by omega,
    BitVec.ofNat_add (65344 + 4 * k) (4 * j), BitVec.add_assoc]

/-- The instructions that carry a relocation. -/
def relIdx : List Nat :=
  [16, 17, 18, 19, 25, 26, 35, 43, 57, 58, 59, 60, 66, 67, 76, 84, 99, 120, 139, 146]

theorem reloc_free : ∀ k < 153, k ∉ relIdx → T.relocAt? (65344 + 4 * k) = none := by
  decide +kernel

abbrev W : List (BitVec 32) := w_generic_aes_gcm_cipher_update

theorem sl : Slice 65344 W := s_generic_aes_gcm_cipher_update

theorem wordAt_i (k : Nat) (w : BitVec 32) (hw : W[k]? = some w) :
    T.wordAt (65344 + 4 * k) = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  show opensslDebianAesGcmCtText.wordAt (65344 + 4 * k) = w
  rw [wordAt_of_slice sl k hi, e]

section
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}
  (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {sp : BitVec 64}
  {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
  {v1 v2 : BitVec 5 → BitVec 128} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
  (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL1 : (P pl ex).CodeLoaded m1)
  (hCL2 : (P pl ex).CodeLoaded m2)
include hc h1 h2 hP hCL1 hCL2

/-- Both runs execute the unrelocated instruction `k`. -/
theorem st (k : Nat) (w : BitVec 32) (ins : Instr) (hw : W[k]? = some w)
    (hr : k < 153 ∧ k ∉ relIdx) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (at_ pl k) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (at_ pl k) r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s1 (at_ pl k) r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s2 (at_ pl k) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl k) r1 sp ps1 m1 v1) (mkS s2 (at_ pl k) r2 sp ps2 m2 v2) :=
  rstepS hc h1 h2 hP hCL1 hCL2 sl k (65344 + 4 * k) w ins hw
    ⟨rfl, by omega, by omega⟩ (reloc_free k hr.1 hr.2) hd hl h

/-- `st` for a store: the continuation also gets the code still loaded. -/
theorem stC (k : Nat) (w : BitVec 32) (ins : Instr) (hw : W[k]? = some w)
    (hr : k < 153 ∧ k ∉ relIdx) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (at_ pl k) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (at_ pl k) r2 sp ps2 m2 v2))
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (at_ pl k) r1 sp ps1 m1 v1)).mem →
      (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (at_ pl k) r2 sp ps2 m2 v2)).mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂
        (execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s1 (at_ pl k) r1 sp ps1 m1 v1))
        (execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s2 (at_ pl k) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl k) r1 sp ps1 m1 v1) (mkS s2 (at_ pl k) r2 sp ps2 m2 v2) :=
  rstepC hc h1 h2 hP hCL1 hCL2 sl k (65344 + 4 * k) w ins hw
    ⟨rfl, by omega, by omega⟩ (reloc_free k hr.1 hr.2) hd hl h

end

/-! ## GOT accesses to functions of the block, and calls -/

/-- The relocations of a GOT access to `sym` at `off`. -/
def gotChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some _ => (r1.kind == .adrGotPage) && (r1.sym == sym) && (r1.addend == 0)
  | _, _ => false

/-- The relocation half of `gotPairAt` at `off`. -/
def gotRel (off : Nat) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some r2 => (r1.kind == .adrGotPage) && (r2.kind == .ld64GotLo12Nc) &&
      (r1.sym == r2.sym) && (r1.addend == 0) && (r2.addend == 0)
  | _, _ => false

/-- The word half of `gotPairAt`. -/
def gotWords (w1 w2 : BitVec 32) : Bool :=
  isAdrpWord w1 && isLdr64UnsignedWord w2 && ((w1 &&& 0x1f#32) == (w2 &&& 0x1f#32)) &&
    (((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32)) && ((w1 &&& 0x1f#32) != 0x1f#32)

theorem gotPair_ofW {k : Nat} {w1 w2 : BitVec 32} (hr : gotRel (65344 + 4 * k) = true)
    (hw1 : W[k]? = some w1) (hw2 : W[k + 1]? = some w2) (h : gotWords w1 w2 = true) :
    T.gotPairAt (65344 + 4 * k) = true := by
  have e1 := wordAt_i k w1 hw1
  have e2 : T.wordAt (65344 + 4 * k + 4) = w2 := wordAt_i (k + 1) w2 hw2
  unfold gotRel at hr
  unfold CodeBlock.gotPairAt
  unfold gotWords at h
  split at hr
  · rename_i r1 r2 h1 h2
    rw [h1, h2]
    simp only [Bool.and_eq_true] at hr h ⊢
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hr
    obtain ⟨⟨⟨⟨f, g⟩, i'⟩, j⟩, k'⟩ := h
    rw [e1, e2]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i'⟩, j⟩, k'⟩
  · cases hr

/-- Both runs load the address of the function `sym` of the block (offset `o`) by a relaxed GOT
pair at instruction `k`. -/
theorem oe_got {pl : Placement} {ex : String → Option (State → State)}
    {stop₁ stop₂ : State → Prop} (hc : StopCompat stop₁ stop₂) (hE : EnvOk pl ex)
    {k o : Nat} {sym : String} {n : BitVec 5} {w1 w2 : BitVec 32}
    (hk : gotChk (65344 + 4 * k) sym = true) (hg : gotRel (65344 + 4 * k) = true)
    (hsym : lookup sym opensslDebianAesGcmCtText.symbols = some o)
    (hmem : sym ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst)
    (hw1 : W[k]? = some w1) (hw2 : W[k + 1]? = some w2) (hww : gotWords w1 w2 = true)
    (hrd : w1.extractLsb' 0 5 = n)
    {s1 s2 : State} {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState}
    {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hCL1 : (P pl ex).CodeLoaded m1) (hCL2 : (P pl ex).CodeLoaded m2)
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 2)) (upd r1 n (pl.base + BitVec.ofNat 64 o)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 2)) (upd r2 n (pl.base + BitVec.ofNat 64 o)) sp ps2 m2 v2)) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl k) r1 sp ps1 m1 v1) (mkS s2 (at_ pl k) r2 sp ps2 m2 v2) := by
  have hP := placeable hE
  have hgp := gotPair_ofW hg hw1 hw2 hww
  have hw1' := wordAt_i k w1 hw1
  have hw2' : T.wordAt (65344 + 4 * k + 4) = w2 := wordAt_i (k + 1) w2 hw2
  unfold gotChk at hk
  split at hk
  case h_2 => cases hk
  rename_i q1 q2 e1 e2
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨kk, es⟩, ea⟩ := hk
  have hd : gotDirect pl (65344 + 4 * k) = true := by
    have := gotLocal hE q1 (reloc_mem e1) kk (by rw [es]; exact hmem)
    rwa [reloc_off e1] at this
  have ht : T.target pl q1 = pl.base + BitVec.ofNat 64 o := target_symbol es ea hsym
  obtain ⟨hn, a1, a2, a3, _⟩ := got_site (ex := ex) hP hCL1 e1 e2 hgp hw1' hw2' hrd
  obtain ⟨_, b1, b2, b3, _⟩ := got_site (ex := ex) hP hCL2 e1 e2 hgp hw1' hw2' hrd
  have p1 : pl.base + BitVec.ofNat 64 (65344 + 4 * k) + 4#64 =
      pl.base + BitVec.ofNat 64 (65344 + 4 * k + 4) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add (65344 + 4 * k) 4]
  have p2 : pl.base + BitVec.ofNat 64 (65344 + 4 * k + 4) + 4#64 = at_ pl (k + 2) := by
    unfold at_
    rw [BitVec.add_assoc, show 65344 + 4 * (k + 2) = (65344 + 4 * k + 4) + 4 by omega,
      BitVec.ofNat_add (65344 + 4 * k + 4) 4]
  show ObsEquiv (P pl ex) arity stop₁ stop₂
    (mkS s1 (pl.base + BitVec.ofNat 64 (65344 + 4 * k)) r1 sp ps1 m1 v1)
    (mkS s2 (pl.base + BitVec.ofNat 64 (65344 + 4 * k)) r2 sp ps2 m2 v2)
  cases c1 : pl.relax (65344 + 4 * k)
  · have c2 : pl.relax (65344 + 4 * k + 4) = true := by
      simpa [gotDirect, c1] using hd
    refine rstep hc h1 h2 (a2 c1) (b2 c1) rfl ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, p1]
    refine rstep hc h1 h2 (a3 c1 c2) (b3 c1 c2) rfl ?_
    rw [ex_add_imm _ _ hn hn, ex_add_imm _ _ hn hn, upd_upd, upd_upd, upd_same, upd_same, p2]
    have e : pageOf (pl.base + BitVec.ofNat 64 (65344 + 4 * k)) +
        (pageOf (T.target pl q1) - pageOf (pl.base + BitVec.ofNat 64 (65344 + 4 * k))) +
        ((T.target pl q1).extractLsb' 0 12).zeroExtend 64 = T.target pl q1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e, ht]
    exact h
  · obtain ⟨f1, f2⟩ := a1 c1
    obtain ⟨g1, g2⟩ := b1 c1
    refine rstep hc h1 h2 f1 g1 rfl ?_
    rw [ex_nop, ex_nop, p1]
    refine rstep hc h1 h2 f2 g2 rfl ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), p2,
      BitVec.add_comm (pl.base + _), BitVec.sub_add_cancel, ht]
    exact h

/-- The relocation of a `bl sym` at `off`. -/
def blChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off with
  | some r => (r.kind == .call26) && (r.sym == sym) && (r.addend == 0) && (T.b2bNext? r).isNone
  | none => false

/-- Both runs call the function `sym` of the block (offset `o`) at instruction `k`. -/
theorem oe_bl {pl : Placement} {ex : String → Option (State → State)}
    {stop₁ stop₂ : State → Prop} (hc : StopCompat stop₁ stop₂)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) {k o : Nat} {sym : String}
    (hk : blChk (65344 + 4 * k) sym = true)
    (hsym : lookup sym opensslDebianAesGcmCtText.symbols = some o)
    (hw : W[k]? = some 0x94000000#32)
    {s1 s2 : State} {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState}
    {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hCL1 : (P pl ex).CodeLoaded m1) (hCL2 : (P pl ex).CodeLoaded m2)
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 o) (upd r1 30#5 (at_ pl (k + 1))) sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 o) (upd r2 30#5 (at_ pl (k + 1))) sp ps2 m2 v2)) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl k) r1 sp ps1 m1 v1) (mkS s2 (at_ pl k) r2 sp ps2 m2 v2) := by
  unfold blChk at hk
  split at hk
  case h_2 => cases hk
  rename_i q hq
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hk
  obtain ⟨⟨⟨kk, es⟩, ea⟩, hb⟩ := hk
  have f1 := fetch_bl (ex := ex) hP hCL1 hq kk hb (wordAt_i k _ hw)
  have f2 := fetch_bl (ex := ex) hP hCL2 hq kk hb (wordAt_i k _ hw)
  refine rstep hc h1 h2 f1 f2 rfl ?_
  rw [ex_bl, ex_bl, target_symbol es ea hsym,
    show pl.base + BitVec.ofNat 64 (65344 + 4 * k) = at_ pl k from rfl, add_sub_self', at_succ]
  exact h

/-! ## The remaining instruction shapes -/

section exec
variable (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
  (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)

/-- `ccmp xn, xm, #0100, ne` after `cmp xn, xk`. -/
theorem ex_ccmp (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condCompareReg .W64 true (.gpr n) (.gpr k) 0x4#4 .NE)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds .NE ps then (AddWithCarry64 (r n) (~~~(r k)) true).2
          else PState.ofBits4 0x4#4) m v := by
  cases h : ConditionHolds .NE ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, hk, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_neg32 (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((0#32 - (r k).truncate 32).zeroExtend 64)) sp ps m v := by
  have e : ∀ y : BitVec 32, (AddWithCarry32 0#32 (~~~y) true).1 = 0#32 - y := by
    intro y
    simp only [AddWithCarry32, if_true]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := y.isLt
    omega
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, e, hd, hk]

theorem ex_cbnz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + 4#64 else pc + off) r sp ps m v := by
  have e : BitVec.setWidth 64 (BitVec.setWidth 32 (r t)) = 0#64 ↔ (r t).truncate 32 = 0#32 := by
    constructor
    · intro h
      have := congrArg (BitVec.setWidth 32) h
      simpa using this
    · intro h
      rw [BitVec.truncate_eq_setWidth] at h; rw [h]; rfl
  by_cases h : (r t).truncate 32 = 0#32
  · have h' := e.mpr h
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, h, h']
  · have h' : ¬ BitVec.setWidth 64 (BitVec.setWidth 32 (r t)) = 0#64 := fun x => h (e.mp x)
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, h, h']

theorem ex_cmpw0 (n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) 0x000#12 false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry32 ((r n).truncate 32) (~~~(0#32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, hn]

end exec

end AesGcmCtUpd
end

section
/-! # Splitting the buffers and the context, and the context's public bytes -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtUpd

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

/-! ## Input and output buffers -/

theorem pure_pair (P Q : Prop) (hPQ : P ↔ Q) (X Y : SepProp) :
    (⌜P⌝ ∗ (X ∗ Y)) = (⌜P⌝ ∗ X) ∗ (⌜Q⌝ ∗ Y) := by
  by_cases h : P
  · rw [pure_sepConj_eq P h, pure_sepConj_eq P h, pure_sepConj_eq Q (hPQ.mp h)]
  · ext k
    rw [pure_sepConj_holds, sepConj_assoc, pure_sepConj_holds]
    simp [h]

theorem ioPre_append (io : Option Bool) (i o : BitVec 64) (a b oa ob : List (BitVec 8))
    (h : oa.length = a.length) (k : Nat) (hk : k = a.length) :
    ioPre io i o (a ++ b) (oa ++ ob) =
      ioPre io i o a oa ∗ ioPre io (i + BitVec.ofNat 64 k) (o + BitVec.ofNat 64 k) b ob := by
  subst hk
  cases io with
  | none =>
    simp only [ioPre]
    rw [pointsToBytes_append]
    refine pure_pair _ _ ⟨fun e => by rw [e], fun e => ?_⟩ _ _
    exact (BitVec.add_left_inj _).mp e
  | some ro =>
    cases ro <;> simp only [ioPre, bytesIn, if_true, if_false, Bool.false_eq_true] <;>
      simp only [pointsToBytes_append, pointsToBytesRO_append, h] <;> ac_rfl

theorem ioPost_append (io : Option Bool) (i o : BitVec 64) (a b ya yb : List (BitVec 8))
    (h : ya.length = a.length) (k : Nat) (hk : k = a.length) :
    ioPost io i o (a ++ b) (ya ++ yb) =
      ioPost io i o a ya ∗ ioPost io (i + BitVec.ofNat 64 k) (o + BitVec.ofNat 64 k) b yb := by
  subst hk
  cases io with
  | none => simp only [ioPost]; rw [pointsToBytes_append, h]
  | some ro =>
    cases ro <;> simp only [ioPost, bytesIn, if_true, if_false, Bool.false_eq_true] <;>
      simp only [pointsToBytes_append, pointsToBytesRO_append, h] <;> ac_rfl

theorem ioPost_nil (io : Option Bool) (i o : BitVec 64) : ioPost io i o [] [] = emp := by
  cases io with
  | none => rfl
  | some ro =>
    cases ro <;> simp only [ioPost, bytesIn, if_true, if_false, Bool.false_eq_true,
      pointsToBytes_nil, pointsToBytesRO_nil, emp_sepConj]

/-- Memory not yet processed can be handed back as output. -/
theorem ioPre_done {m : Memory} {io : Option Bool} {i o : BitVec 64} {x oo : List (BitVec 8)}
    {F : SepProp} (h : m ⊨ ioPre io i o x oo ∗ F) (hl : oo.length = x.length) :
    ∃ y : List (BitVec 8), y.length = x.length ∧ m ⊨ ioPost io i o x y ∗ F := by
  cases io with
  | none =>
    simp only [ioPre] at h
    rw [sepConj_assoc, sat_pure_sep] at h
    exact ⟨x, rfl, h.2⟩
  | some ro =>
    refine ⟨oo, hl, ?_⟩
    simpa only [ioPre, ioPost] using h

/-- Progress through the buffers: the first `k` bytes processed (output `y`), the rest not. -/
def prog (io : Option Bool) (i o : BitVec 64) (x oo : List (BitVec 8)) (k : Nat)
    (y : List (BitVec 8)) : SepProp :=
  ioPost io i o (x.take k) y ∗
    ioPre io (i + BitVec.ofNat 64 k) (o + BitVec.ofNat 64 k) (x.drop k) (oo.drop k)

theorem prog_zero (io : Option Bool) (i o : BitVec 64) (x oo : List (BitVec 8)) :
    prog io i o x oo 0 [] = ioPre io i o x oo := by
  unfold prog
  simp [ioPost_nil, emp_sepConj]

/-- The next `j` bytes, taken out of the unprocessed part. -/
theorem prog_split (io : Option Bool) (i o : BitVec 64) (x oo : List (BitVec 8)) (k j : Nat)
    (y : List (BitVec 8)) (hl : oo.length = x.length) (h : k + j ≤ x.length) :
    prog io i o x oo k y = ioPost io i o (x.take k) y ∗
      ioPre io (i + BitVec.ofNat 64 k) (o + BitVec.ofNat 64 k) ((x.drop k).take j)
        ((oo.drop k).take j) ∗
      ioPre io (i + BitVec.ofNat 64 (k + j)) (o + BitVec.ofNat 64 (k + j)) (x.drop (k + j))
        (oo.drop (k + j)) := by
  unfold prog
  congr 1
  conv => lhs; rw [← List.take_append_drop j (x.drop k), ← List.take_append_drop j (oo.drop k)]
  rw [ioPre_append _ _ _ _ _ _ _ (by simp; omega) j (by simp; omega), add_add_ofNat,
    add_add_ofNat, List.drop_drop, List.drop_drop]

/-- After the next `j` bytes are processed. -/
theorem prog_join (io : Option Bool) (i o : BitVec 64) (x : List (BitVec 8)) (k j : Nat)
    (y y' : List (BitVec 8)) (hy : y.length = k) (h : k + j ≤ x.length) :
    ioPost io i o (x.take (k + j)) (y ++ y') = ioPost io i o (x.take k) y ∗
      ioPost io (i + BitVec.ofNat 64 k) (o + BitVec.ofNat 64 k) ((x.drop k).take j) y' := by
  rw [List.take_add, ioPost_append _ _ _ _ _ _ _ (by simp; omega) k (by simp; omega)]

/-- Wherever the function stops, the whole buffers come back. -/
theorem prog_done {m : Memory} {io : Option Bool} {i o : BitVec 64} {x oo : List (BitVec 8)}
    {k : Nat} {y : List (BitVec 8)} {F : SepProp} (h : m ⊨ prog io i o x oo k y ∗ F)
    (hl : oo.length = x.length) (hk : k ≤ x.length) (hy : y.length = k) :
    ∃ y' : List (BitVec 8), y'.length = x.length ∧ m ⊨ ioPost io i o x y' ∗ F := by
  have h' : m ⊨ ioPre io (i + BitVec.ofNat 64 k) (o + BitVec.ofNat 64 k) (x.drop k) (oo.drop k) ∗
      (ioPost io i o (x.take k) y ∗ F) := by
    unfold prog at h
    exact Satisfies.of_eq h (by ac_rfl)
  obtain ⟨y2, hy2, h2⟩ := ioPre_done h' (by simp; omega)
  refine ⟨y ++ y2, by simp at hy2 ⊢; omega, ?_⟩
  have e := ioPost_append io i o (x.take k) (x.drop k) y y2 (by simp; omega) k (by simp; omega)
  rw [List.take_append_drop] at e
  rw [e]
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem noSignedWrap_sub {a : BitVec 64} {n r k : Nat} (h : NoSignedWrap a n) (hr : r + k ≤ n) :
    NoSignedWrap (a + BitVec.ofNat 64 r) k := by
  unfold NoSignedWrap at h ⊢
  have ha := BitVec.toInt_eq_toNat_cond a
  have hb := BitVec.toInt_eq_toNat_cond (a + BitVec.ofNat 64 r)
  have hn := BitVec.toNat_add a (BitVec.ofNat 64 r)
  rw [BitVec.toNat_ofNat] at hn
  have := a.isLt
  split_ifs at ha hb <;> omega

/-! ## Words and fields -/

theorem eight_bytes (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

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

theorem uAt_slice (n : Nat) (a b : List (BitVec 8)) (i j k len : Nat)
    (h : (a.drop i).take len = (b.drop i).take len) (hj : i ≤ j) (hk : j + n ≤ i + len)
    (_ : k = 0) : uAt n a j = uAt n b j := by
  apply uAt_congr
  intro t ht
  have := congrArg (fun l : List (BitVec 8) => l[j - i + t]?) h
  simp only [List.getElem?_take, List.getElem?_drop,
    if_pos (show j - i + t < len by omega), show i + (j - i + t) = j + t by omega] at this
  simp only [List.getD_eq_getElem?_getD, this]

/-! ## The `GCM128_CONTEXT` in pieces -/

/-- The `gcm` bytes: `Yi` (`a`), `EKi`, `EK0` and the AAD length (`s`), the message length `l`,
`Xi` (`xi`) and the rest `t`. -/
def pieces (a s : List (BitVec 8)) (l : BitVec 64) (xi t : List (BitVec 8)) : List (BitVec 8) :=
  a ++ (s ++ (unpack64 l ++ (xi ++ t)))

structure Lens (a s xi t : List (BitVec 8)) : Prop where
  a : a.length = 16
  s : s.length = 40
  xi : xi.length = 16
  t : t.length = 368

theorem pieces_length {a s xi t : List (BitVec 8)} (h : Lens a s xi t) (l : BitVec 64) :
    (pieces a s l xi t).length = 448 := by
  simp [pieces, h.a, h.s, h.xi, h.t]

theorem cb_pieces (cb : List (BitVec 8)) (h : cb.length = 448) :
    ∃ (a s : List (BitVec 8)) (l : BitVec 64) (xi t : List (BitVec 8)), Lens a s xi t ∧
      cb = pieces a s l xi t := by
  obtain ⟨l, hl⟩ := eight_bytes ((cb.drop 56).take 8) (by simp; omega)
  refine ⟨cb.take 16, (cb.drop 16).take 40, l, (cb.drop 64).take 16, cb.drop 80,
    ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, ?_⟩
  unfold pieces
  rw [hl]
  have e1 : (cb.drop 64).take 16 ++ cb.drop 80 = cb.drop 64 := by
    rw [show (80 : Nat) = 64 + 16 from rfl, ← List.drop_drop, List.take_append_drop]
  have e2 : (cb.drop 56).take 8 ++ cb.drop 64 = cb.drop 56 := by
    rw [show (64 : Nat) = 56 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
  have e3 : (cb.drop 16).take 40 ++ cb.drop 56 = cb.drop 16 := by
    rw [show (56 : Nat) = 16 + 40 from rfl, ← List.drop_drop, List.take_append_drop]
  rw [e1, e2, e3, List.take_append_drop]

theorem pieces_drop80 {a s xi t : List (BitVec 8)} (h : Lens a s xi t) (l : BitVec 64) (k : Nat) :
    (pieces a s l xi t).drop (80 + k) = t.drop k := by
  have e : pieces a s l xi t = (a ++ s ++ unpack64 l ++ xi) ++ t := by
    simp [pieces, List.append_assoc]
  have l80 : (a ++ s ++ unpack64 l ++ xi).length = 80 := by simp [h.a, h.s, h.xi]
  rw [e, ← l80, List.drop_length_add_append]

theorem pieces_uAt {a s xi t : List (BitVec 8)} (h : Lens a s xi t) (l : BitVec 64) (n k off : Nat)
    (ho : off = 80 + k) : uAt n (pieces a s l xi t) off = uAt n t k := by
  subst ho
  apply uAt_congr
  intro j _
  have := congrArg (fun l : List (BitVec 8) => l[j]?) (pieces_drop80 h l (k))
  simp only [List.getElem?_drop] at this
  simp only [List.getD_eq_getElem?_getD, this]

theorem ctxOk_pieces {pl : Placement} {kp : BitVec 64} {a s xi t a' s' xi' : List (BitVec 8)}
    {l l' : BitVec 64} (h : Lens a s xi t) (h' : Lens a' s' xi' t)
    (c : CtxOk pl kp (pieces a s l xi t)) : CtxOk pl kp (pieces a' s' l' xi' t) := by
  have e : ∀ n off, 80 ≤ off → uAt n (pieces a' s' l' xi' t) off = uAt n (pieces a s l xi t) off := by
    intro n off ho
    rw [pieces_uAt h' l' n (off - 80) off (by omega), pieces_uAt h l n (off - 80) off (by omega)]
  unfold CtxOk at c ⊢
  rw [e 8 360 (by omega), e 8 368 (by omega), e 8 384 (by omega), e 8 392 (by omega),
    e 4 376 (by omega), e 4 380 (by omega)]
  exact ⟨pieces_length h' l', c.2⟩

theorem ctxPub_pieces {a s xi t : List (BitVec 8)} (h : Lens a s xi t) (l : BitVec 64) :
    ctxPubBytes (pieces a s l xi t) = (s.drop 32 ++ unpack64 l) ++ (t.drop 280).take 40 := by
  unfold ctxPubBytes
  rw [show (360 : Nat) = 80 + 280 from rfl, pieces_drop80 h]
  congr 1
  have e : pieces a s l xi t =
      (a ++ s.take 32) ++ ((s.drop 32 ++ unpack64 l) ++ (xi ++ t)) := by
    unfold pieces
    conv => lhs; rw [← List.take_append_drop 32 s]
    simp only [List.append_assoc]
  have l48 : (a ++ s.take 32).length = 48 := by simp [h.a, h.s]
  have l16 : (s.drop 32 ++ unpack64 l).length = 16 := by simp [h.s]
  rw [e, List.drop_left' l48, List.take_left' l16]

/-- Equal public context bytes, piece by piece. -/
theorem ctxPub_pieces_eq {a1 s1 xi1 t1 a2 s2 xi2 t2 : List (BitVec 8)} {l1 l2 : BitVec 64}
    (h1 : Lens a1 s1 xi1 t1) (h2 : Lens a2 s2 xi2 t2)
    (e : ctxPubBytes (pieces a1 s1 l1 xi1 t1) = ctxPubBytes (pieces a2 s2 l2 xi2 t2)) :
    s1.drop 32 = s2.drop 32 ∧ l1 = l2 ∧ (t1.drop 280).take 40 = (t2.drop 280).take 40 := by
  rw [ctxPub_pieces h1, ctxPub_pieces h2] at e
  obtain ⟨e1, e3⟩ := List.append_inj e (by simp [h1.s, h2.s])
  obtain ⟨e1, e2⟩ := List.append_inj e1 (by simp [h1.s, h2.s])
  refine ⟨e1, ?_, e3⟩
  have := congrArg (fun b => uAt 8 b 0) e2
  simp only [uAt_unpack] at this
  exact BitVec.eq_of_toNat_eq this

theorem ctxPub_pieces_new {a1 s1 xi1 t1 a2 s2 xi2 t2 : List (BitVec 8)} {l : BitVec 64}
    (h1 : Lens a1 s1 xi1 t1) (h2 : Lens a2 s2 xi2 t2) (es : s1.drop 32 = s2.drop 32)
    (et : (t1.drop 280).take 40 = (t2.drop 280).take 40) :
    ctxPubBytes (pieces a1 s1 l xi1 t1) = ctxPubBytes (pieces a2 s2 l xi2 t2) := by
  rw [ctxPub_pieces h1, ctxPub_pieces h2, es, et]

theorem pieces_mem (p : BitVec 64) (a s : List (BitVec 8)) (l : BitVec 64) (xi u ht w : List (BitVec 8))
    (ha : a.length = 16) (hs : s.length = 40) (hxi : xi.length = 16) (hu : u.length = 16)
    (hht : ht.length = 192) :
    (p ↦ₛ pieces a s l xi (u ++ (ht ++ w))) = (p ↦ₛ a) ∗ ((p + 16#64) ↦ₛ s) ∗
      ((p + 56#64) ↦₆₄ l) ∗ ((p + 64#64) ↦ₛ xi) ∗ ((p + 80#64) ↦ₛ u) ∗
      (((p + 64#64) + 32#64) ↦ₛ ht) ∗ ((p + 288#64) ↦ₛ w) := by
  unfold pieces
  simp only [pointsToBytes_append, pointsTo64_eq_bytes, ha, hs, hxi, hu, hht, unpack64_length,
    add_add_ofNat, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-! ## The engine bytes -/

/-- The round count of the engine's `AES_KEY` is the 4 bytes at 696. -/
theorem roundsOf_eng (eb : List (BitVec 8)) :
    roundsOf ((eb.drop 456).take 244) = uAt 4 ((eb.drop 696).take 4) 0 := by
  unfold roundsOf
  apply uAt_congr
  intro k hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, Nat.zero_add,
    if_pos hk, if_pos (show 240 + k < 244 by omega)]
  rw [show 456 + (240 + k) = 696 + k by omega]

theorem ctxPubBytes_length {cb : List (BitVec 8)} (h : cb.length = 448) :
    (ctxPubBytes cb).length = 56 := by
  simp [ctxPubBytes, h]

/-- Equal public engine bytes. -/
theorem engPub_split {eb1 eb2 : List (BitVec 8)} (h1 : eb1.length = 712) (h2 : eb2.length = 712)
    (h : engPubBytes eb1 = engPubBytes eb2) :
    ctxPubBytes (eb1.take 448) = ctxPubBytes (eb2.take 448) ∧
      (eb1.drop 448).take 8 = (eb2.drop 448).take 8 ∧
      roundsOf ((eb1.drop 456).take 244) = roundsOf ((eb2.drop 456).take 244) := by
  unfold engPubBytes at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨a, h⟩ := List.append_inj h (by
    rw [ctxPubBytes_length (by simp; omega), ctxPubBytes_length (by simp; omega)])
  obtain ⟨b, c⟩ := List.append_inj h (by simp; omega)
  refine ⟨a, b, ?_⟩
  rw [roundsOf_eng, roundsOf_eng, c]

/-- The engine rebuilt after the call: context, `ctr`, key and padding. -/
theorem eng_new (ctx : BitVec 64) (cb qb ks rest : List (BitVec 8)) (hc : cb.length = 448)
    (hq : qb.length = 8) (hk : ks.length = 244) (hr : rest.length = 12) :
    ((ctx + 248#64) ↦ₛ (cb ++ (qb ++ (ks ++ rest)))) =
      ((ctx + 248#64) ↦ₛ cb) ∗ ((ctx + 696#64) ↦ₛ qb) ∗ ((ctx + 704#64) ↦ₛ ks) ∗
        ((ctx + 948#64) ↦ₛ rest) := by
  simp only [pointsToBytes_append, hc, hq, hk, add_add_ofNat, BitVec.add_assoc, Nat.reduceAdd,
    BitVec.reduceAdd]

theorem eng_pieces (cb qb ks rest : List (BitVec 8)) (hc : cb.length = 448)
    (hq : qb.length = 8) (hk : ks.length = 244) :
    (cb ++ (qb ++ (ks ++ rest))).take 448 = cb ∧
      ((cb ++ (qb ++ (ks ++ rest))).drop 448).take 8 = qb ∧
      ((cb ++ (qb ++ (ks ++ rest))).drop 456).take 244 = ks ∧
      (cb ++ (qb ++ (ks ++ rest))).drop 696 = (ks ++ rest).drop 240 := by
  have d : (cb ++ (qb ++ (ks ++ rest))).drop 448 = qb ++ (ks ++ rest) := List.drop_left' hc
  refine ⟨List.take_left' hc, ?_, ?_, ?_⟩
  · rw [d]; exact List.take_left' hq
  · rw [show (456 : Nat) = 448 + 8 from rfl, ← List.drop_drop, d, List.drop_left' hq,
      List.take_left' hk]
  · rw [show (696 : Nat) = 448 + 248 from rfl, ← List.drop_drop, d,
      show (248 : Nat) = 8 + 240 from rfl, ← List.drop_drop, List.drop_left' hq]

end AesGcmCtUpd
end

section
/-! # One lock-step lemma per instruction shape of the function -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtUpd

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw

/-- Instruction `k` is unrelocated and decodes to `ins`. -/
def Ok (k : Nat) (ins : Instr) : Prop :=
  (k < 153 ∧ k ∉ relIdx) ∧ (W[k]?.bind decode) = some ins

instance (k : Nat) (ins : Instr) : Decidable (Ok k ins) := by unfold Ok; infer_instance

/-- What every step of the two runs needs. -/
structure Two (pl : Placement) (stop₁ stop₂ : State → Prop) (s1 s2 : State) : Prop where
  hc : StopCompat stop₁ stop₂
  h1 : s1.status = .Running
  h2 : s2.status = .Running
  hP : opensslDebianAesGcmCtLib.Placeable pl

section
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}
  {s1 s2 : State} {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState}
  {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}

/-- The step to instruction `j` with the given registers, `sp`, flags and memory. -/
abbrev Obs2 (pl : Placement) (ex : String → Option (State → State)) (stop₁ stop₂ : State → Prop)
    (s1 s2 : State) (k : Nat) (r1 r2 : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps1 ps2 : PState)
    (m1 m2 : Memory) (v1 v2 : BitVec 5 → BitVec 128) : Prop :=
  ObsEquiv (P pl ex) arity stop₁ stop₂ (mkS s1 (at_ pl k) r1 sp ps1 m1 v1)
    (mkS s2 (at_ pl k) r2 sp ps2 m2 v2)

theorem go (T : Two pl stop₁ stop₂ s1 s2) (hC1 : (P pl ex).CodeLoaded m1)
    (hC2 : (P pl ex).CodeLoaded m2) (k : Nat) (ins : Instr) (ok : Ok k ins)
    (hl : leakedValues ins (mkS s1 (at_ pl k) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (at_ pl k) r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s1 (at_ pl k) r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s2 (at_ pl k) r2 sp ps2 m2 v2))) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  obtain ⟨hr, hd⟩ := ok
  obtain ⟨w, hw, hd'⟩ := Option.bind_eq_some_iff.mp hd
  exact st T.hc T.h1 T.h2 T.hP hC1 hC2 k w ins hw hr hd' hl h

theorem goC (T : Two pl stop₁ stop₂ s1 s2) (hC1 : (P pl ex).CodeLoaded m1)
    (hC2 : (P pl ex).CodeLoaded m2) (k : Nat) (ins : Instr) (ok : Ok k ins)
    (hl : leakedValues ins (mkS s1 (at_ pl k) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (at_ pl k) r2 sp ps2 m2 v2))
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (at_ pl k) r1 sp ps1 m1 v1)).mem →
      (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (at_ pl k) r2 sp ps2 m2 v2)).mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂
        (execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s1 (at_ pl k) r1 sp ps1 m1 v1))
        (execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s2 (at_ pl k) r2 sp ps2 m2 v2))) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  obtain ⟨hr, hd⟩ := ok
  obtain ⟨w, hw, hd'⟩ := Option.bind_eq_some_iff.mp hd
  exact stC T.hc T.h1 T.h2 T.hP hC1 hC2 k w ins hw hr hd' hl h

variable (T : Two pl stop₁ stop₂ s1 s2) (hC1 : (P pl ex).CodeLoaded m1)
  (hC2 : (P pl ex).CodeLoaded m2) (k : Nat)
include T hC1 hC2

theorem sHint (c : BitVec 7) (ok : Ok k (.hint c)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) r1 sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) r2 sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_hint, ex_hint, at_succ]
  exact h

theorem sMov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (ok : Ok k (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (r1 n)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (r2 n)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_mov _ _ hd hn, ex_mov _ _ hd hn, at_succ]
  exact h

theorem sAddImm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) (ok : Ok k (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (r1 n + imm.zeroExtend 64)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (r2 n + imm.zeroExtend 64)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_add_imm _ _ hd hn _, ex_add_imm _ _ hd hn _, at_succ]
  exact h

theorem sFp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) (ok : Ok k (.addSubImm .W64 .ADD (.gpr d) .sp imm false)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (sp + imm.zeroExtend 64)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (sp + imm.zeroExtend 64)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_add_gpr_sp _ hd _, ex_add_gpr_sp _ hd _, at_succ]
  exact h

theorem sAdd (d n j : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hj : j ≠ 31#5) (ok : Ok k (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr j) .LSL 0)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (r1 n + r1 j)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (r2 n + r2 j)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_add_shift0 _ _ _ hd hn hj, ex_add_shift0 _ _ _ hd hn hj, at_succ]
  exact h

theorem sSub (d n j : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hj : j ≠ 31#5) (ok : Ok k (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr j) .LSL 0)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (r1 n - r1 j)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (r2 n - r2 j)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_sub_shift0 _ _ _ hd hn hj, ex_sub_shift0 _ _ _ hd hn hj, at_succ]
  exact h

theorem sNeg32 (d j : BitVec 5) (hd : d ≠ 31#5) (hj : j ≠ 31#5) (ok : Ok k (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr j) .LSL 0)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d ((0#32 - (r1 j).truncate 32).zeroExtend 64)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d ((0#32 - (r2 j).truncate 32).zeroExtend 64)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_neg32 _ _ _ _ _ _ _ _ _ _ hd hj, ex_neg32 _ _ _ _ _ _ _ _ _ _ hd hj, at_succ]
  exact h

theorem sAnd (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) (ok : Ok k (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (r1 n &&& mask)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (r2 n &&& mask)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_and_imm _ _ hd hn _, ex_and_imm _ _ hd hn _, at_succ]
  exact h

theorem sMovz (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (ok : Ok k (.moveWide .W64 .MOVZ (.gpr d) imm 0)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (imm.zeroExtend 64)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (imm.zeroExtend 64)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_movz64 _ hd _, ex_movz64 _ hd _, at_succ]
  exact h

theorem sMovz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (ok : Ok k (.moveWide .W32 .MOVZ (.gpr d) imm 0)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (imm.zeroExtend 64)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (imm.zeroExtend 64)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_movz32' _ hd _, ex_movz32' _ hd _, at_succ]
  exact h

theorem sCmpImm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) (ok : Ok k (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) r1 sp (AddWithCarry64 (r1 n) (~~~(imm.zeroExtend 64)) true).2 m1 v1)
      (mkS s2 (at_ pl (k + 1)) r2 sp (AddWithCarry64 (r2 n) (~~~(imm.zeroExtend 64)) true).2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_cmp_imm _ hn _, ex_cmp_imm _ hn _, at_succ]
  exact h

theorem sCmp (n j : BitVec 5) (hn : n ≠ 31#5) (hj : j ≠ 31#5) (ok : Ok k (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr j) .LSL 0)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) r1 sp (AddWithCarry64 (r1 n) (~~~(r1 j)) true).2 m1 v1)
      (mkS s2 (at_ pl (k + 1)) r2 sp (AddWithCarry64 (r2 n) (~~~(r2 j)) true).2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_cmp_reg _ _ hn hj, ex_cmp_reg _ _ hn hj, at_succ]
  exact h

theorem sCcmp (n j : BitVec 5) (hn : n ≠ 31#5) (hj : j ≠ 31#5) (ok : Ok k (.condCompareReg .W64 true (.gpr n) (.gpr j) 0x4#4 .NE)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) r1 sp (if ConditionHolds .NE ps1 then (AddWithCarry64 (r1 n) (~~~(r1 j)) true).2 else PState.ofBits4 0x4#4) m1 v1)
      (mkS s2 (at_ pl (k + 1)) r2 sp (if ConditionHolds .NE ps2 then (AddWithCarry64 (r2 n) (~~~(r2 j)) true).2 else PState.ofBits4 0x4#4) m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_ccmp _ _ _ _ _ _ _ _ _ _ hn hj, ex_ccmp _ _ _ _ _ _ _ _ _ _ hn hj, at_succ]
  exact h

theorem sCmpW0 (n : BitVec 5) (hn : n ≠ 31#5) (ok : Ok k (.addSubImm .W32 .SUBS .xzr (.gpr n) 0x000#12 false)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) r1 sp (AddWithCarry32 ((r1 n).truncate 32) (~~~(0#32)) true).2 m1 v1)
      (mkS s2 (at_ pl (k + 1)) r2 sp (AddWithCarry32 ((r2 n).truncate 32) (~~~(0#32)) true).2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_cmpw0 _ _ _ _ _ _ _ _ _ hn, ex_cmpw0 _ _ _ _ _ _ _ _ _ hn, at_succ]
  exact h

theorem sCset (d : BitVec 5) (hd : d ≠ 31#5) (c : CondCode) (ok : Ok k (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c)) 
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (if ConditionHolds c ps1 = true then 0#64 else 1#64)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (if ConditionHolds c ps2 = true then 0#64 else 1#64)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_csinc32 _ hd _, ex_csinc32 _ hd _, at_succ]
  exact h

theorem sLdr (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64) (ok : Ok k (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr n) off))) (hb : r1 n = r2 n)
    (c1 : m1.canRead (r1 n + off) 8 = true) (c2 : m2.canRead (r2 n + off) 8 = true)
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d (m1.read64 (r1 n + off))) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d (m2.read64 (r2 n + off))) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok (by simp only [leakedValues, evalAddrMode, mkS_readGpr, hb]) ?_
  rw [ex_ldr64_gpr _ _ hd hn _ c1, ex_ldr64_gpr _ _ hd hn _ c2, at_succ]
  exact h

theorem sLdrW (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64) (ok : Ok k (.ldr .W32 .W32 false (.gpr d) (.Offset (.gpr n) off))) (hb : r1 n = r2 n)
    (c1 : m1.canRead (r1 n + off) 4 = true) (c2 : m2.canRead (r2 n + off) 4 = true)
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d ((m1.read32 (r1 n + off)).zeroExtend 64)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d ((m2.read32 (r2 n + off)).zeroExtend 64)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok (by simp only [leakedValues, evalAddrMode, mkS_readGpr, hb]) ?_
  rw [ex_ldrw _ _ hd hn _ c1, ex_ldrw _ _ hd hn _ c2, at_succ]
  exact h

theorem sLdrB (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64) (ok : Ok k (.ldr .W32 .B8 false (.gpr d) (.Offset (.gpr n) off))) (hb : r1 n = r2 n)
    (c1 : m1.canRead (r1 n + off) 1 = true) (c2 : m2.canRead (r2 n + off) 1 = true)
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) (upd r1 d ((m1.read8 (r1 n + off)).zeroExtend 64)) sp ps1 m1 v1)
      (mkS s2 (at_ pl (k + 1)) (upd r2 d ((m2.read8 (r2 n + off)).zeroExtend 64)) sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok (by simp only [leakedValues, evalAddrMode, mkS_readGpr, hb]) ?_
  rw [ex_ldrb _ _ hd hn _ c1, ex_ldrb _ _ hd hn _ c2, at_succ]
  exact h

theorem sStr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64) (ok : Ok k (.str .X64 (.gpr a) (.Offset (.gpr n) off))) (hb : r1 n = r2 n)
    (c1 : m1.canWrite (r1 n + off) 8 = true) (c2 : m2.canWrite (r2 n + off) 8 = true)
    (h : (P pl ex).CodeLoaded (m1.write64 (r1 n + off) (r1 a)) →
      (P pl ex).CodeLoaded (m2.write64 (r2 n + off) (r2 a)) → ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (at_ pl (k + 1)) r1 sp ps1 (m1.write64 (r1 n + off) (r1 a)) v1)
      (mkS s2 (at_ pl (k + 1)) r2 sp ps2 (m2.write64 (r2 n + off) (r2 a)) v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine goC T hC1 hC2 k _ ok (by simp only [leakedValues, evalAddrMode, mkS_readGpr, hb]) ?_
  rw [ex_str64_gpr _ _ ha hn _ c1, ex_str64_gpr _ _ ha hn _ c2, at_succ]
  intro k1 k2
  exact h k1 k2

theorem sStpSp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (ok : Ok k (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off))) (hal : sp &&& 0b1111#64 = 0#64)
    (c1 : m1.canWrite (sp + off) 8 = true) (d1 : m1.canWrite (sp + off + 8#64) 8 = true)
    (c2 : m2.canWrite (sp + off) 8 = true) (d2 : m2.canWrite (sp + off + 8#64) 8 = true)
    (h : (P pl ex).CodeLoaded ((m1.write64 (sp + off) (r1 a)).write64 (sp + off + 8#64) (r1 b)) →
      (P pl ex).CodeLoaded ((m2.write64 (sp + off) (r2 a)).write64 (sp + off + 8#64) (r2 b)) →
      Obs2 pl ex stop₁ stop₂ s1 s2 (k + 1) r1 r2 sp ps1 ps2
        ((m1.write64 (sp + off) (r1 a)).write64 (sp + off + 8#64) (r1 b))
        ((m2.write64 (sp + off) (r2 a)).write64 (sp + off + 8#64) (r2 b)) v1 v2) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine goC T hC1 hC2 k _ ok rfl ?_
  rw [ex_stp64_sp _ _ ha hb _ hal c1 d1, ex_stp64_sp _ _ ha hb _ hal c2 d2, at_succ]
  intro k1 k2
  exact h k1 k2

theorem sStpPre (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (ok : Ok k (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off))) (hal : sp &&& 0b1111#64 = 0#64)
    (c1 : m1.canWrite (sp + off) 8 = true) (d1 : m1.canWrite (sp + off + 8#64) 8 = true)
    (c2 : m2.canWrite (sp + off) 8 = true) (d2 : m2.canWrite (sp + off + 8#64) 8 = true)
    (h : (P pl ex).CodeLoaded ((m1.write64 (sp + off) (r1 a)).write64 (sp + off + 8#64) (r1 b)) →
      (P pl ex).CodeLoaded ((m2.write64 (sp + off) (r2 a)).write64 (sp + off + 8#64) (r2 b)) →
      Obs2 pl ex stop₁ stop₂ s1 s2 (k + 1) r1 r2 (sp + off) ps1 ps2
        ((m1.write64 (sp + off) (r1 a)).write64 (sp + off + 8#64) (r1 b))
        ((m2.write64 (sp + off) (r2 a)).write64 (sp + off + 8#64) (r2 b)) v1 v2) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine goC T hC1 hC2 k _ ok rfl ?_
  rw [ex_stp64_pre_sp _ _ ha hb _ hal c1 d1, ex_stp64_pre_sp _ _ ha hb _ hal c2 d2, at_succ]
  intro k1 k2
  exact h k1 k2

theorem sLdpSp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (ok : Ok k (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64) {x1 y1 x2 y2 : BitVec 64}
    (f1 : m1.canRead (sp + off) 8 = true ∧ m1.canRead (sp + off + 8#64) 8 = true ∧
      m1.read64 (sp + off) = x1 ∧ m1.read64 (sp + off + 8#64) = y1)
    (f2 : m2.canRead (sp + off) 8 = true ∧ m2.canRead (sp + off + 8#64) 8 = true ∧
      m2.read64 (sp + off) = x2 ∧ m2.read64 (sp + off + 8#64) = y2)
    (h : Obs2 pl ex stop₁ stop₂ s1 s2 (k + 1) (upd (upd r1 a x1) b y1) (upd (upd r2 a x2) b y2)
      sp ps1 ps2 m1 m2 v1 v2) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_ldp64_sp _ _ ha hb _ hal f1.1 f1.2.1, ex_ldp64_sp _ _ ha hb _ hal f2.1 f2.2.1,
    f1.2.2.1, f1.2.2.2, f2.2.2.1, f2.2.2.2, at_succ]
  exact h

theorem sLdpPost (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (ok : Ok k (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64) {x1 y1 x2 y2 : BitVec 64}
    (f1 : m1.canRead sp 8 = true ∧ m1.canRead (sp + 8#64) 8 = true ∧
      m1.read64 sp = x1 ∧ m1.read64 (sp + 8#64) = y1)
    (f2 : m2.canRead sp 8 = true ∧ m2.canRead (sp + 8#64) 8 = true ∧
      m2.read64 sp = x2 ∧ m2.read64 (sp + 8#64) = y2)
    (h : Obs2 pl ex stop₁ stop₂ s1 s2 (k + 1) (upd (upd r1 a x1) b y1) (upd (upd r2 a x2) b y2)
      (sp + off) ps1 ps2 m1 m2 v1 v2) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_ldp64_post_sp _ _ ha hb _ hal f1.1 f1.2.1, ex_ldp64_post_sp _ _ ha hb _ hal f2.1 f2.2.1,
    f1.2.2.1, f1.2.2.2, f2.2.2.1, f2.2.2.2, at_succ]
  exact h

/-! ## Branches: both runs go to the same instruction `j` -/

theorem sB (off : BitVec 64) (ok : Ok k (.b off)) (j : Nat) (e : at_ pl k + off = at_ pl j)
    (h : Obs2 pl ex stop₁ stop₂ s1 s2 j r1 r2 sp ps1 ps2 m1 m2 v1 v2) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_b, ex_b, e]
  exact h

theorem sBcond (c : CondCode) (off : BitVec 64) (ok : Ok k (.bCond c off)) (j : Nat)
    (e1 : (if ConditionHolds c ps1 then at_ pl k + off else at_ pl k + 4#64) = at_ pl j)
    (e2 : (if ConditionHolds c ps2 then at_ pl k + off else at_ pl k + 4#64) = at_ pl j)
    (h : Obs2 pl ex stop₁ stop₂ s1 s2 j r1 r2 sp ps1 ps2 m1 m2 v1 v2) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_bcond, ex_bcond, e1, e2]
  exact h

theorem sCbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (ok : Ok k (.cbz .W64 false (.gpr t) off)) (z1 : r1 t ≠ 0#64) (z2 : r2 t ≠ 0#64)
    (h : Obs2 pl ex stop₁ stop₂ s1 s2 (k + 1) r1 r2 sp ps1 ps2 m1 m2 v1 v2) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_cbz _ ht, ex_cbz _ ht, if_neg z1, if_neg z2, at_succ]
  exact h

theorem sCbnz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (ok : Ok k (.cbz .W32 true (.gpr t) off)) (j : Nat)
    (e1 : (if (r1 t).truncate 32 = 0#32 then at_ pl k + 4#64 else at_ pl k + off) = at_ pl j)
    (e2 : (if (r2 t).truncate 32 = 0#32 then at_ pl k + 4#64 else at_ pl k + off) = at_ pl j)
    (h : Obs2 pl ex stop₁ stop₂ s1 s2 j r1 r2 sp ps1 ps2 m1 m2 v1 v2) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_cbnz32 _ _ _ _ _ _ _ _ _ ht, ex_cbnz32 _ _ _ _ _ _ _ _ _ ht, e1, e2]
  exact h

theorem sTbz (t : BitVec 5) (ht : t ≠ 31#5) (b : Nat) (off : BitVec 64)
    (ok : Ok k (.tbz .W32 false (.gpr t) b off)) (j : Nat)
    (e1 : (if (r1 t).getLsbD b = false then at_ pl k + off else at_ pl k + 4#64) = at_ pl j)
    (e2 : (if (r2 t).getLsbD b = false then at_ pl k + off else at_ pl k + 4#64) = at_ pl j)
    (h : Obs2 pl ex stop₁ stop₂ s1 s2 j r1 r2 sp ps1 ps2 m1 m2 v1 v2) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_tbz' _ ht, ex_tbz' _ ht, e1, e2]
  exact h

theorem sRet (ok : Ok k (.ret (.gpr 30#5)))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂ (mkS s1 (r1 30#5) r1 sp ps1 m1 v1)
      (mkS s2 (r2 30#5) r2 sp ps2 m2 v2)) :
    Obs2 pl ex stop₁ stop₂ s1 s2 k r1 r2 sp ps1 ps2 m1 m2 v1 v2 := by
  refine go T hC1 hC2 k _ ok rfl ?_
  rw [ex_ret, ex_ret]
  exact h

end

end AesGcmCtUpd
end

section
/-! # The walk: the memory during the function, its epilogue and its last call -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtUpd

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

/-- What the two runs share. -/
structure Sh where
  pl : Placement
  ex : String → Option (State → State)
  ctx : BitVec 64
  inp : BitVec 64
  out : BitVec 64
  len : Nat
  sp : BitVec 64
  q : BitVec 64
  io : Option Bool
  ca : BitVec 64
  cap : BitVec 32

/-- What one run has of its own: its entry state, ghost bytes and frame. -/
structure Own where
  c : State
  pm : List (BitVec 8)
  eb : List (BitVec 8)
  x : List (BitVec 8)
  oo : List (BitVec 8)
  ks : List (BitVec 8)
  rest : List (BitVec 8)
  F : SepProp

structure Fine (S : Sh) (g : Own) : Prop where
  pm : g.pm.length = 88
  x : g.x.length = S.len
  oo : g.oo.length = g.x.length
  ks : g.ks.length = 244
  ksok : KsOk g.ks
  rest : g.rest.length = 12
  r0 : g.c.regs.regs 0#5 = S.ctx
  sp : g.c.sp = S.sp

structure Shared (S : Sh) : Prop where
  env : EnvOk S.pl S.ex
  len : S.len ≤ 2 ^ 36
  nsw : NoSignedWrap S.inp S.len
  cap : CapOk S.cap
  q : S.q = S.pl.base + BitVec.ofNat 64 7872 ∨ S.q = S.pl.base + BitVec.ofNat 64 5248
  al : S.sp &&& 0b1111#64 = 0#64

namespace Sh
variable (S : Sh)
/-- The stack pointer inside the function. -/
abbrev T : BitVec 64 := S.sp - 64#64
/-- The eight saved stack cells; `a`, `b` are the contents of the `x23`, `x24` slots. -/
def Sav (g : Own) (a b : BitVec 64) : SepProp :=
  (S.T ↦₆₄ g.c.regs.regs 29#5) ∗ ((S.T + 8#64) ↦₆₄ g.c.regs.regs 30#5) ∗
  ((S.T + 16#64) ↦₆₄ g.c.regs.regs 19#5) ∗ ((S.T + 24#64) ↦₆₄ g.c.regs.regs 20#5) ∗
  ((S.T + 32#64) ↦₆₄ g.c.regs.regs 21#5) ∗ ((S.T + 40#64) ↦₆₄ g.c.regs.regs 22#5) ∗
  ((S.T + 48#64) ↦₆₄ a) ∗ ((S.T + 56#64) ↦₆₄ b)
/-- The memory during the run: the `gcm` bytes `cb`, the buffers `IO`, and the rest. -/
def Mem (g : Own) (m : Memory) (cb : List (BitVec 8)) (IO : SepProp) (a b : BitVec 64) : Prop :=
  m ⊨ (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ cb) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
    ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗ IO ∗ armcapRes S.pl S.ca S.cap ∗
    stackFrameAt S.T 304 ∗ AesGcmDebianCt.lib.dataInit S.pl ∗ S.Sav g a b ∗ g.F
/-- The ghost value of the run. -/
abbrev ghost (g : Own) : UpdateGhost := (g.pm, g.eb, S.io, g.x, g.oo, S.ca, S.cap)
end Sh

/-- `x25`–`x28` are those of entry. -/
def Hi (g : Own) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = g.c.regs.regs k

theorem hi_upd {g : Own} {r : BitVec 5 → BitVec 64} (h : Hi g r) (j : BitVec 5)
    (y : BitVec 64) (hj : j.toNat < 25 ∨ 29 ≤ j.toNat) : Hi g (upd r j y) := by
  intro k h1 h2
  rw [upd_ne]
  · exact h k h1 h2
  · intro e; subst e; omega

/-! ## Stack cells -/

theorem sat_stp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      ((m.write64 a x).write64 b y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F) := two_write h x y

theorem sat_ldp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) :
    m.canRead a 8 = true ∧ m.canRead b 8 = true ∧ m.read64 a = u ∧ m.read64 b = w := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  exact ⟨(sat64_read h).2.1, (sat64_read h2).2.1, (sat64_read h).1, (sat64_read h2).1⟩

section
variable {S : Sh} {g1 g2 : Own} {stop₁ stop₂ : State → Prop}

/-- What the two runs are followed into, past the return. -/
abbrev Cont (S : Sh) (g1 g2 : Own) (stop₁ stop₂ : State → Prop) : Prop :=
  ∀ f1 f2, Ret S.pl S.ex g1.c f1 → Ret S.pl S.ex g2.c f2 →
    provUpdatePost S.pl (S.ghost g1) (S.ghost g2) g1.c g2.c g1.F g2.F f1 f2 →
    ObsEquiv (P S.pl S.ex) arity stop₁ stop₂ f1 f2

/-! ## The epilogue -/

/-- The twelve instructions from `E`: restore `x19`–`x22`, `x29`, `x30`, clear, return. -/
def EpiOk (E : Nat) : Prop :=
  Ok E (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) ∧
  Ok (E + 1) (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) ∧
  Ok (E + 2) (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x40#64)) ∧
  Ok (E + 3) (.hint 0x1d#7) ∧
  Ok (E + 4) (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) ∧
  Ok (E + 5) (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) ∧
  Ok (E + 6) (.moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) ∧
  Ok (E + 7) (.moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0) ∧
  Ok (E + 8) (.moveWide .W64 .MOVZ (.gpr 5#5) 0#16 0) ∧
  Ok (E + 9) (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) ∧
  Ok (E + 10) (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) ∧
  Ok (E + 11) (.ret (.gpr 30#5))

instance (E : Nat) : Decidable (EpiOk E) := by unfold EpiOk; infer_instance

theorem epiOk_enc : EpiOk 103 := by decide +kernel

/-- The memory at the end gives the post-condition's memory back. -/
theorem final_mem (H : Shared S) {g : Own} (G : Fine S g) {m : Memory} {cb y : List (BitVec 8)}
    {a b : BitVec 64} (hm : S.Mem g m cb (ioPost S.io S.inp S.out g.x y) a b)
    (hc : CtxOk S.pl (S.ctx + 704#64) cb)
    (h1 : g.c.regs.regs 1#5 = S.inp) (h3 : g.c.regs.regs 3#5 = S.out) :
    Returns S.pl ((g.c.readReg64 .x0 ↦ₛ g.pm) ∗
      provEng S.pl (g.c.readReg64 .x0) (cb ++ (unpack64 S.q ++ (g.ks ++ g.rest))) ∗
      ioPost S.io (g.c.readReg64 .x1) (g.c.readReg64 .x3) g.x y ∗
      armcapRes S.pl S.ca S.cap ∗ stackFrame g.c 368) g.F { g.c with mem := m } := by
  have e0 : g.c.readReg64 .x0 = S.ctx := G.r0
  have e1 : g.c.readReg64 .x1 = S.inp := h1
  have e3 : g.c.readReg64 .x3 = S.out := h3
  have hl : cb.length = 448 := hc.1
  have E := eng_pieces cb (unpack64 S.q) g.ks g.rest hl (unpack64_length _) G.ks
  have hE : EngOk S.pl S.ctx (cb ++ (unpack64 S.q ++ (g.ks ++ g.rest))) := by
    refine ⟨by simp [hl, G.ks, G.rest], by rw [E.1]; exact hc, ?_, by rw [E.2.2.1]; exact G.ksok⟩
    have u : uAt 8 (cb ++ (unpack64 S.q ++ (g.ks ++ g.rest))) 448 = S.q.toNat := by
      rw [← uAt_unpack S.q]
      apply uAt_congr
      intro k hk
      simp only [List.getD_eq_getElem?_getD, Nat.zero_add]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by
        rw [unpack64_length]; omega), show 448 + k - cb.length = k by omega]
    rw [u, fnAddr_of (name := "aes_v8_ctr32_encrypt_blocks") (off := 7872) (by decide +kernel),
      fnAddr_of (name := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3") (off := 5248)
        (by decide +kernel)]
    rcases H.q with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  unfold Returns
  show m ⊨ _
  rw [e0, e1, e3, region_frame g.c 368 rfl (by omega) (by omega), G.sp,
    frame_split S.sp 64 304 368 rfl rfl (by omega) rfl (by omega), frame64]
  unfold provEng
  have hm' : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ((S.sp - 64#64) ↦₆₄ v0) ∗ ((S.sp - 56#64) ↦₆₄ v1) ∗ ((S.sp - 48#64) ↦₆₄ v2) ∗
      ((S.sp - 40#64) ↦₆₄ v3) ∗ ((S.sp - 32#64) ↦₆₄ v4) ∗ ((S.sp - 24#64) ↦₆₄ v5) ∗
      ((S.sp - 16#64) ↦₆₄ v6) ∗ ((S.sp - 8#64) ↦₆₄ v7)) ∗
      ((S.ctx ↦ₛ g.pm) ∗ ⌜EngOk S.pl S.ctx (cb ++ (unpack64 S.q ++ (g.ks ++ g.rest)))⌝ ∗
        ((S.ctx + 248#64) ↦ₛ (cb ++ (unpack64 S.q ++ (g.ks ++ g.rest)))) ∗
        ioPost S.io S.inp S.out g.x y ∗ armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗
        AesGcmDebianCt.lib.dataInit S.pl ∗ g.F) := by
    simp only [sepExists_sepConj, sat_sepExists]
    refine ⟨g.c.regs.regs 29#5, g.c.regs.regs 30#5, g.c.regs.regs 19#5, g.c.regs.regs 20#5,
      g.c.regs.regs 21#5, g.c.regs.regs 22#5, a, b, ?_⟩
    rw [pure_sepConj_eq _ hE, eng_new S.ctx cb (unpack64 S.q) g.ks g.rest hl (unpack64_length _)
      G.ks G.rest, ← pointsTo64_eq_bytes]
    unfold Sh.Mem Sh.Sav at hm
    have t : ∀ (k j : Nat), j + k = 64 → S.T + BitVec.ofNat 64 k = S.sp - BitVec.ofNat 64 j := by
      intro k j h
      unfold Sh.T
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := S.sp.isLt
      omega
    have t8 : S.T + 8#64 = S.sp - 56#64 := t 8 56 rfl
    have t16 : S.T + 16#64 = S.sp - 48#64 := t 16 48 rfl
    have t24 : S.T + 24#64 = S.sp - 40#64 := t 24 40 rfl
    have t32 : S.T + 32#64 = S.sp - 32#64 := t 32 32 rfl
    have t40 : S.T + 40#64 = S.sp - 24#64 := t 40 24 rfl
    have t48 : S.T + 48#64 = S.sp - 16#64 := t 48 16 rfl
    have t56 : S.T + 56#64 = S.sp - 8#64 := t 56 8 rfl
    rw [t8, t16, t24, t32, t40, t48, t56] at hm
    exact Satisfies.of_eq hm (by unfold Sh.T; ac_rfl)
  exact Satisfies.of_eq hm' (by unfold Sh.T; ac_rfl)

theorem epi (H : Shared S) (G1 : Fine S g1) (G2 : Fine S g2)
    (A1 : g1.c.regs.regs 1#5 = S.inp) (A3 : g1.c.regs.regs 3#5 = S.out)
    (B1 : g2.c.regs.regs 1#5 = S.inp) (B3 : g2.c.regs.regs 3#5 = S.out)
    (ks : (g1.ks.drop 240).take 4 = (g2.ks.drop 240).take 4)
    (K : Cont S g1 g2 stop₁ stop₂) (E : Nat) (hE : EpiOk E)
    {s1 s2 : State} (T : Two S.pl stop₁ stop₂ s1 s2)
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (hC1 : (P S.pl S.ex).CodeLoaded m1)
    (hC2 : (P S.pl S.ex).CodeLoaded m2)
    (hi1 : Hi g1 r1) (hi2 : Hi g2 r2)
    (a23 : r1 23#5 = g1.c.regs.regs 23#5) (a24 : r1 24#5 = g1.c.regs.regs 24#5)
    (b23 : r2 23#5 = g2.c.regs.regs 23#5) (b24 : r2 24#5 = g2.c.regs.regs 24#5)
    (r0 : r1 0#5 = r2 0#5)
    {cb1 cb2 y1 y2 : List (BitVec 8)} {a1 b1 a2 b2 : BitVec 64}
    (hm1 : S.Mem g1 m1 cb1 (ioPost S.io S.inp S.out g1.x y1) a1 b1)
    (hm2 : S.Mem g2 m2 cb2 (ioPost S.io S.inp S.out g2.x y2) a2 b2)
    (c1 : CtxOk S.pl (S.ctx + 704#64) cb1) (c2 : CtxOk S.pl (S.ctx + 704#64) cb2)
    (pub : ctxPubBytes cb1 = ctxPubBytes cb2)
    (l1 : y1.length = g1.x.length) (l2 : y2.length = g2.x.length) :
    Obs2 S.pl S.ex stop₁ stop₂ s1 s2 E r1 r2 S.T ps1 ps2 m1 m2 v1 v2 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := hE
  have hTal : S.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) H.al
  have rd : ∀ (g : Own) (m : Memory) (cb : List (BitVec 8)) (IO : SepProp) (a b : BitVec 64),
      S.Mem g m cb IO a b →
      (m.canRead (S.T + 16#64) 8 = true ∧ m.canRead (S.T + 16#64 + 8#64) 8 = true ∧
        m.read64 (S.T + 16#64) = g.c.regs.regs 19#5 ∧
        m.read64 (S.T + 16#64 + 8#64) = g.c.regs.regs 20#5) ∧
      (m.canRead (S.T + 32#64) 8 = true ∧ m.canRead (S.T + 32#64 + 8#64) 8 = true ∧
        m.read64 (S.T + 32#64) = g.c.regs.regs 21#5 ∧
        m.read64 (S.T + 32#64 + 8#64) = g.c.regs.regs 22#5) ∧
      (m.canRead S.T 8 = true ∧ m.canRead (S.T + 8#64) 8 = true ∧
        m.read64 S.T = g.c.regs.regs 29#5 ∧ m.read64 (S.T + 8#64) = g.c.regs.regs 30#5) := by
    intro g m cb IO a b hm
    unfold Sh.Mem Sh.Sav at hm
    have e24 : S.T + 16#64 + 8#64 = S.T + 24#64 := by rw [BitVec.add_assoc]; rfl
    have e40 : S.T + 32#64 + 8#64 = S.T + 40#64 := by rw [BitVec.add_assoc]; rfl
    rw [e24, e40]
    generalize hR : (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ cb) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
      ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗ IO ∗ armcapRes S.pl S.ca S.cap ∗
      stackFrameAt S.T 304 ∗ AesGcmDebianCt.lib.dataInit S.pl ∗ g.F = R
    have hm' : m ⊨ (S.T ↦₆₄ g.c.regs.regs 29#5) ∗ ((S.T + 8#64) ↦₆₄ g.c.regs.regs 30#5) ∗
        ((S.T + 16#64) ↦₆₄ g.c.regs.regs 19#5) ∗ ((S.T + 24#64) ↦₆₄ g.c.regs.regs 20#5) ∗
        ((S.T + 32#64) ↦₆₄ g.c.regs.regs 21#5) ∗ ((S.T + 40#64) ↦₆₄ g.c.regs.regs 22#5) ∗
        ((S.T + 48#64) ↦₆₄ a) ∗ ((S.T + 56#64) ↦₆₄ b) ∗ R :=
      Satisfies.of_eq hm (by rw [← hR]; ac_rfl)
    refine ⟨sat_ldp (F := (S.T ↦₆₄ g.c.regs.regs 29#5) ∗
        ((S.T + 8#64) ↦₆₄ g.c.regs.regs 30#5) ∗ ((S.T + 32#64) ↦₆₄ g.c.regs.regs 21#5) ∗
        ((S.T + 40#64) ↦₆₄ g.c.regs.regs 22#5) ∗ ((S.T + 48#64) ↦₆₄ a) ∗
        ((S.T + 56#64) ↦₆₄ b) ∗ R) (Satisfies.of_eq hm' (by ac_rfl)),
      sat_ldp (F := (S.T ↦₆₄ g.c.regs.regs 29#5) ∗
        ((S.T + 8#64) ↦₆₄ g.c.regs.regs 30#5) ∗ ((S.T + 16#64) ↦₆₄ g.c.regs.regs 19#5) ∗
        ((S.T + 24#64) ↦₆₄ g.c.regs.regs 20#5) ∗ ((S.T + 48#64) ↦₆₄ a) ∗
        ((S.T + 56#64) ↦₆₄ b) ∗ R) (Satisfies.of_eq hm' (by ac_rfl)),
      sat_ldp (F := ((S.T + 16#64) ↦₆₄ g.c.regs.regs 19#5) ∗
        ((S.T + 24#64) ↦₆₄ g.c.regs.regs 20#5) ∗ ((S.T + 32#64) ↦₆₄ g.c.regs.regs 21#5) ∗
        ((S.T + 40#64) ↦₆₄ g.c.regs.regs 22#5) ∗ ((S.T + 48#64) ↦₆₄ a) ∗
        ((S.T + 56#64) ↦₆₄ b) ∗ R) (Satisfies.of_eq hm' (by ac_rfl))⟩
  have R1 := rd g1 m1 cb1 _ a1 b1 hm1
  have R2 := rd g2 m2 cb2 _ a2 b2 hm2
  refine sLdpSp T hC1 hC2 E 19#5 20#5 (by decide) (by decide) _ o0 hTal R1.1 R2.1 ?_
  refine sLdpSp T hC1 hC2 (E+1) 21#5 22#5 (by decide) (by decide) _ o1 hTal R1.2.1 R2.2.1 ?_
  refine sLdpPost T hC1 hC2 (E+2) 29#5 30#5 (by decide) (by decide) _ o2 hTal R1.2.2 R2.2.2 ?_
  have eT : S.T + 0x40#64 = S.sp := by unfold Sh.T; bv_omega
  rw [eT]
  refine sHint T hC1 hC2 (E+3) _ o3 ?_
  refine sMovz T hC1 hC2 (E+4) 1#5 (by decide) _ o4 ?_
  refine sMovz T hC1 hC2 (E+5) 2#5 (by decide) _ o5 ?_
  refine sMovz T hC1 hC2 (E+6) 3#5 (by decide) _ o6 ?_
  refine sMovz T hC1 hC2 (E+7) 4#5 (by decide) _ o7 ?_
  refine sMovz T hC1 hC2 (E+8) 5#5 (by decide) _ o8 ?_
  refine sMovz T hC1 hC2 (E+9) 16#5 (by decide) _ o9 ?_
  refine sMovz T hC1 hC2 (E+10) 17#5 (by decide) _ o10 ?_
  refine sRet T hC1 hC2 (E+11) o11 ?_
  have ret : ∀ (g : Own) (G : Fine S g) (s : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128), s.status = .Running →
      (P S.pl S.ex).CodeLoaded m → Hi g r → r 23#5 = g.c.regs.regs 23#5 →
      r 24#5 = g.c.regs.regs 24#5 →
      ∀ (pc : BitVec 64) (r' : BitVec 5 → BitVec 64), pc = g.c.regs.regs 30#5 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = g.c.regs.regs k) →
      Ret S.pl S.ex g.c (mkS s pc r' S.sp ps m v) := by
    intro g G s r ps m v hs hC _ _ _ pc r' hpc hk
    exact ⟨hpc, G.sp.symm, hs, hC, hk⟩
  have kept : ∀ (g : Own) (r : BitVec 5 → BitVec 64), Hi g r →
      r 23#5 = g.c.regs.regs 23#5 → r 24#5 = g.c.regs.regs 24#5 →
      ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
      (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd r 19#5
        (g.c.regs.regs 19#5)) 20#5 (g.c.regs.regs 20#5)) 21#5 (g.c.regs.regs 21#5)) 22#5
        (g.c.regs.regs 22#5)) 29#5 (g.c.regs.regs 29#5)) 30#5 (g.c.regs.regs 30#5)) 1#5
        ((0#16).zeroExtend 64)) 2#5 ((0#16).zeroExtend 64)) 3#5 ((0#16).zeroExtend 64)) 4#5
        ((0#16).zeroExtend 64)) 5#5 ((0#16).zeroExtend 64)) 16#5 ((0#16).zeroExtend 64)) 17#5
        ((0#16).zeroExtend 64)) k = g.c.regs.regs k := by
    intro g r hi h23 h24 k k1 k2
    have : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 29#5 ∨
        (25 ≤ k.toNat ∧ k.toNat < 29) := by
      simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2⟩
    iterate 7 simp only [upd_apply, BitVec.reduceEq, reduceIte, h23, h24]
    have ne : ∀ j : BitVec 5, j.toNat < 25 ∨ 29 ≤ j.toNat → k ≠ j := by
      intro j hj e; subst e; omega
    simp only [upd_apply, if_neg (ne 19#5 (by decide)), if_neg (ne 20#5 (by decide)),
      if_neg (ne 21#5 (by decide)), if_neg (ne 22#5 (by decide)), if_neg (ne 29#5 (by decide)),
      if_neg (ne 30#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)),
      if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)),
      if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide))]
    exact hi k h1 h2
  refine K _ _ (ret g1 G1 s1 r1 ps1 m1 v1 T.h1 hC1 hi1 a23 a24 _ _ (by
      simp only [upd_apply, BitVec.reduceEq, reduceIte]) (kept g1 r1 hi1 a23 a24))
    (ret g2 G2 s2 r2 ps2 m2 v2 T.h2 hC2 hi2 b23 b24 _ _ (by
      simp only [upd_apply, BitVec.reduceEq, reduceIte]) (kept g2 r2 hi2 b23 b24)) ?_
  refine ⟨?_, cb1 ++ (unpack64 S.q ++ (g1.ks ++ g1.rest)),
    cb2 ++ (unpack64 S.q ++ (g2.ks ++ g2.rest)), y1, y2, l1, l2, ?_, ?_, ?_⟩
  · simp only [mkS, upd_apply, BitVec.reduceEq, reduceIte]; exact r0
  · have e1 := eng_pieces cb1 (unpack64 S.q) g1.ks g1.rest c1.1 (unpack64_length _) G1.ks
    have e2 := eng_pieces cb2 (unpack64 S.q) g2.ks g2.rest c2.1 (unpack64_length _) G2.ks
    unfold engPubBytes
    have t : ∀ (g : Own) (G : Fine S g), ((g.ks ++ g.rest).drop 240).take 4 =
        (g.ks.drop 240).take 4 := by
      intro g G
      rw [List.drop_append_of_le_length (by rw [G.ks]; omega),
        List.take_append_of_le_length (by simp [G.ks])]
    rw [e1.1, e2.1, e1.2.1, e2.2.1, e1.2.2.2, e2.2.2.2, t g1 G1, t g2 G2, pub, ks]
  · exact final_mem H G1 hm1 c1 A1 A3
  · exact final_mem H G2 hm2 c2 B1 B3

end

end AesGcmCtUpd
end

section
/-! # The last call (`CRYPTO_gcm128_*_ctr32`), the return after it, and the error exit -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtUpd

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

/-- The contract of a `gcm128` encryption or decryption function at text offset `o`. -/
abbrev GcmCall (S : Sh) (o n : Nat) (ctr : Bool) (frame : Nat) : Prop :=
  CallCT S.pl S.ex (S.pl.base + BitVec.ofNat 64 o) n (gcmCryptPre ctr frame) gcmCryptPub
    (gcmCryptPost frame S.pl)

theorem gcmCtx_eq (pl : Placement) (ctx kp : BitVec 64) (cb : List (BitVec 8)) (roK : Bool)
    (ks : List (BitVec 8)) :
    gcmCtx pl ctx (kp, cb, roK, ks) =
      (⌜CtxOk pl kp cb ∧ KsOk ks⌝ ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks) := rfl

theorem gcmCryptPre_eq (b : Bool) (f : Nat) (pl : Placement) (c : CtxGhost) (io : Option Bool)
    (x o : List (BitVec 8)) (s : State) :
    gcmCryptPre b f pl (c, io, x, o) s =
      (⌜(s.readReg64 .x3).toNat = x.length ∧ o.length = x.length ∧
          (b = true →
            s.readReg64 .x4 = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks" ∨
            s.readReg64 .x4 = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")⌝ ∗
        gcmCtx pl (s.readReg64 .x0) c ∗ ioPre io (s.readReg64 .x1) (s.readReg64 .x2) x o ∗
        stackFrame s f) := rfl

/-- The state of the memory of both runs around a call: equal public context bytes. -/
structure Ctx2 (S : Sh) (cb1 cb2 : List (BitVec 8)) : Prop where
  c1 : CtxOk S.pl (S.ctx + 704#64) cb1
  c2 : CtxOk S.pl (S.ctx + 704#64) cb2
  pub : ctxPubBytes cb1 = ctxPubBytes cb2

/-- The slots of `x23` and `x24`, as `ldp x23, x24, [sp, #48]` reads them. -/
theorem sav23 {S : Sh} {g : Own} {m : Memory} {cb : List (BitVec 8)} {IO : SepProp}
    {a b : BitVec 64} (hm : S.Mem g m cb IO a b) :
    m.canRead (S.T + 48#64) 8 = true ∧ m.canRead (S.T + 48#64 + 8#64) 8 = true ∧
      m.read64 (S.T + 48#64) = a ∧ m.read64 (S.T + 48#64 + 8#64) = b := by
  have e : S.T + 48#64 + 8#64 = S.T + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [e]
  unfold Sh.Mem Sh.Sav at hm
  generalize hR : (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ cb) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
    ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗ IO ∗ armcapRes S.pl S.ca S.cap ∗
    stackFrameAt S.T 304 ∗ AesGcmDebianCt.lib.dataInit S.pl ∗ g.F = R
  refine sat_ldp (F := (S.T ↦₆₄ g.c.regs.regs 29#5) ∗ ((S.T + 8#64) ↦₆₄ g.c.regs.regs 30#5) ∗
    ((S.T + 16#64) ↦₆₄ g.c.regs.regs 19#5) ∗ ((S.T + 24#64) ↦₆₄ g.c.regs.regs 20#5) ∗
    ((S.T + 32#64) ↦₆₄ g.c.regs.regs 21#5) ∗ ((S.T + 40#64) ↦₆₄ g.c.regs.regs 22#5) ∗ R)
    (Satisfies.of_eq hm (by rw [← hR]; ac_rfl))

/-- What every part of the walk knows. -/
structure World (S : Sh) (g1 g2 : Own) (stop₁ stop₂ : State → Prop) : Prop where
  H : Shared S
  G1 : Fine S g1
  G2 : Fine S g2
  A1 : g1.c.regs.regs 1#5 = S.inp
  A3 : g1.c.regs.regs 3#5 = S.out
  B1 : g2.c.regs.regs 1#5 = S.inp
  B3 : g2.c.regs.regs 3#5 = S.out
  ks : (g1.ks.drop 240).take 4 = (g2.ks.drop 240).take 4
  K : Cont S g1 g2 stop₁ stop₂

section
variable {S : Sh} {g1 g2 : Own} {stop₁ stop₂ : State → Prop} (W_ : World S g1 g2 stop₁ stop₂)
  {s1 s2 : State} (T : Two S.pl stop₁ stop₂ s1 s2)
  {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
  {v1 v2 : BitVec 5 → BitVec 128} (hC1 : (P S.pl S.ex).CodeLoaded m1)
  (hC2 : (P S.pl S.ex).CodeLoaded m2) (hi1 : Hi g1 r1) (hi2 : Hi g2 r2)
  {cb1 cb2 y1 y2 : List (BitVec 8)} (C : Ctx2 S cb1 cb2)
include W_ T hC1 hC2 hi1 hi2 C

/-- After the last call: `cmp w0, #0`, restore `x23`, `x24`, `cset w0, eq`, and the epilogue. -/
def FinOk (J : Nat) : Prop :=
  Ok J (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x000#12 false) ∧
  Ok (J + 1) (.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)) ∧
  Ok (J + 2) (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) ∧ EpiOk (J + 3)

theorem finish (J : Nat) (hJ : FinOk J) (r0 : r1 0#5 = r2 0#5)
    (hm1 : S.Mem g1 m1 cb1 (ioPost S.io S.inp S.out g1.x y1) (g1.c.regs.regs 23#5)
      (g1.c.regs.regs 24#5))
    (hm2 : S.Mem g2 m2 cb2 (ioPost S.io S.inp S.out g2.x y2) (g2.c.regs.regs 23#5)
      (g2.c.regs.regs 24#5))
    (l1 : y1.length = g1.x.length) (l2 : y2.length = g2.x.length) :
    Obs2 S.pl S.ex stop₁ stop₂ s1 s2 J r1 r2 S.T ps1 ps2 m1 m2 v1 v2 := by
  obtain ⟨o0, o1, o2, o3⟩ := hJ
  have hTal : S.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) W_.H.al
  refine sCmpW0 T hC1 hC2 J 0#5 (by decide) o0 ?_
  refine sLdpSp T hC1 hC2 (J+1) 23#5 24#5 (by decide) (by decide) _ o1 hTal (sav23 hm1)
    (sav23 hm2) ?_
  refine sCset T hC1 hC2 (J+2) 0#5 (by decide) .NE o2 ?_
  refine epi W_.H W_.G1 W_.G2 W_.A1 W_.A3 W_.B1 W_.B3 W_.ks W_.K (J+3) o3 T hC1 hC2
    (hi_upd (hi_upd (hi_upd hi1 _ _ (by decide)) _ _ (by decide)) _ _ (by decide))
    (hi_upd (hi_upd (hi_upd hi2 _ _ (by decide)) _ _ (by decide)) _ _ (by decide))
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, r0])
    hm1 hm2 C.c1 C.c2 C.pub l1 l2

/-- A callee failed: restore `x23`, `x24`, return 0. -/
theorem errExit
    (hm1 : S.Mem g1 m1 cb1 (ioPost S.io S.inp S.out g1.x y1) (g1.c.regs.regs 23#5)
      (g1.c.regs.regs 24#5))
    (hm2 : S.Mem g2 m2 cb2 (ioPost S.io S.inp S.out g2.x y2) (g2.c.regs.regs 23#5)
      (g2.c.regs.regs 24#5))
    (l1 : y1.length = g1.x.length) (l2 : y2.length = g2.x.length) :
    Obs2 S.pl S.ex stop₁ stop₂ s1 s2 150 r1 r2 S.T ps1 ps2 m1 m2 v1 v2 := by
  have hTal : S.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) W_.H.al
  refine sLdpSp T hC1 hC2 150 23#5 24#5 (by decide) (by decide) 0x30#64 (by decide +kernel) hTal
    (sav23 hm1) (sav23 hm2) ?_
  refine sMovz32 T hC1 hC2 151 0#5 (by decide) 0#16 (by decide +kernel) ?_
  refine sB T hC1 hC2 152 0xffffffffffffff3c#64 (by decide +kernel) 103 (by
    unfold at_; rw [BitVec.add_assoc]; rfl) ?_
  refine epi W_.H W_.G1 W_.G2 W_.A1 W_.A3 W_.B1 W_.B3 W_.ks W_.K 103 epiOk_enc T hC1 hC2
    (hi_upd (hi_upd (hi_upd hi1 _ _ (by decide)) _ _ (by decide)) _ _ (by decide))
    (hi_upd (hi_upd (hi_upd hi2 _ _ (by decide)) _ _ (by decide)) _ _ (by decide))
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte])
    hm1 hm2 C.c1 C.c2 C.pub l1 l2

/-- The `bl` of the last call at instruction `B` and everything after it, with `kk` bytes done. -/
theorem lastCall (B o : Nat) (hB : B < 153) {name : String} (hbl : blChk (65344 + 4 * B) name = true)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some o)
    (hw : W[B]? = some 0x94000000#32) (hJ : FinOk (B + 1)) (hG : GcmCall S o 5 true 304)
    (kk : Nat) (hkk : kk ≤ S.len)
    (a0 : r1 0#5 = S.ctx + 248#64) (b0 : r2 0#5 = S.ctx + 248#64)
    (a1 : r1 1#5 = S.inp + BitVec.ofNat 64 kk) (b1 : r2 1#5 = S.inp + BitVec.ofNat 64 kk)
    (a2 : r1 2#5 = S.out + BitVec.ofNat 64 kk) (b2 : r2 2#5 = S.out + BitVec.ofNat 64 kk)
    (a3 : r1 3#5 = BitVec.ofNat 64 (S.len - kk)) (b3 : r2 3#5 = BitVec.ofNat 64 (S.len - kk))
    (a4 : r1 4#5 = S.q) (b4 : r2 4#5 = S.q)
    (hm1 : S.Mem g1 m1 cb1 (prog S.io S.inp S.out g1.x g1.oo kk y1) (g1.c.regs.regs 23#5)
      (g1.c.regs.regs 24#5))
    (hm2 : S.Mem g2 m2 cb2 (prog S.io S.inp S.out g2.x g2.oo kk y2) (g2.c.regs.regs 23#5)
      (g2.c.regs.regs 24#5))
    (l1 : y1.length = kk) (l2 : y2.length = kk) :
    Obs2 S.pl S.ex stop₁ stop₂ s1 s2 B r1 r2 S.T ps1 ps2 m1 m2 v1 v2 := by
  have hTal : S.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) W_.H.al
  have hlen : S.len < 2 ^ 64 := by have := W_.H.len; omega
  refine oe_bl T.hc T.hP hbl hsym hw T.h1 T.h2 hC1 hC2 ?_
  have pre : ∀ (g : Own) (G : Fine S g) (s : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (cb y : List (BitVec 8)),
      r 0#5 = S.ctx + 248#64 → r 1#5 = S.inp + BitVec.ofNat 64 kk →
      r 2#5 = S.out + BitVec.ofNat 64 kk → r 3#5 = BitVec.ofNat 64 (S.len - kk) → r 4#5 = S.q →
      CtxOk S.pl (S.ctx + 704#64) cb →
      S.Mem g m cb (prog S.io S.inp S.out g.x g.oo kk y) (g.c.regs.regs 23#5)
        (g.c.regs.regs 24#5) →
      (mkS s (S.pl.base + BitVec.ofNat 64 o) (upd r 30#5 (at_ S.pl (B + 1))) S.T ps m v).mem ⊨
        gcmCryptPre true 304 S.pl
          ((S.ctx + 704#64, cb, false, g.ks), S.io, g.x.drop kk, g.oo.drop kk)
          (mkS s (S.pl.base + BitVec.ofNat 64 o) (upd r 30#5 (at_ S.pl (B + 1))) S.T ps m v) ∗
        AesGcmDebianCt.lib.dataInit S.pl ∗
        ((S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗
          ioPost S.io S.inp S.out (g.x.take kk) y ∗ armcapRes S.pl S.ca S.cap ∗
          S.Sav g (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) ∗ g.F) := by
    intro g G s r ps m v cb y e0 e1 e2 e3 e4 hc hm
    rw [gcmCryptPre_eq, gcmCtx_eq, region_frame _ 304 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, reduceIte, e0, e1, e2,
      bytesIn_false, sepConj_assoc, mkS_mem]
    rw [sat_pure_sep]
    refine ⟨⟨?_, ?_, fun _ => ?_⟩, ?_⟩
    · rw [e3, List.length_drop, G.x, BitVec.toNat_ofNat]; omega
    · rw [List.length_drop, List.length_drop, G.oo]
    · rw [e4, fnAddr_of (name := "aes_v8_ctr32_encrypt_blocks") (off := 7872) (by decide +kernel),
        fnAddr_of (name := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3") (off := 5248)
          (by decide +kernel)]
      exact W_.H.q
    · rw [sat_pure_sep]
      refine ⟨⟨hc, G.ksok⟩, ?_⟩
      unfold Sh.Mem prog at hm
      exact Satisfies.of_eq hm (by ac_rfl)
  have rounds : roundsOf g1.ks = roundsOf g2.ks := by
    unfold roundsOf
    apply uAt_congr
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) W_.ks
    simp only [List.getElem?_take, if_pos hk, List.getElem?_drop] at this
    simp only [List.getD_eq_getElem?_getD, this]
  refine hG stop₁ stop₂ T.hc
    (mkS s1 (S.pl.base + BitVec.ofNat 64 o) (upd r1 30#5 (at_ S.pl (B + 1))) S.T ps1 m1 v1)
    (mkS s2 (S.pl.base + BitVec.ofNat 64 o) (upd r2 30#5 (at_ S.pl (B + 1))) S.T ps2 m2 v2)
    ((S.ctx + 704#64, cb1, false, g1.ks), S.io, g1.x.drop kk, g1.oo.drop kk)
    ((S.ctx + 704#64, cb2, false, g2.ks), S.io, g2.x.drop kk, g2.oo.drop kk)
    ((S.ctx ↦ₛ g1.pm) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗ ((S.ctx + 948#64) ↦ₛ g1.rest) ∗
      ioPost S.io S.inp S.out (g1.x.take kk) y1 ∗ armcapRes S.pl S.ca S.cap ∗
      S.Sav g1 (g1.c.regs.regs 23#5) (g1.c.regs.regs 24#5) ∗ g1.F)
    ((S.ctx ↦ₛ g2.pm) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗ ((S.ctx + 948#64) ↦ₛ g2.rest) ∗
      ioPost S.io S.inp S.out (g2.x.take kk) y2 ∗ armcapRes S.pl S.ca S.cap ∗
      S.Sav g2 (g2.c.regs.regs 23#5) (g2.c.regs.regs 24#5) ∗ g2.F)
    ⟨rfl, rfl, T.h1, T.h2, hC1, hC2, rfl, hTal,
      by simp only [mkS, upd_apply, BitVec.reduceEq, reduceIte]⟩ ?_
    ⟨⟨rfl, C.pub, rfl, rounds⟩, rfl⟩ (pre g1 W_.G1 s1 r1 ps1 m1 v1 cb1 y1 a0 a1 a2 a3 a4 C.c1 hm1)
    (pre g2 W_.G2 s2 r2 ps2 m2 v2 cb2 y2 b0 b1 b2 b3 b4 C.c2 hm2) ?_
  · refine argsEq_of_lt (by decide) (fun i hi => ?_)
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp [mkS, upd, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4]
  intro f1 f2 R1 R2 hpost
  obtain ⟨hx0, cb1', cb2', y1', y2', hpub, hl1, hl2, P1, P2⟩ := hpost
  have post : ∀ (g : Own) (G : Fine S g) (s : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (cb' y y' : List (BitVec 8)) (f : State),
      r 0#5 = S.ctx + 248#64 → r 1#5 = S.inp + BitVec.ofNat 64 kk →
      r 2#5 = S.out + BitVec.ofNat 64 kk → y.length = kk → y'.length = (g.x.drop kk).length →
      let c := mkS s (S.pl.base + BitVec.ofNat 64 o) (upd r 30#5 (at_ S.pl (B + 1))) S.T ps m v
      Returns S.pl (gcmCtx S.pl (c.readReg64 .x0) (S.ctx + 704#64, cb', false, g.ks) ∗
        ioPost S.io (c.readReg64 .x1) (c.readReg64 .x2) (g.x.drop kk) y' ∗ stackFrame c 304)
        ((S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗
          ioPost S.io S.inp S.out (g.x.take kk) y ∗ armcapRes S.pl S.ca S.cap ∗
          S.Sav g (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) ∗ g.F) f →
      CtxOk S.pl (S.ctx + 704#64) cb' ∧
        S.Mem g f.mem cb' (ioPost S.io S.inp S.out g.x (y ++ y')) (g.c.regs.regs 23#5)
          (g.c.regs.regs 24#5) ∧ (y ++ y').length = g.x.length := by
    intro g G s r ps m v cb' y y' f e0 e1 e2 ly ly' c hP
    unfold Returns at hP
    rw [gcmCtx_eq, region_frame c 304 rfl (by omega) (by omega)] at hP
    simp only [c, mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, reduceIte, e0, e1, e2,
      bytesIn_false, sepConj_assoc] at hP
    rw [sat_pure_sep] at hP
    obtain ⟨⟨hc, _⟩, hP⟩ := hP
    have lx : kk ≤ g.x.length := by rw [G.x]; exact hkk
    have ly2 : y'.length = g.x.length - kk := by rw [ly', List.length_drop]
    refine ⟨hc, ?_, by rw [List.length_append]; omega⟩
    have e := ioPost_append S.io S.inp S.out (g.x.take kk) (g.x.drop kk) y y'
      (by rw [List.length_take]; omega) kk (by rw [List.length_take]; omega)
    rw [List.take_append_drop] at e
    unfold Sh.Mem
    rw [e]
    exact Satisfies.of_eq hP (by ac_rfl)
  have Q1 := post g1 W_.G1 s1 r1 ps1 m1 v1 cb1' y1 y1' f1 a0 a1 a2 l1 hl1 P1
  have Q2 := post g2 W_.G2 s2 r2 ps2 m2 v2 cb2' y2 y2' f2 b0 b1 b2 l2 hl2 P2
  have e1 : f1 = mkS f1 (at_ S.pl (B + 1)) f1.regs.regs S.T f1.pstate f1.mem f1.vregs.regs := by
    conv => lhs; rw [← mkS_self f1]
    rw [R1.pc, R1.sp]; simp [mkS, upd]
  have e2 : f2 = mkS f2 (at_ S.pl (B + 1)) f2.regs.regs S.T f2.pstate f2.mem f2.vregs.regs := by
    conv => lhs; rw [← mkS_self f2]
    rw [R2.pc, R2.sp]; simp [mkS, upd]
  have hi' : ∀ (g : Own) (s : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (f : State),
      Ret S.pl S.ex (mkS s (S.pl.base + BitVec.ofNat 64 o) (upd r 30#5 (at_ S.pl (B + 1))) S.T
        ps m v) f → Hi g r → Hi g f.regs.regs := by
    intro g s r ps m v f R h k k1 k2
    rw [R.kept k (by omega) (by omega)]
    exact (hi_upd h 30#5 _ (by decide)) k k1 k2
  refine oe_congr e1 e2 ?_
  have T' : Two S.pl stop₁ stop₂ f1 f2 := ⟨T.hc, R1.run, R2.run, T.hP⟩
  exact finish W_ T' R1.code R2.code (hi' g1 s1 r1 ps1 m1 v1 f1 R1 hi1)
    (hi' g2 s2 r2 ps2 m2 v2 f2 R2 hi2) ⟨Q1.1, Q2.1, hpub⟩ (B + 1) hJ hx0 Q1.2.1 Q2.2.1 Q1.2.2
    Q2.2.2

end

end AesGcmCtUpd
end

section
/-! # The bulk section: the first `gcm128` call, `armv8_aes_gcm_{en,de}crypt`, the length update -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtUpd

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

/-- The contract of `armv8_aes_gcm_{en,de}crypt` at text offset `o`, with the returned length. -/
abbrev ArmCall (S : Sh) (o : Nat) : Prop :=
  CallCT S.pl S.ex (S.pl.base + BitVec.ofNat 64 o) 6 armv8GcmPre armv8GcmPub
    (fun x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ =>
      armv8GcmPost S.pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ ∧
        f₁.regs.regs 0#5 = c₁.regs.regs 2#5 &&& 0xfffffffffffffff0#64 ∧
        f₂.regs.regs 0#5 = c₂.regs.regs 2#5 &&& 0xfffffffffffffff0#64)

theorem armv8GcmPre_eq (pl : Placement) (io : Option Bool) (roK roH : Bool)
    (ks x o xi ht ivb : List (BitVec 8)) (ca : BitVec 64) (cap : BitVec 32) (s : State) :
    armv8GcmPre pl ((io, roK, roH, ks, x, o, xi, ht, ivb), ca, cap) s =
      (⌜x.length = 16 * ((s.readReg64 .x2).toNat / 16) ∧ KsOk ks ∧ CapOk cap⌝ ∗
        bulkMem (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x5) (s.readReg64 .x4)
          (s.readReg64 .x3) (io, roK, roH, ks, x, o, xi, ht, ivb) ∗ armcapRes pl ca cap ∗
        stackFrame s 112) := rfl

theorem bulkMem_eq (inp out xiP ivP keyP : BitVec 64) (io : Option Bool) (roK roH : Bool)
    (ks x o xi ht ivb : List (BitVec 8)) :
    bulkMem inp out xiP ivP keyP (io, roK, roH, ks, x, o, xi, ht, ivb) =
      (⌜ks.length = 244 ∧ x.length % 16 = 0 ∧ x.length ≤ 2 ^ 36 ∧ NoSignedWrap inp x.length ∧
          o.length = x.length ∧ xi.length = 16 ∧ ht.length = 192 ∧ ivb.length = 16⌝ ∗
        ioPre io inp out x o ∗ (xiP ↦ₛ xi) ∗ bytesIn roH (xiP + 32#64) ht ∗ (ivP ↦ₛ ivb) ∗
        bytesIn roK keyP ks) := rfl

theorem bulkBack_eq (inp out xiP ivP keyP : BitVec 64) (y xi' ivb' : List (BitVec 8))
    (io : Option Bool) (roK roH : Bool) (ks x o xi ht ivb : List (BitVec 8)) :
    bulkBack inp out xiP ivP keyP y xi' ivb' (io, roK, roH, ks, x, o, xi, ht, ivb) =
      (ioPost io inp out x y ∗ (xiP ↦ₛ xi') ∗ bytesIn roH (xiP + 32#64) ht ∗ (ivP ↦ₛ ivb') ∗
        bytesIn roK keyP ks) := rfl

/-- `and xd, xn, #~15` rounds down to a multiple of 16. -/
theorem and_mask (j : Nat) (h : j < 2 ^ 64) :
    BitVec.ofNat 64 j &&& 0xfffffffffffffff0#64 = BitVec.ofNat 64 (16 * (j / 16)) := by
  have e : ∀ x : BitVec 64, x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h]
  omega

/-- The relocation-free instructions of the bulk section at `E`, which leaves for instruction
`J` (the last call's arguments). -/
def BulkOk (E J : Nat) (o7 o23 : BitVec 64) : Prop :=
  Ok E (.ldr .W32 .W32 false (.gpr 24#5) (.Offset (.gpr 19#5) 0x270#64)) ∧
  Ok (E + 1) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 3#5) .LSL 0) ∧
  Ok (E + 2) (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0) ∧
  Ok (E + 3) (.addSubShift .W32 .SUB (.gpr 24#5) .xzr (.gpr 24#5) .LSL 0) ∧
  Ok (E + 4) (.logicalImm .W64 .AND (.gpr 24#5) (.gpr 24#5) 0xf#64) ∧
  Ok (E + 5) (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 24#5) .LSL 0) ∧
  Ok (E + 7) (.cbz .W32 true (.gpr 0#5) o7) ∧
  Ok (E + 8) (.ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 19#5) 0x280#64)) ∧
  Ok (E + 9) (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 21#5) (.gpr 24#5) .LSL 0) ∧
  Ok (E + 10) (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 20#5) (.gpr 24#5) .LSL 0) ∧
  Ok (E + 11) (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 22#5) (.gpr 24#5) .LSL 0) ∧
  Ok (E + 12) (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 23#5) .LSL 0) ∧
  Ok (E + 13) (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 19#5) 0x138#12 false) ∧
  Ok (E + 15) (.addSubShift .W64 .ADD (.gpr 24#5) (.gpr 24#5) (.gpr 0#5) .LSL 0) ∧
  Ok (E + 16) (.ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x130#64)) ∧
  Ok (E + 17) (.addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 24#5) .LSL 0) ∧
  Ok (E + 18) (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 19#5) 0x2b8#64)) ∧
  Ok (E + 19) (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 0#5) .LSL 0) ∧
  Ok (E + 20) (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr 21#5) (.gpr 24#5) .LSL 0) ∧
  Ok (E + 21) (.addSubShift .W64 .SUB (.gpr 20#5) (.gpr 20#5) (.gpr 24#5) .LSL 0) ∧
  Ok (E + 22) (.str .X64 (.gpr 1#5) (.Offset (.gpr 19#5) 0x130#64)) ∧
  Ok (E + 23) (.b o23) ∧
  at_ ⟨0, fun _ => 0, fun _ => false, fun _ => false, fun _ => false⟩ (E + 7) + o7 =
    at_ ⟨0, fun _ => 0, fun _ => false, fun _ => false, fun _ => false⟩ 150 ∧
  at_ ⟨0, fun _ => 0, fun _ => false, fun _ => false, fun _ => false⟩ (E + 23) + o23 =
    at_ ⟨0, fun _ => 0, fun _ => false, fun _ => false, fun _ => false⟩ J

/-- A branch offset checked at base 0 holds at every base. -/
theorem at_base (pl pl0 : Placement) (h0 : pl0.base = 0#64) (a b : Nat) (o : BitVec 64)
    (h : at_ pl0 a + o = at_ pl0 b) : at_ pl a + o = at_ pl b := by
  unfold at_ at h ⊢
  rw [h0, BitVec.zero_add, BitVec.zero_add] at h
  rw [BitVec.add_assoc, h]

/-- What the walk leaves behind at the instructions before the last call: `kk` bytes done. -/
abbrev AtTail (S : Sh) (g1 g2 : Own) (stop₁ stop₂ : State → Prop) (J : Nat) : Prop :=
  ∀ (s1 s2 : State), Two S.pl stop₁ stop₂ s1 s2 →
    ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
      (v1 v2 : BitVec 5 → BitVec 128), (P S.pl S.ex).CodeLoaded m1 → (P S.pl S.ex).CodeLoaded m2 →
    Hi g1 r1 → Hi g2 r2 → ∀ (cb1 cb2 y1 y2 : List (BitVec 8)), Ctx2 S cb1 cb2 →
    ∀ kk : Nat, kk ≤ S.len → y1.length = kk → y2.length = kk →
    (∀ r ∈ [(r1, 19#5, S.ctx), (r2, 19#5, S.ctx), (r1, 4#5, S.q), (r2, 4#5, S.q),
      (r1, 20#5, BitVec.ofNat 64 (S.len - kk)), (r2, 20#5, BitVec.ofNat 64 (S.len - kk)),
      (r1, 21#5, S.out + BitVec.ofNat 64 kk), (r2, 21#5, S.out + BitVec.ofNat 64 kk),
      (r1, 22#5, S.inp + BitVec.ofNat 64 kk), (r2, 22#5, S.inp + BitVec.ofNat 64 kk)],
      r.1 r.2.1 = r.2.2) →
    r1 23#5 = S.ctx + 248#64 → r2 23#5 = S.ctx + 248#64 →
    S.Mem g1 m1 cb1 (prog S.io S.inp S.out g1.x g1.oo kk y1) (g1.c.regs.regs 23#5)
      (g1.c.regs.regs 24#5) →
    S.Mem g2 m2 cb2 (prog S.io S.inp S.out g2.x g2.oo kk y2) (g2.c.regs.regs 23#5)
      (g2.c.regs.regs 24#5) →
    Obs2 S.pl S.ex stop₁ stop₂ s1 s2 J r1 r2 S.T ps1 ps2 m1 m2 v1 v2

/-- Equal public context bytes give equal fields in the public ranges. -/
theorem pub_uAt {cb1 cb2 : List (BitVec 8)} (h1 : cb1.length = 448) (h2 : cb2.length = 448)
    (e : ctxPubBytes cb1 = ctxPubBytes cb2) (n off : Nat) (ho : 360 ≤ off) (hn : off + n ≤ 400) :
    uAt n cb1 off = uAt n cb2 off := by
  unfold ctxPubBytes at e
  obtain ⟨_, e⟩ := List.append_inj e (by simp; omega)
  exact uAt_slice n cb1 cb2 360 off 0 40 e ho hn rfl

section
variable {S : Sh} {g1 g2 : Own} {stop₁ stop₂ : State → Prop} (W_ : World S g1 g2 stop₁ stop₂)
include W_

theorem bulk (E J : Nat) (o7 o23 : BitVec 64) (hE : BulkOk E J o7 o23) (hE7 : E + 24 ≤ 153)
    {nameG nameA : String} {oG oA frG : Nat}
    (hblG : blChk (65344 + 4 * (E + 6)) nameG = true)
    (hsymG : lookup nameG opensslDebianAesGcmCtText.symbols = some oG)
    (hwG : W[E + 6]? = some 0x94000000#32) (hG : GcmCall S oG 4 false frG)
    (hfr : frG = 176 ∨ frG = 144)
    (hblA : blChk (65344 + 4 * (E + 14)) nameA = true)
    (hsymA : lookup nameA opensslDebianAesGcmCtText.symbols = some oA)
    (hwA : W[E + 14]? = some 0x94000000#32) (hA : ArmCall S oA)
    (hk : AtTail S g1 g2 stop₁ stop₂ J)
    {s1 s2 : State} (T : Two S.pl stop₁ stop₂ s1 s2)
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (hC1 : (P S.pl S.ex).CodeLoaded m1)
    (hC2 : (P S.pl S.ex).CodeLoaded m2) (hi1 : Hi g1 r1) (hi2 : Hi g2 r2)
    {cb1 cb2 : List (BitVec 8)} (C : Ctx2 S cb1 cb2) (h512 : 512 ≤ S.len)
    (a1 : r1 1#5 = S.inp) (b1 : r2 1#5 = S.inp)
    (a3 : r1 3#5 = S.out) (b3 : r2 3#5 = S.out)
    (a19 : r1 19#5 = S.ctx) (b19 : r2 19#5 = S.ctx)
    (a20 : r1 20#5 = BitVec.ofNat 64 S.len) (b20 : r2 20#5 = BitVec.ofNat 64 S.len)
    (a21 : r1 21#5 = S.out) (b21 : r2 21#5 = S.out)
    (a22 : r1 22#5 = S.inp) (b22 : r2 22#5 = S.inp)
    (a23 : r1 23#5 = S.ctx + 248#64) (b23 : r2 23#5 = S.ctx + 248#64)
    (hm1 : S.Mem g1 m1 cb1 (ioPre S.io S.inp S.out g1.x g1.oo) (g1.c.regs.regs 23#5)
      (g1.c.regs.regs 24#5))
    (hm2 : S.Mem g2 m2 cb2 (ioPre S.io S.inp S.out g2.x g2.oo) (g2.c.regs.regs 23#5)
      (g2.c.regs.regs 24#5)) :
    Obs2 S.pl S.ex stop₁ stop₂ s1 s2 E r1 r2 S.T ps1 ps2 m1 m2 v1 v2 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o7', o8, o9, o10, o11, o12, o13, o15, o16, o17, o18, o19, o20,
    o21, o22, o23', e7, e23⟩ := hE
  have hTal : S.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) W_.H.al
  have hlen : S.len < 2 ^ 64 := by have := W_.H.len; omega
  -- the number of bytes to the block boundary
  obtain ⟨mres, hmres⟩ : ∃ n, n = uAt 4 cb1 376 := ⟨_, rfl⟩
  have hmres2 : uAt 4 cb2 376 = mres := by
    rw [hmres, pub_uAt C.c1.1 C.c2.1 C.pub 4 376 (by omega) (by omega)]
  obtain ⟨res, hres⟩ : ∃ res : Nat, res = (16 - mres % 16) % 16 := ⟨_, rfl⟩
  have hres16 : res < 16 := by omega
  have e270 : S.ctx + 0x270#64 = S.ctx + 248#64 + BitVec.ofNat 64 376 := by
    rw [BitVec.add_assoc]; rfl
  have rd270 : ∀ (g : Own) (m : Memory) (cb : List (BitVec 8)) (IO : SepProp) (a b : BitVec 64),
      S.Mem g m cb IO a b → cb.length = 448 → uAt 4 cb 376 = mres →
      m.canRead (S.ctx + 0x270#64) 4 = true ∧
      (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32
        (BitVec.zeroExtend 64 (m.read32 (S.ctx + 0x270#64)))) &&& 0xf#64) =
          BitVec.ofNat 64 res := by
    intro g m cb IO a b hm hl hv
    have hrd : Readable m (S.ctx + 248#64) cb := by
      unfold Sh.Mem at hm
      refine readable_of_rw (F := (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
        ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗ IO ∗
        armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗ AesGcmDebianCt.lib.dataInit S.pl ∗
        S.Sav g a b ∗ g.F) (Satisfies.of_eq hm (by ac_rfl))
    refine ⟨by rw [e270]; exact canRead_slice hrd 376 4 (by omega), ?_⟩
    have v : (m.read32 (S.ctx + 0x270#64)).toNat = mres := by
      rw [e270, read32_uAt hrd 376 (by omega), hv]
    generalize m.read32 (S.ctx + 0x270#64) = w at v
    apply BitVec.eq_of_toNat_eq
    have e : (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
    rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod]
    have := w.isLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have R1 := rd270 g1 m1 cb1 _ _ _ hm1 C.c1.1 hmres.symm
  have R2 := rd270 g2 m2 cb2 _ _ _ hm2 C.c2.1 hmres2
  refine sLdrW T hC1 hC2 E 24#5 19#5 (by decide) (by decide) 0x270#64 o0 (a19.trans b19.symm)
    (by rw [a19]; exact R1.1) (by rw [b19]; exact R2.1) ?_
  refine sMov T hC1 hC2 (E+1) 2#5 3#5 (by decide) (by decide) o1 ?_
  refine sMov T hC1 hC2 (E+2) 0#5 23#5 (by decide) (by decide) o2 ?_
  refine sNeg32 T hC1 hC2 (E+3) 24#5 24#5 (by decide) (by decide) o3 ?_
  refine sAnd T hC1 hC2 (E+4) 24#5 24#5 (by decide) (by decide) 0xf#64 o4 ?_
  refine sMov T hC1 hC2 (E+5) 3#5 24#5 (by decide) (by decide) o5 ?_
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, a3, b3, a23, b23, a19,
    b19, R1.2, R2.2]
  refine oe_bl T.hc T.hP hblG hsymG hwG T.h1 T.h2 hC1 hC2 ?_
  -- the registers at the first call
  obtain ⟨q1, hq1⟩ : ∃ q : BitVec 5 → BitVec 64, q = upd (upd (upd (upd (upd (upd (upd r1 24#5
      (BitVec.zeroExtend 64 (m1.read32 (S.ctx + 0x270#64)))) 2#5 S.out) 0#5 (S.ctx + 248#64))
      24#5 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32
        (BitVec.zeroExtend 64 (m1.read32 (S.ctx + 0x270#64)))))) 24#5 (BitVec.ofNat 64 res)) 3#5
      (BitVec.ofNat 64 res)) 30#5 (at_ S.pl (E + 6 + 1)) := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q : BitVec 5 → BitVec 64, q = upd (upd (upd (upd (upd (upd (upd r2 24#5
      (BitVec.zeroExtend 64 (m2.read32 (S.ctx + 0x270#64)))) 2#5 S.out) 0#5 (S.ctx + 248#64))
      24#5 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32
        (BitVec.zeroExtend 64 (m2.read32 (S.ctx + 0x270#64)))))) 24#5 (BitVec.ofNat 64 res)) 3#5
      (BitVec.ofNat 64 res)) 30#5 (at_ S.pl (E + 6 + 1)) := ⟨_, rfl⟩
  rw [← hq1, ← hq2]
  have Q : ∀ (g : Own) (r q : BitVec 5 → BitVec 64) (w : BitVec 64),
      q = upd (upd (upd (upd (upd (upd (upd r 24#5 w) 2#5 S.out) 0#5 (S.ctx + 248#64))
        24#5 (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 w))) 24#5 (BitVec.ofNat 64 res)) 3#5
        (BitVec.ofNat 64 res)) 30#5 (at_ S.pl (E + 6 + 1)) → r 1#5 = S.inp → Hi g r →
      q 0#5 = S.ctx + 248#64 ∧ q 1#5 = S.inp ∧ q 2#5 = S.out ∧ q 3#5 = BitVec.ofNat 64 res ∧
      q 30#5 = at_ S.pl (E + 6 + 1) ∧ q 24#5 = BitVec.ofNat 64 res ∧
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → k ≠ 24#5 → q k = r k) ∧ Hi g q := by
    intro g r q w hq h1 hi
    subst hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 6 simp only [upd_apply, BitVec.reduceEq, reduceIte, h1]
    · intro k k1 k2 k24
      have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := by
        intro j hj e; subst e; omega
      simp only [upd_apply, if_neg k24, if_neg (ne 30#5 (by decide)), if_neg (ne 3#5 (by decide)),
        if_neg (ne 0#5 (by decide)), if_neg (ne 2#5 (by decide))]
    · exact hi_upd (hi_upd (hi_upd (hi_upd (hi_upd (hi_upd (hi_upd hi _ _ (by decide)) _ _
        (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _
        (by decide)
  have K1 := Q g1 r1 q1 _ hq1 a1 hi1
  have K2 := Q g2 r2 q2 _ hq2 b1 hi2
  clear hq1 hq2 Q
  obtain ⟨c0, c1, c2, c3, c30, c24, ck1, ci1⟩ := K1
  obtain ⟨d0, d1, d2, d3, d30, d24, ck2, ci2⟩ := K2
  have hfr1 : frG ≤ 176 := by omega
  have split : stackFrameAt S.T 304 =
      stackFrameAt (S.T - BitVec.ofNat 64 frG) (304 - frG) ∗ stackFrameAt S.T frG :=
    frame_split S.T frG (304 - frG) 304 (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the frame of the first call
  obtain ⟨FG, hFG⟩ : ∃ FG : Own → List (BitVec 8) → SepProp, FG = fun g (_ : List (BitVec 8)) =>
      (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗
      ioPre S.io (S.inp + BitVec.ofNat 64 res) (S.out + BitVec.ofNat 64 res) (g.x.drop res)
        (g.oo.drop res) ∗ armcapRes S.pl S.ca S.cap ∗
      stackFrameAt (S.T - BitVec.ofNat 64 frG) (304 - frG) ∗
      S.Sav g (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) ∗ g.F := ⟨_, rfl⟩
  have pre : ∀ (g : Own) (G : Fine S g) (s : State) (q : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (cb : List (BitVec 8)),
      q 0#5 = S.ctx + 248#64 → q 1#5 = S.inp → q 2#5 = S.out → q 3#5 = BitVec.ofNat 64 res →
      CtxOk S.pl (S.ctx + 704#64) cb →
      S.Mem g m cb (ioPre S.io S.inp S.out g.x g.oo) (g.c.regs.regs 23#5)
        (g.c.regs.regs 24#5) →
      (mkS s (S.pl.base + BitVec.ofNat 64 oG) q S.T ps m v).mem ⊨
        gcmCryptPre false frG S.pl
          ((S.ctx + 704#64, cb, false, g.ks), S.io, g.x.take res, g.oo.take res)
          (mkS s (S.pl.base + BitVec.ofNat 64 oG) q S.T ps m v) ∗
        AesGcmDebianCt.lib.dataInit S.pl ∗ FG g cb := by
    intro g G s q ps m v cb e0 e1 e2 e3 hc hm
    have lx : res ≤ g.x.length := by rw [G.x]; omega
    rw [hFG, gcmCryptPre_eq, gcmCtx_eq, region_frame _ frG (by omega) (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, BitVec.reduceEq, reduceIte, e0, e1, e2, bytesIn_false,
      sepConj_assoc, mkS_mem]
    rw [sat_pure_sep]
    refine ⟨⟨?_, ?_, fun h => absurd h (by decide)⟩, ?_⟩
    · rw [e3, List.length_take, Nat.min_eq_left lx, BitVec.toNat_ofNat]; omega
    · rw [List.length_take, List.length_take, G.oo]
    · rw [sat_pure_sep]
      refine ⟨⟨hc, G.ksok⟩, ?_⟩
      have e := prog_split S.io S.inp S.out g.x g.oo 0 res [] G.oo (by omega)
      rw [prog_zero] at e
      simp only [List.take_zero, ioPost_nil, emp_sepConj, List.drop_zero, Nat.zero_add,
        BitVec.ofNat_eq_ofNat, BitVec.add_zero] at e
      unfold Sh.Mem at hm
      rw [e, split] at hm
      exact Satisfies.of_eq hm (by ac_rfl)
  have rounds : roundsOf g1.ks = roundsOf g2.ks := by
    unfold roundsOf
    apply uAt_congr
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) W_.ks
    simp only [List.getElem?_take, if_pos hk, List.getElem?_drop] at this
    simp only [List.getD_eq_getElem?_getD, this]
  refine hG stop₁ stop₂ T.hc
    (mkS s1 (S.pl.base + BitVec.ofNat 64 oG) q1 S.T ps1 m1 v1)
    (mkS s2 (S.pl.base + BitVec.ofNat 64 oG) q2 S.T ps2 m2 v2)
    ((S.ctx + 704#64, cb1, false, g1.ks), S.io, g1.x.take res, g1.oo.take res)
    ((S.ctx + 704#64, cb2, false, g2.ks), S.io, g2.x.take res, g2.oo.take res)
    (FG g1 cb1) (FG g2 cb2)
    ⟨rfl, rfl, T.h1, T.h2, hC1, hC2, rfl, hTal, c30.trans d30.symm⟩ ?_
    ⟨⟨rfl, C.pub, rfl, rounds⟩, rfl⟩ (pre g1 W_.G1 s1 q1 ps1 m1 v1 cb1 c0 c1 c2 c3 C.c1 hm1)
    (pre g2 W_.G2 s2 q2 ps2 m2 v2 cb2 d0 d1 d2 d3 C.c2 hm2) ?_
  · refine argsEq_of_lt (by decide) (fun i hi => ?_)
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [c0.trans d0.symm, c1.trans d1.symm, c2.trans d2.symm, c3.trans d3.symm]
  intro f1 f2 F1 F2 hpost
  obtain ⟨hx0, cb1', cb2', y1, y2, hpub, hl1, hl2, P1, P2⟩ := hpost
  have post : ∀ (g : Own) (G : Fine S g) (s : State) (q : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (cb cb' y : List (BitVec 8)) (f : State),
      q 0#5 = S.ctx + 248#64 → q 1#5 = S.inp → q 2#5 = S.out →
      y.length = (g.x.take res).length →
      let c := mkS s (S.pl.base + BitVec.ofNat 64 oG) q S.T ps m v
      Returns S.pl (gcmCtx S.pl (c.readReg64 .x0) (S.ctx + 704#64, cb', false, g.ks) ∗
        ioPost S.io (c.readReg64 .x1) (c.readReg64 .x2) (g.x.take res) y ∗ stackFrame c frG)
        (FG g cb) f →
      CtxOk S.pl (S.ctx + 704#64) cb' ∧
        S.Mem g f.mem cb' (prog S.io S.inp S.out g.x g.oo res y) (g.c.regs.regs 23#5)
          (g.c.regs.regs 24#5) ∧ y.length = res := by
    intro g G s q ps m v cb cb' y f e0 e1 e2 ly c hP
    unfold Returns at hP
    rw [hFG, gcmCtx_eq, region_frame c frG (by omega) (by omega) (by omega)] at hP
    simp only [c, mkS_sp, mkS_readGpr, BitVec.reduceEq, reduceIte, e0, e1, e2, bytesIn_false,
      sepConj_assoc] at hP
    rw [sat_pure_sep] at hP
    obtain ⟨⟨hc, _⟩, hP⟩ := hP
    refine ⟨hc, ?_, by rw [ly, List.length_take, G.x]; omega⟩
    unfold Sh.Mem prog
    rw [split]
    exact Satisfies.of_eq hP (by ac_rfl)
  have P1' := post g1 W_.G1 s1 q1 ps1 m1 v1 cb1 cb1' y1 f1 c0 c1 c2 hl1 P1
  have P2' := post g2 W_.G2 s2 q2 ps2 m2 v2 cb2 cb2' y2 f2 d0 d1 d2 hl2 P2
  clear P1 P2 post pre hFG
  have e1 : f1 = mkS f1 (at_ S.pl (E + 7)) f1.regs.regs S.T f1.pstate f1.mem f1.vregs.regs := by
    conv => lhs; rw [← mkS_self f1]
    rw [F1.pc, F1.sp, show E + 7 = E + 6 + 1 from rfl, ← c30]; rfl
  have e2 : f2 = mkS f2 (at_ S.pl (E + 7)) f2.regs.regs S.T f2.pstate f2.mem f2.vregs.regs := by
    conv => lhs; rw [← mkS_self f2]
    rw [F2.pc, F2.sp, show E + 7 = E + 6 + 1 from rfl, ← d30]; rfl
  refine oe_congr e1 e2 ?_
  have T' : Two S.pl stop₁ stop₂ f1 f2 := ⟨T.hc, F1.run, F2.run, T.hP⟩
  have kept : ∀ (s : State) (q : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (f : State),
      Ret S.pl S.ex (mkS s (S.pl.base + BitVec.ofNat 64 oG) q S.T ps m v) f →
      ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f.regs.regs k = q k :=
    fun _ _ _ _ _ _ F k k1 k2 => F.kept k k1 k2
  have k1 := kept s1 q1 ps1 m1 v1 f1 F1
  have k2 := kept s2 q2 ps2 m2 v2 f2 F2
  have fC1 := F1.code
  have fC2 := F2.code
  clear F1 F2 e1 e2 kept
  have hi1' : Hi g1 f1.regs.regs := fun k h1 h2 =>
    (k1 k (by omega) (by omega)).trans (ci1 k h1 h2)
  have hi2' : Hi g2 f2.regs.regs := fun k h1 h2 =>
    (k2 k (by omega) (by omega)).trans (ci2 k h1 h2)
  have f19 : f1.regs.regs 19#5 = S.ctx :=
    (k1 _ (by decide) (by decide)).trans ((ck1 _ (by decide) (by decide) (by decide)).trans a19)
  have g19 : f2.regs.regs 19#5 = S.ctx :=
    (k2 _ (by decide) (by decide)).trans ((ck2 _ (by decide) (by decide) (by decide)).trans b19)
  have f20 : f1.regs.regs 20#5 = BitVec.ofNat 64 S.len :=
    (k1 _ (by decide) (by decide)).trans ((ck1 _ (by decide) (by decide) (by decide)).trans a20)
  have g20 : f2.regs.regs 20#5 = BitVec.ofNat 64 S.len :=
    (k2 _ (by decide) (by decide)).trans ((ck2 _ (by decide) (by decide) (by decide)).trans b20)
  have f21 : f1.regs.regs 21#5 = S.out :=
    (k1 _ (by decide) (by decide)).trans ((ck1 _ (by decide) (by decide) (by decide)).trans a21)
  have g21 : f2.regs.regs 21#5 = S.out :=
    (k2 _ (by decide) (by decide)).trans ((ck2 _ (by decide) (by decide) (by decide)).trans b21)
  have f22 : f1.regs.regs 22#5 = S.inp :=
    (k1 _ (by decide) (by decide)).trans ((ck1 _ (by decide) (by decide) (by decide)).trans a22)
  have g22 : f2.regs.regs 22#5 = S.inp :=
    (k2 _ (by decide) (by decide)).trans ((ck2 _ (by decide) (by decide) (by decide)).trans b22)
  have f23 : f1.regs.regs 23#5 = S.ctx + 248#64 :=
    (k1 _ (by decide) (by decide)).trans ((ck1 _ (by decide) (by decide) (by decide)).trans a23)
  have g23 : f2.regs.regs 23#5 = S.ctx + 248#64 :=
    (k2 _ (by decide) (by decide)).trans ((ck2 _ (by decide) (by decide) (by decide)).trans b23)
  have f24 : f1.regs.regs 24#5 = BitVec.ofNat 64 res := (k1 _ (by decide) (by decide)).trans c24
  have g24 : f2.regs.regs 24#5 = BitVec.ofNat 64 res := (k2 _ (by decide) (by decide)).trans d24
  have C' : Ctx2 S cb1' cb2' := ⟨P1'.1, P2'.1, hpub⟩
  obtain ⟨_, hm1', ly1⟩ := P1'
  obtain ⟨_, hm2', ly2⟩ := P2'
  clear k1 k2 ck1 ck2
  generalize f1.regs.regs = t1 at hi1' f19 f20 f21 f22 f23 f24 hx0 ⊢
  generalize f2.regs.regs = t2 at hi2' g19 g20 g21 g22 g23 g24 hx0 ⊢
  generalize f1.mem = n1 at hm1' fC1 ⊢
  generalize f2.mem = n2 at hm2' fC2 ⊢
  generalize f1.pstate = qs1
  generalize f2.pstate = qs2
  generalize f1.vregs.regs = w1
  generalize f2.vregs.regs = w2
  have br7 : at_ S.pl (E + 7) + o7 = at_ S.pl 150 := at_base S.pl _ rfl _ _ _ e7
  by_cases h0 : (t1 0#5).truncate 32 = 0#32
  case neg =>
    have h0' : ¬ (t2 0#5).truncate 32 = 0#32 := by rw [← hx0]; exact h0
    refine sCbnz32 T' fC1 fC2 (E+7) 0#5 (by decide) o7 o7' 150 (by rw [if_neg h0]; exact br7)
      (by rw [if_neg h0']; exact br7) ?_
    have done : ∀ (g : Own) (G : Fine S g) (m : Memory) (cb y : List (BitVec 8)),
        y.length = res → S.Mem g m cb (prog S.io S.inp S.out g.x g.oo res y)
          (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) →
        ∃ y' : List (BitVec 8), y'.length = g.x.length ∧
          S.Mem g m cb (ioPost S.io S.inp S.out g.x y') (g.c.regs.regs 23#5)
            (g.c.regs.regs 24#5) := by
      intro g G m cb y ly hm
      unfold Sh.Mem at hm
      have hm' : m ⊨ prog S.io S.inp S.out g.x g.oo res y ∗
          ((S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ cb) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
          ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗
          armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗
          AesGcmDebianCt.lib.dataInit S.pl ∗
          S.Sav g (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) ∗ g.F) :=
        Satisfies.of_eq hm (by ac_rfl)
      obtain ⟨y', ly', h'⟩ := prog_done hm' G.oo (by rw [G.x]; omega) ly
      refine ⟨y', ly', ?_⟩
      unfold Sh.Mem
      exact Satisfies.of_eq h' (by ac_rfl)
    obtain ⟨z1, lz1, M1⟩ := done g1 W_.G1 n1 cb1' y1 ly1 hm1'
    obtain ⟨z2, lz2, M2⟩ := done g2 W_.G2 n2 cb2' y2 ly2 hm2'
    exact errExit W_ T' fC1 fC2 hi1' hi2' C' M1 M2 lz1 lz2
  have h0' : (t2 0#5).truncate 32 = 0#32 := by rw [← hx0]; exact h0
  refine sCbnz32 T' fC1 fC2 (E+7) 0#5 (by decide) o7 o7' (E + 8)
    (by rw [if_pos h0]; exact at_succ _ _) (by rw [if_pos h0']; exact at_succ _ _) ?_
  -- the context in pieces
  obtain ⟨a1p, s1p, L1, xi1, t1p, Ln1, hcb1⟩ := cb_pieces cb1' C'.c1.1
  obtain ⟨a2p, s2p, L2, xi2, t2p, Ln2, hcb2⟩ := cb_pieces cb2' C'.c2.1
  have hpubP := C'.pub
  rw [hcb1, hcb2] at hpubP
  obtain ⟨es, eL, et⟩ := ctxPub_pieces_eq Ln1 Ln2 hpubP
  subst eL
  -- the number of bytes of the bulk call
  obtain ⟨n, hn⟩ : ∃ n : Nat, n = 16 * ((S.len - res) / 16) := ⟨_, rfl⟩
  have hrn : res + n ≤ S.len := by omega
  have split112 : stackFrameAt S.T 304 =
      stackFrameAt (S.T - 112#64) 192 ∗ stackFrameAt S.T 112 :=
    frame_split S.T 112 192 304 rfl rfl (by omega) rfl (by omega)
  have kpR : ∀ (g : Own) (m : Memory) (cb : List (BitVec 8)) (IO : SepProp) (a b : BitVec 64),
      S.Mem g m cb IO a b → CtxOk S.pl (S.ctx + 704#64) cb →
      m.canRead (S.ctx + 0x280#64) 8 = true ∧ m.read64 (S.ctx + 0x280#64) = S.ctx + 704#64 := by
    intro g m cb IO a b hm hc
    have hrd : Readable m (S.ctx + 248#64) cb := by
      unfold Sh.Mem at hm
      refine readable_of_rw (F := (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
        ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗ IO ∗
        armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗ AesGcmDebianCt.lib.dataInit S.pl ∗
        S.Sav g a b ∗ g.F) (Satisfies.of_eq hm (by ac_rfl))
    have e : S.ctx + 0x280#64 = S.ctx + 248#64 + BitVec.ofNat 64 392 := by
      rw [BitVec.add_assoc]; rfl
    have l := hc.1
    refine ⟨by rw [e]; exact canRead_slice hrd 392 8 (by omega), ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [e, load64_at hrd 392 (by omega), hc.2.2.2.2.1]
  have K1 := kpR g1 n1 cb1' _ _ _ hm1' C'.c1
  have K2 := kpR g2 n2 cb2' _ _ _ hm2' C'.c2
  refine sLdr T' fC1 fC2 (E+8) 3#5 19#5 (by decide) (by decide) 0x280#64 o8
    (f19.trans g19.symm) (by rw [f19]; exact K1.1) (by rw [g19]; exact K2.1) ?_
  refine sAdd T' fC1 fC2 (E+9) 1#5 21#5 24#5 (by decide) (by decide) (by decide) o9 ?_
  refine sSub T' fC1 fC2 (E+10) 2#5 20#5 24#5 (by decide) (by decide) (by decide) o10 ?_
  refine sAdd T' fC1 fC2 (E+11) 0#5 22#5 24#5 (by decide) (by decide) (by decide) o11 ?_
  refine sMov T' fC1 fC2 (E+12) 4#5 23#5 (by decide) (by decide) o12 ?_
  refine sAddImm T' fC1 fC2 (E+13) 5#5 19#5 (by decide) (by decide) 0x138#12 o13 ?_
  have hsub : BitVec.ofNat 64 S.len - BitVec.ofNat 64 res = BitVec.ofNat 64 (S.len - res) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e138 : S.ctx + BitVec.zeroExtend 64 (0x138#12) = S.ctx + 248#64 + 64#64 := by
    rw [BitVec.add_assoc]; rfl
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, f19, g19, f20, g20, f21,
    g21, f22, g22, f23, g23, f24, g24, K1.2, K2.2, hsub, e138]
  refine oe_bl T'.hc T'.hP hblA hsymA hwA T'.h1 T'.h2 fC1 fC2 ?_
  obtain ⟨p1, hp1⟩ : ∃ q : BitVec 5 → BitVec 64, q = upd (upd (upd (upd (upd (upd (upd t1 3#5
      (S.ctx + 704#64)) 1#5 (S.out + BitVec.ofNat 64 res)) 2#5 (BitVec.ofNat 64 (S.len - res)))
      0#5 (S.inp + BitVec.ofNat 64 res)) 4#5 (S.ctx + 248#64)) 5#5 (S.ctx + 248#64 + 64#64))
      30#5 (at_ S.pl (E + 14 + 1)) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ q : BitVec 5 → BitVec 64, q = upd (upd (upd (upd (upd (upd (upd t2 3#5
      (S.ctx + 704#64)) 1#5 (S.out + BitVec.ofNat 64 res)) 2#5 (BitVec.ofNat 64 (S.len - res)))
      0#5 (S.inp + BitVec.ofNat 64 res)) 4#5 (S.ctx + 248#64)) 5#5 (S.ctx + 248#64 + 64#64))
      30#5 (at_ S.pl (E + 14 + 1)) := ⟨_, rfl⟩
  rw [← hp1, ← hp2]
  have Q : ∀ (g : Own) (t p : BitVec 5 → BitVec 64),
      p = upd (upd (upd (upd (upd (upd (upd t 3#5 (S.ctx + 704#64)) 1#5
        (S.out + BitVec.ofNat 64 res)) 2#5 (BitVec.ofNat 64 (S.len - res))) 0#5
        (S.inp + BitVec.ofNat 64 res)) 4#5 (S.ctx + 248#64)) 5#5 (S.ctx + 248#64 + 64#64))
        30#5 (at_ S.pl (E + 14 + 1)) → Hi g t →
      p 0#5 = S.inp + BitVec.ofNat 64 res ∧ p 1#5 = S.out + BitVec.ofNat 64 res ∧
      p 2#5 = BitVec.ofNat 64 (S.len - res) ∧ p 3#5 = S.ctx + 704#64 ∧
      p 4#5 = S.ctx + 248#64 ∧ p 5#5 = S.ctx + 248#64 + 64#64 ∧
      p 30#5 = at_ S.pl (E + 14 + 1) ∧
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → p k = t k) ∧ Hi g p := by
    intro g t p hp hi
    subst hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 7 simp only [upd_apply, BitVec.reduceEq, reduceIte]
    · intro k k1 k2
      have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := by
        intro j hj e; subst e; omega
      simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 3#5 (by decide)),
        if_neg (ne 0#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)),
        if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide))]
    · exact hi_upd (hi_upd (hi_upd (hi_upd (hi_upd (hi_upd (hi_upd hi _ _ (by decide)) _ _
        (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _
        (by decide)
  have K1' := Q g1 t1 p1 hp1 hi1'
  have K2' := Q g2 t2 p2 hp2 hi2'
  clear hp1 hp2 Q
  obtain ⟨c0', c1', c2', c3', c4', c5', c30', ck1, ci1'⟩ := K1'
  obtain ⟨d0', d1', d2', d3', d4', d5', d30', ck2, ci2'⟩ := K2'
  -- the bytes of the context: `Yi`, the rest, the length, `Xi`, `H`, `Htable`, the end
  have tsplit : ∀ t : List (BitVec 8), t.length = 368 →
      t = t.take 16 ++ ((t.drop 16).take 192 ++ t.drop 208) := by
    intro t _
    conv => lhs; rw [← List.take_append_drop 16 t, ← List.take_append_drop 192 (t.drop 16)]
    rw [List.drop_drop]
  have cut : ∀ (g : Own) (G : Fine S g) (m : Memory) (a s' xi t y : List (BitVec 8)),
      Lens a s' xi t → y.length = res →
      S.Mem g m (pieces a s' L1 xi t) (prog S.io S.inp S.out g.x g.oo res y)
        (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) →
      m ⊨ (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ a) ∗ ((S.ctx + 248#64 + 16#64) ↦ₛ s') ∗
        ((S.ctx + 248#64 + 56#64) ↦₆₄ L1) ∗ ((S.ctx + 248#64 + 64#64) ↦ₛ xi) ∗
        ((S.ctx + 248#64 + 80#64) ↦ₛ t.take 16) ∗
        ((S.ctx + 248#64 + 64#64 + 32#64) ↦ₛ (t.drop 16).take 192) ∗
        ((S.ctx + 248#64 + 288#64) ↦ₛ t.drop 208) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
        ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗
        ioPost S.io S.inp S.out (g.x.take res) y ∗
        ioPre S.io (S.inp + BitVec.ofNat 64 res) (S.out + BitVec.ofNat 64 res)
          ((g.x.drop res).take n) ((g.oo.drop res).take n) ∗
        ioPre S.io (S.inp + BitVec.ofNat 64 (res + n)) (S.out + BitVec.ofNat 64 (res + n))
          (g.x.drop (res + n)) (g.oo.drop (res + n)) ∗
        armcapRes S.pl S.ca S.cap ∗ stackFrameAt (S.T - 112#64) 192 ∗ stackFrameAt S.T 112 ∗
        AesGcmDebianCt.lib.dataInit S.pl ∗
        S.Sav g (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) ∗ g.F := by
    intro g G m a s' xi t y Ln ly hm
    unfold Sh.Mem at hm
    have lt := Ln.t
    rw [prog_split S.io S.inp S.out g.x g.oo res n y G.oo (by rw [G.x]; exact hrn), split112] at hm
    have pm := pieces_mem (S.ctx + 248#64) a s' L1 xi (t.take 16) ((t.drop 16).take 192)
      (t.drop 208) Ln.a Ln.s Ln.xi (by rw [List.length_take]; omega)
      (by rw [List.length_take, List.length_drop]; omega)
    rw [← tsplit t lt] at pm
    rw [pm] at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  rw [hcb1] at hm1'
  rw [hcb2] at hm2'
  have M1 := cut g1 W_.G1 n1 a1p s1p xi1 t1p y1 Ln1 ly1 hm1'
  have M2 := cut g2 W_.G2 n2 a2p s2p xi2 t2p y2 Ln2 ly2 hm2'
  clear cut
  obtain ⟨FA, hFA⟩ : ∃ FA : Own → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → SepProp,
      FA = fun g s' t y =>
        (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64 + 16#64) ↦ₛ s') ∗
        ((S.ctx + 248#64 + 56#64) ↦₆₄ L1) ∗
        ((S.ctx + 248#64 + 80#64) ↦ₛ t.take 16) ∗
        ((S.ctx + 248#64 + 288#64) ↦ₛ t.drop 208) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
        ((S.ctx + 948#64) ↦ₛ g.rest) ∗ ioPost S.io S.inp S.out (g.x.take res) y ∗
        ioPre S.io (S.inp + BitVec.ofNat 64 (res + n)) (S.out + BitVec.ofNat 64 (res + n))
          (g.x.drop (res + n)) (g.oo.drop (res + n)) ∗
        stackFrameAt (S.T - 112#64) 192 ∗
        S.Sav g (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) ∗ g.F := ⟨_, rfl⟩
  have preA : ∀ (g : Own) (G : Fine S g) (s : State) (p : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (a s' xi t y : List (BitVec 8)), Lens a s' xi t →
      p 0#5 = S.inp + BitVec.ofNat 64 res → p 1#5 = S.out + BitVec.ofNat 64 res →
      p 2#5 = BitVec.ofNat 64 (S.len - res) → p 3#5 = S.ctx + 704#64 →
      p 4#5 = S.ctx + 248#64 → p 5#5 = S.ctx + 248#64 + 64#64 →
      (m ⊨ (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ a) ∗ ((S.ctx + 248#64 + 16#64) ↦ₛ s') ∗
        ((S.ctx + 248#64 + 56#64) ↦₆₄ L1) ∗ ((S.ctx + 248#64 + 64#64) ↦ₛ xi) ∗
        ((S.ctx + 248#64 + 80#64) ↦ₛ t.take 16) ∗
        ((S.ctx + 248#64 + 64#64 + 32#64) ↦ₛ (t.drop 16).take 192) ∗
        ((S.ctx + 248#64 + 288#64) ↦ₛ t.drop 208) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
        ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗
        ioPost S.io S.inp S.out (g.x.take res) y ∗
        ioPre S.io (S.inp + BitVec.ofNat 64 res) (S.out + BitVec.ofNat 64 res)
          ((g.x.drop res).take n) ((g.oo.drop res).take n) ∗
        ioPre S.io (S.inp + BitVec.ofNat 64 (res + n)) (S.out + BitVec.ofNat 64 (res + n))
          (g.x.drop (res + n)) (g.oo.drop (res + n)) ∗
        armcapRes S.pl S.ca S.cap ∗ stackFrameAt (S.T - 112#64) 192 ∗ stackFrameAt S.T 112 ∗
        AesGcmDebianCt.lib.dataInit S.pl ∗
        S.Sav g (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) ∗ g.F) →
      (mkS s (S.pl.base + BitVec.ofNat 64 oA) p S.T ps m v).mem ⊨
        armv8GcmPre S.pl ((S.io, false, false, g.ks, (g.x.drop res).take n,
          (g.oo.drop res).take n, xi, (t.drop 16).take 192, a), S.ca, S.cap)
          (mkS s (S.pl.base + BitVec.ofNat 64 oA) p S.T ps m v) ∗
        AesGcmDebianCt.lib.dataInit S.pl ∗ FA g s' t y := by
    intro g G s p ps m v a s' xi t y Ln e0 e1 e2 e3 e4 e5 hm
    have lx : ((g.x.drop res).take n).length = n := by
      rw [List.length_take, List.length_drop, G.x]; omega
    rw [hFA, armv8GcmPre_eq, bulkMem_eq, region_frame _ 112 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, BitVec.reduceEq, reduceIte, e0, e1, e3, e4, e5,
      bytesIn_false, sepConj_assoc, mkS_mem]
    rw [sat_pure_sep]
    have x2 : (mkS s (S.pl.base + BitVec.ofNat 64 oA) p S.T ps m v).readReg64 .x2 =
        BitVec.ofNat 64 (S.len - res) := e2
    refine ⟨⟨?_, G.ksok, W_.H.cap⟩, ?_⟩
    · show ((g.x.drop res).take n).length = 16 * ((p 2#5).toNat / 16)
      rw [lx, e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn
    rw [sat_pure_sep]
    refine ⟨⟨G.ks, by rw [lx]; omega, by rw [lx]; have := W_.H.len; omega,
      by rw [lx]; exact noSignedWrap_sub W_.H.nsw hrn,
      by rw [List.length_take, List.length_take, List.length_drop, List.length_drop, G.oo], Ln.xi,
      by rw [List.length_take, List.length_drop, Ln.t]; omega, Ln.a⟩, ?_⟩
    exact Satisfies.of_eq hm (by ac_rfl)
  refine hA stop₁ stop₂ T'.hc
    (mkS f1 (S.pl.base + BitVec.ofNat 64 oA) p1 S.T qs1 n1 w1)
    (mkS f2 (S.pl.base + BitVec.ofNat 64 oA) p2 S.T qs2 n2 w2)
    ((S.io, false, false, g1.ks, (g1.x.drop res).take n, (g1.oo.drop res).take n, xi1,
      (t1p.drop 16).take 192, a1p), S.ca, S.cap)
    ((S.io, false, false, g2.ks, (g2.x.drop res).take n, (g2.oo.drop res).take n, xi2,
      (t2p.drop 16).take 192, a2p), S.ca, S.cap)
    (FA g1 s1p t1p y1) (FA g2 s2p t2p y2)
    ⟨rfl, rfl, T'.h1, T'.h2, fC1, fC2, rfl, hTal, c30'.trans d30'.symm⟩ ?_
    ⟨rfl, rfl, rfl, rounds, rfl, rfl⟩
    (preA g1 W_.G1 f1 p1 qs1 n1 w1 a1p s1p xi1 t1p y1 Ln1 c0' c1' c2' c3' c4' c5' M1)
    (preA g2 W_.G2 f2 p2 qs2 n2 w2 a2p s2p xi2 t2p y2 Ln2 d0' d1' d2' d3' d4' d5' M2) ?_
  · refine argsEq_of_lt (by decide) (fun i hi => ?_)
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [c0'.trans d0'.symm, c1'.trans d1'.symm, c2'.trans d2'.symm, c3'.trans d3'.symm,
      c4'.trans d4'.symm, c5'.trans d5'.symm]
  intro h1 h2 H1 H2 hpost
  obtain ⟨⟨_, ret1, ret2⟩, hv1, hv2⟩ := hpost
  have hn1 : h1.regs.regs 0#5 = BitVec.ofNat 64 n := by
    rw [hv1]; show p1 2#5 &&& _ = _
    rw [c2', and_mask _ (by omega), hn]
  have hn2 : h2.regs.regs 0#5 = BitVec.ofNat 64 n := by
    rw [hv2]; show p2 2#5 &&& _ = _
    rw [d2', and_mask _ (by omega), hn]
  unfold armv8GcmRet at ret1 ret2
  have postA : ∀ (g : Own) (G : Fine S g) (s : State) (p : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (a s' xi t y : List (BitVec 8)) (h : State),
      Lens a s' xi t → y.length = res →
      p 0#5 = S.inp + BitVec.ofNat 64 res → p 1#5 = S.out + BitVec.ofNat 64 res →
      p 3#5 = S.ctx + 704#64 → p 4#5 = S.ctx + 248#64 → p 5#5 = S.ctx + 248#64 + 64#64 →
      let c := mkS s (S.pl.base + BitVec.ofNat 64 oA) p S.T ps m v
      (∃ y' xi' ivb' : List (BitVec 8), y'.length = ((g.x.drop res).take n).length ∧
        xi'.length = 16 ∧ ivb'.length = 16 ∧
        Returns S.pl (bulkBack (c.readReg64 .x0) (c.readReg64 .x1) (c.readReg64 .x5)
          (c.readReg64 .x4) (c.readReg64 .x3) y' xi' ivb' (S.io, false, false, g.ks,
            (g.x.drop res).take n, (g.oo.drop res).take n, xi, (t.drop 16).take 192, a) ∗
          armcapRes S.pl S.ca S.cap ∗ stackFrame c 112) (FA g s' t y) h) →
      ∃ (xi' a' y' : List (BitVec 8)), Lens a' s' xi' t ∧ (y ++ y').length = res + n ∧
        h.mem ⊨ (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ a') ∗ ((S.ctx + 248#64 + 16#64) ↦ₛ s') ∗
          ((S.ctx + 248#64 + 56#64) ↦₆₄ L1) ∗ ((S.ctx + 248#64 + 64#64) ↦ₛ xi') ∗
          ((S.ctx + 248#64 + 80#64) ↦ₛ t.take 16) ∗
          ((S.ctx + 248#64 + 64#64 + 32#64) ↦ₛ (t.drop 16).take 192) ∗
          ((S.ctx + 248#64 + 288#64) ↦ₛ t.drop 208) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
          ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗
          prog S.io S.inp S.out g.x g.oo (res + n) (y ++ y') ∗
          armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗
          AesGcmDebianCt.lib.dataInit S.pl ∗
          S.Sav g (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) ∗ g.F := by
    intro g G s p ps m v a s' xi t y h Ln ly e0 e1 e3 e4 e5 c ⟨y', xi', ivb', ly', lxi, liv, hP⟩
    have lx : ((g.x.drop res).take n).length = n := by
      rw [List.length_take, List.length_drop, G.x]; omega
    refine ⟨xi', ivb', y', ⟨liv, Ln.s, lxi, Ln.t⟩, by rw [List.length_append, ly, ly', lx], ?_⟩
    unfold Returns at hP
    rw [hFA, bulkBack_eq, region_frame c 112 rfl (by omega) (by omega)] at hP
    simp only [c, mkS_sp, mkS_readGpr, BitVec.reduceEq, reduceIte, e0, e1, e3, e4, e5,
      bytesIn_false, sepConj_assoc] at hP
    unfold prog
    rw [prog_join S.io S.inp S.out g.x res n y y' ly (by rw [G.x]; exact hrn), split112]
    exact Satisfies.of_eq hP (by ac_rfl)
  obtain ⟨xi1', a1', z1, Ln1', lz1, N1⟩ :=
    postA g1 W_.G1 f1 p1 qs1 n1 w1 a1p s1p xi1 t1p y1 h1 Ln1 ly1 c0' c1' c3' c4' c5' ret1
  obtain ⟨xi2', a2', z2, Ln2', lz2, N2⟩ :=
    postA g2 W_.G2 f2 p2 qs2 n2 w2 a2p s2p xi2 t2p y2 h2 Ln2 ly2 d0' d1' d3' d4' d5' ret2
  clear postA preA hFA ret1 ret2 M1 M2
  have e1 : h1 = mkS h1 (at_ S.pl (E + 15)) h1.regs.regs S.T h1.pstate h1.mem h1.vregs.regs := by
    conv => lhs; rw [← mkS_self h1]
    rw [H1.pc, H1.sp, show E + 15 = E + 14 + 1 from rfl, ← c30']; rfl
  have e2 : h2 = mkS h2 (at_ S.pl (E + 15)) h2.regs.regs S.T h2.pstate h2.mem h2.vregs.regs := by
    conv => lhs; rw [← mkS_self h2]
    rw [H2.pc, H2.sp, show E + 15 = E + 14 + 1 from rfl, ← d30']; rfl
  refine oe_congr e1 e2 ?_
  have T'' : Two S.pl stop₁ stop₂ h1 h2 := ⟨T.hc, H1.run, H2.run, T.hP⟩
  have kept : ∀ (s : State) (q : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (f : State),
      Ret S.pl S.ex (mkS s (S.pl.base + BitVec.ofNat 64 oA) q S.T ps m v) f →
      ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f.regs.regs k = q k :=
    fun _ _ _ _ _ _ F k k1 k2 => F.kept k k1 k2
  have k1 := kept f1 p1 qs1 n1 w1 h1 H1
  have k2 := kept f2 p2 qs2 n2 w2 h2 H2
  have hC1' := H1.code
  have hC2' := H2.code
  clear H1 H2 e1 e2 kept hv1 hv2
  have hi1'' : Hi g1 h1.regs.regs := fun k a b =>
    (k1 k (by omega) (by omega)).trans (ci1' k a b)
  have hi2'' : Hi g2 h2.regs.regs := fun k a b =>
    (k2 k (by omega) (by omega)).trans (ci2' k a b)
  have via1 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → h1.regs.regs k = t1 k :=
    fun k a b => (k1 k a b).trans (ck1 k a b)
  have via2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → h2.regs.regs k = t2 k :=
    fun k a b => (k2 k a b).trans (ck2 k a b)
  have a19' := (via1 19#5 (by decide) (by decide)).trans f19
  have b19' := (via2 19#5 (by decide) (by decide)).trans g19
  have a20' := (via1 20#5 (by decide) (by decide)).trans f20
  have b20' := (via2 20#5 (by decide) (by decide)).trans g20
  have a21' := (via1 21#5 (by decide) (by decide)).trans f21
  have b21' := (via2 21#5 (by decide) (by decide)).trans g21
  have a22' := (via1 22#5 (by decide) (by decide)).trans f22
  have b22' := (via2 22#5 (by decide) (by decide)).trans g22
  have a23' := (via1 23#5 (by decide) (by decide)).trans f23
  have b23' := (via2 23#5 (by decide) (by decide)).trans g23
  have a24' := (via1 24#5 (by decide) (by decide)).trans f24
  have b24' := (via2 24#5 (by decide) (by decide)).trans g24
  clear k1 k2 via1 via2
  generalize h1.regs.regs = u1 at hi1'' a19' a20' a21' a22' a23' a24' hn1 ⊢
  generalize h2.regs.regs = u2 at hi2'' b19' b20' b21' b22' b23' b24' hn2 ⊢
  generalize h1.mem = o1m at N1 hC1' ⊢
  generalize h2.mem = o2m at N2 hC2' ⊢
  generalize h1.pstate = us1
  generalize h2.pstate = us2
  generalize h1.vregs.regs = x1
  generalize h2.vregs.regs = x2
  have hadd : BitVec.ofNat 64 res + BitVec.ofNat 64 n = BitVec.ofNat 64 (res + n) :=
    (BitVec.ofNat_add _ _).symm
  have e130 : S.ctx + 0x130#64 = S.ctx + 248#64 + 56#64 := by rw [BitVec.add_assoc]; rfl
  have e2b8 : S.ctx + 0x2b8#64 = S.ctx + 696#64 := rfl
  have cell : ∀ {m : Memory} {a v : BitVec 64} {X : SepProp}, (m ⊨ (a ↦₆₄ v) ∗ X) →
      m.canRead a 8 = true ∧ m.read64 a = v ∧ m.canWrite a 8 = true :=
    fun h => ⟨(sat64_read h).2.1, (sat64_read h).1, (sat64_read h).2.2⟩
  have pull : ∀ {P0 P1 P2 X Y : SepProp} {m : Memory}, (m ⊨ P0 ∗ P1 ∗ P2 ∗ X ∗ Y) →
      m ⊨ X ∗ (P0 ∗ P1 ∗ P2 ∗ Y) := fun h => Satisfies.of_eq h (by ac_rfl)
  have L1c := cell (pull N1)
  have L2c := cell (pull N2)
  have pullq : ∀ {P0 P1 P2 P3 P4 P5 P6 P7 X Y : SepProp} {m : Memory},
      (m ⊨ P0 ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ X ∗ Y) →
      m ⊨ X ∗ (P0 ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ Y) :=
    fun h => Satisfies.of_eq h (by ac_rfl)
  have q1c := cell (pullq N1)
  have q2c := cell (pullq N2)
  refine sAdd T'' hC1' hC2' (E+15) 24#5 24#5 0#5 (by decide) (by decide) (by decide) o15 ?_
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, a24', b24', hn1, hn2,
    hadd]
  refine sLdr T'' hC1' hC2' (E+16) 1#5 19#5 (by decide) (by decide) 0x130#64 o16
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19', b19'])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19', e130]; exact L1c.1)
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b19', e130]; exact L2c.1) ?_
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, a19', b19', e130,
    L1c.2.1, L2c.2.1]
  refine sAdd T'' hC1' hC2' (E+17) 22#5 22#5 24#5 (by decide) (by decide) (by decide) o17 ?_
  refine sLdr T'' hC1' hC2' (E+18) 4#5 19#5 (by decide) (by decide) 0x2b8#64 o18
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19', b19'])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19', e2b8]; exact q1c.1)
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b19', e2b8]; exact q2c.1) ?_
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, a19', b19', a22', b22',
    e2b8, q1c.2.1, q2c.2.1]
  refine sAdd T'' hC1' hC2' (E+19) 1#5 1#5 0#5 (by decide) (by decide) (by decide) o19 ?_
  refine sAdd T'' hC1' hC2' (E+20) 21#5 21#5 24#5 (by decide) (by decide) (by decide) o20 ?_
  refine sSub T'' hC1' hC2' (E+21) 20#5 20#5 24#5 (by decide) (by decide) (by decide) o21 ?_
  have hsub' : BitVec.ofNat 64 S.len - BitVec.ofNat 64 (res + n) =
      BitVec.ofNat 64 (S.len - (res + n)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, a20', b20', a21', b21',
    hn1, hn2, hsub']
  refine sStr T'' hC1' hC2' (E+22) 1#5 19#5 (by decide) (by decide) 0x130#64 o22
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19', b19'])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19', e130]; exact L1c.2.2)
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b19', e130]; exact L2c.2.2) ?_
  intro sC1 sC2
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, a19', b19', e130]
    at sC1 sC2 ⊢
  have W1 := sat64_write (pull N1) (L1 + BitVec.ofNat 64 n)
  have W2 := sat64_write (pull N2) (L1 + BitVec.ofNat 64 n)
  generalize o1m.write64 (S.ctx + 248#64 + 56#64) (L1 + BitVec.ofNat 64 n) = o1' at sC1 W1 ⊢
  generalize o2m.write64 (S.ctx + 248#64 + 56#64) (L1 + BitVec.ofNat 64 n) = o2' at sC2 W2 ⊢
  have br23 : at_ S.pl (E + 23) + o23 = at_ S.pl J := at_base S.pl _ rfl _ _ _ e23
  refine sB T'' sC1 sC2 (E+23) o23 o23' J br23 ?_
  have join : ∀ (g : Own) (m : Memory) (a s' xi' t z : List (BitVec 8)), Lens a s' xi' t →
      (m ⊨ ((S.ctx + 248#64 + 56#64) ↦₆₄ (L1 + BitVec.ofNat 64 n)) ∗
        ((S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ a) ∗ ((S.ctx + 248#64 + 16#64) ↦ₛ s') ∗
          ((S.ctx + 248#64 + 64#64) ↦ₛ xi') ∗
          ((S.ctx + 248#64 + 80#64) ↦ₛ t.take 16) ∗
          ((S.ctx + 248#64 + 64#64 + 32#64) ↦ₛ (t.drop 16).take 192) ∗
          ((S.ctx + 248#64 + 288#64) ↦ₛ t.drop 208) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
          ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗
          prog S.io S.inp S.out g.x g.oo (res + n) z ∗
          armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗
          AesGcmDebianCt.lib.dataInit S.pl ∗
          S.Sav g (g.c.regs.regs 23#5) (g.c.regs.regs 24#5) ∗ g.F)) →
      S.Mem g m (pieces a s' (L1 + BitVec.ofNat 64 n) xi' t)
        (prog S.io S.inp S.out g.x g.oo (res + n) z) (g.c.regs.regs 23#5)
        (g.c.regs.regs 24#5) := by
    intro g m a s' xi' t z Ln hm
    have lt := Ln.t
    have pm := pieces_mem (S.ctx + 248#64) a s' (L1 + BitVec.ofNat 64 n) xi' (t.take 16)
      ((t.drop 16).take 192) (t.drop 208) Ln.a Ln.s Ln.xi (by rw [List.length_take]; omega)
      (by rw [List.length_take, List.length_drop]; omega)
    rw [← tsplit t lt] at pm
    unfold Sh.Mem
    rw [pm]
    exact Satisfies.of_eq hm (by ac_rfl)
  have M1 := join g1 o1' a1' s1p xi1' t1p (y1 ++ z1) Ln1' W1
  have M2 := join g2 o2' a2' s2p xi2' t2p (y2 ++ z2) Ln2' W2
  have c1o : CtxOk S.pl (S.ctx + 704#64) (pieces a1p s1p L1 xi1 t1p) := hcb1 ▸ C'.c1
  have c2o : CtxOk S.pl (S.ctx + 704#64) (pieces a2p s2p L1 xi2 t2p) := hcb2 ▸ C'.c2
  refine hk h1 h2 T'' _ _ us1 us2 o1' o2' x1 x2 sC1 sC2 ?_ ?_ _ _ (y1 ++ z1) (y2 ++ z2)
    ⟨ctxOk_pieces Ln1 Ln1' c1o, ctxOk_pieces Ln2 Ln2' c2o, ctxPub_pieces_new Ln1' Ln2' es et⟩
    (res + n) hrn lz1 lz2 ?_ ?_ ?_ M1 M2
  · exact hi_upd (hi_upd (hi_upd (hi_upd (hi_upd (hi_upd (hi_upd hi1'' _ _ (by decide)) _ _
      (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _
      (by decide)
  · exact hi_upd (hi_upd (hi_upd (hi_upd (hi_upd (hi_upd (hi_upd hi2'' _ _ (by decide)) _ _
      (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _
      (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [upd_apply, BitVec.reduceEq, reduceIte, a19', b19']
  · simp only [upd_apply, BitVec.reduceEq, reduceIte, a23']
  · simp only [upd_apply, BitVec.reduceEq, reduceIte, b23']

end

end AesGcmCtUpd
end

section
/-! # The dispatch of one direction, the entry, and the contract -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtUpd

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

theorem ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have h := hi_cmp x y
  simp only [ConditionHolds] at h ⊢
  rw [h, ← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  have h := res_eq x y
  simp only [ConditionHolds]
  rw [h, decide_not]

/-- The last call from instruction `J`, whose four moves set its arguments. -/
def MovsEnc (J : Nat) : Prop :=
  Ok J (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0) ∧
  Ok (J + 1) (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 20#5) .LSL 0) ∧
  Ok (J + 2) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0) ∧
  Ok (J + 3) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0)

def MovsDec (J : Nat) : Prop :=
  Ok J (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 20#5) .LSL 0) ∧
  Ok (J + 1) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0) ∧
  Ok (J + 2) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0) ∧
  Ok (J + 3) (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0)

section
variable {S : Sh} {g1 g2 : Own} {stop₁ stop₂ : State → Prop} (W_ : World S g1 g2 stop₁ stop₂)
include W_

theorem tail_enc (o : Nat) (hsym : lookup "CRYPTO_gcm128_encrypt_ctr32"
      opensslDebianAesGcmCtText.symbols = some o) (hG : GcmCall S o 5 true 304) :
    AtTail S g1 g2 stop₁ stop₂ 95 := by
  intro s1 s2 T r1 r2 ps1 ps2 m1 m2 v1 v2 hC1 hC2 hi1 hi2 cb1 cb2 y1 y2 C kk hkk l1 l2 hr a23 b23
    hm1 hm2
  have o : MovsEnc 95 := by unfold MovsEnc; decide +kernel
  obtain ⟨o0, o1, o2, o3⟩ := o
  have a4 := hr (r1, 4#5, S.q) (by simp)
  have b4 := hr (r2, 4#5, S.q) (by simp)
  have a20 := hr (r1, 20#5, BitVec.ofNat 64 (S.len - kk)) (by simp)
  have b20 := hr (r2, 20#5, BitVec.ofNat 64 (S.len - kk)) (by simp)
  have a21 := hr (r1, 21#5, S.out + BitVec.ofNat 64 kk) (by simp)
  have b21 := hr (r2, 21#5, S.out + BitVec.ofNat 64 kk) (by simp)
  have a22 := hr (r1, 22#5, S.inp + BitVec.ofNat 64 kk) (by simp)
  have b22 := hr (r2, 22#5, S.inp + BitVec.ofNat 64 kk) (by simp)
  dsimp only at a4 b4 a20 b20 a21 b21 a22 b22
  refine sMov T hC1 hC2 95 0#5 23#5 (by decide) (by decide) o0 ?_
  refine sMov T hC1 hC2 96 3#5 20#5 (by decide) (by decide) o1 ?_
  refine sMov T hC1 hC2 97 2#5 21#5 (by decide) (by decide) o2 ?_
  refine sMov T hC1 hC2 98 1#5 22#5 (by decide) (by decide) o3 ?_
  exact lastCall W_ T hC1 hC2
    (hi_upd (hi_upd (hi_upd (hi_upd hi1 _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _
      (by decide))
    (hi_upd (hi_upd (hi_upd (hi_upd hi2 _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _
      (by decide)) C 99 _ (by omega) (name := "CRYPTO_gcm128_encrypt_ctr32")
    (by decide +kernel) hsym (by decide +kernel) (by unfold FinOk; decide +kernel) hG kk hkk
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a23])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b23])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a22])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b22])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a21])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b21])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a20])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b20])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a4])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b4])
    hm1 hm2 l1 l2

theorem tail_dec (o : Nat) (hsym : lookup "CRYPTO_gcm128_decrypt_ctr32"
      opensslDebianAesGcmCtText.symbols = some o) (hG : GcmCall S o 5 true 304) :
    AtTail S g1 g2 stop₁ stop₂ 116 := by
  intro s1 s2 T r1 r2 ps1 ps2 m1 m2 v1 v2 hC1 hC2 hi1 hi2 cb1 cb2 y1 y2 C kk hkk l1 l2 hr a23 b23
    hm1 hm2
  have o : MovsDec 116 := by unfold MovsDec; decide +kernel
  obtain ⟨o0, o1, o2, o3⟩ := o
  have a4 := hr (r1, 4#5, S.q) (by simp)
  have b4 := hr (r2, 4#5, S.q) (by simp)
  have a20 := hr (r1, 20#5, BitVec.ofNat 64 (S.len - kk)) (by simp)
  have b20 := hr (r2, 20#5, BitVec.ofNat 64 (S.len - kk)) (by simp)
  have a21 := hr (r1, 21#5, S.out + BitVec.ofNat 64 kk) (by simp)
  have b21 := hr (r2, 21#5, S.out + BitVec.ofNat 64 kk) (by simp)
  have a22 := hr (r1, 22#5, S.inp + BitVec.ofNat 64 kk) (by simp)
  have b22 := hr (r2, 22#5, S.inp + BitVec.ofNat 64 kk) (by simp)
  dsimp only at a4 b4 a20 b20 a21 b21 a22 b22
  refine sMov T hC1 hC2 116 3#5 20#5 (by decide) (by decide) o0 ?_
  refine sMov T hC1 hC2 117 2#5 21#5 (by decide) (by decide) o1 ?_
  refine sMov T hC1 hC2 118 1#5 22#5 (by decide) (by decide) o2 ?_
  refine sMov T hC1 hC2 119 0#5 23#5 (by decide) (by decide) o3 ?_
  exact lastCall W_ T hC1 hC2
    (hi_upd (hi_upd (hi_upd (hi_upd hi1 _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _
      (by decide))
    (hi_upd (hi_upd (hi_upd (hi_upd hi2 _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _
      (by decide)) C 120 _ (by omega) (name := "CRYPTO_gcm128_decrypt_ctr32")
    (by decide +kernel) hsym (by decide +kernel) (by unfold FinOk; decide +kernel) hG kk hkk
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a23])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b23])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a22])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b22])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a21])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b21])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a20])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b20])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a4])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b4])
    hm1 hm2 l1 l2

/-- The instructions of one direction's dispatch at `D`: short inputs go to `Ts`, which adds
`x23` and falls into `J`; the others reach the bulk section at `D + 17`. -/
def DirOk (D Ts J : Nat) (o0 o3 o10 o16 : BitVec 64) : Prop :=
  Ok D (.cbz .W64 false (.gpr 4#5) o0) ∧
  Ok (D + 1) (.stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)) ∧
  Ok (D + 2) (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x1ff#12 false) ∧
  Ok (D + 3) (.bCond .LS o3) ∧
  Ok (D + 8) (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 2#5) .LSL 0) ∧
  Ok (D + 9) (.condCompareReg .W64 true (.gpr 4#5) (.gpr 0#5) 0x4#4 .NE) ∧
  Ok (D + 10) (.bCond .NE o10) ∧
  Ok (D + 11) (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 19#5) 0x260#64)) ∧
  Ok (D + 12) (.addSubImm .W64 .ADD (.gpr 23#5) (.gpr 19#5) 0x0f8#12 false) ∧
  Ok (D + 15) (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .LSL 0) ∧
  Ok (D + 16) (.bCond .NE o16) ∧
  Ok Ts (.addSubImm .W64 .ADD (.gpr 23#5) (.gpr 19#5) 0x0f8#12 false) ∧
  Ts + 1 = J ∧
  at_ ⟨0, fun _ => 0, fun _ => false, fun _ => false, fun _ => false⟩ (D + 3) + o3 =
    at_ ⟨0, fun _ => 0, fun _ => false, fun _ => false, fun _ => false⟩ Ts

/-- A GOT pair of the function at instruction `k` that loads `sym` into `xn`. -/
def GotOk (k : Nat) (sym : String) (n : BitVec 5) (w1 w2 : BitVec 32) : Prop :=
  gotChk (65344 + 4 * k) sym = true ∧ gotRel (65344 + 4 * k) = true ∧ W[k]? = some w1 ∧
    W[k + 1]? = some w2 ∧ gotWords w1 w2 = true ∧ w1.extractLsb' 0 5 = n

theorem got_ok {k o : Nat} {sym : String} {n : BitVec 5} {w1 w2 : BitVec 32}
    (h : GotOk k sym n w1 w2) (hsym : lookup sym opensslDebianAesGcmCtText.symbols = some o)
    (hmem : sym ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst)
    {s1 s2 : State} (T : Two S.pl stop₁ stop₂ s1 s2)
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (hC1 : (P S.pl S.ex).CodeLoaded m1)
    (hC2 : (P S.pl S.ex).CodeLoaded m2)
    (c : Obs2 S.pl S.ex stop₁ stop₂ s1 s2 (k + 2) (upd r1 n (S.pl.base + BitVec.ofNat 64 o))
      (upd r2 n (S.pl.base + BitVec.ofNat 64 o)) S.T ps1 ps2 m1 m2 v1 v2) :
    Obs2 S.pl S.ex stop₁ stop₂ s1 s2 k r1 r2 S.T ps1 ps2 m1 m2 v1 v2 := by
  obtain ⟨a, b, c1, d, e, f⟩ := h
  exact oe_got T.hc W_.H.env a b hsym hmem c1 d e f T.h1 T.h2 hC1 hC2 c

theorem dir (D Ts J : Nat) (o0 o3 o10 o16 o7 o23 : BitVec 64) (hD : DirOk D Ts J o0 o3 o10 o16)
    (hE : BulkOk (D + 17) J o7 o23) (hD' : D + 17 + 24 ≤ 153)
    {symA symB : String} {oA oB : Nat} {wA1 wA2 wB1 wB2 wG1 wG2 : BitVec 32}
    (gA : GotOk (D + 4) symA 2#5 wA1 wA2) (gB : GotOk (D + 6) symB 0#5 wB1 wB2)
    (gG : GotOk (D + 13) "gcm_ghash_v8" 0#5 wG1 wG2)
    (hsA : lookup symA opensslDebianAesGcmCtText.symbols = some oA)
    (hmA : symA ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst)
    (hsB : lookup symB opensslDebianAesGcmCtText.symbols = some oB)
    (hmB : symB ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst)
    (hq : S.q = S.pl.base + BitVec.ofNat 64 oA ∨ S.q = S.pl.base + BitVec.ofNat 64 oB)
    (hq0 : S.q ≠ 0#64)
    {nameG nameA : String} {pG pA frG : ℕ}
    (hblG : blChk (65344 + 4 * (D + 17 + 6)) nameG = true)
    (hsymG : lookup nameG opensslDebianAesGcmCtText.symbols = some pG)
    (hwG : W[D + 17 + 6]? = some 0x94000000#32) (hG : GcmCall S pG 4 false frG)
    (hfr : frG = 176 ∨ frG = 144)
    (hblA : blChk (65344 + 4 * (D + 17 + 14)) nameA = true)
    (hsymA : lookup nameA opensslDebianAesGcmCtText.symbols = some pA)
    (hwA : W[D + 17 + 14]? = some 0x94000000#32) (hA : ArmCall S pA)
    (hk : AtTail S g1 g2 stop₁ stop₂ J)
    {s1 s2 : State} (T : Two S.pl stop₁ stop₂ s1 s2)
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (hC1 : (P S.pl S.ex).CodeLoaded m1)
    (hC2 : (P S.pl S.ex).CodeLoaded m2) (hi1 : Hi g1 r1) (hi2 : Hi g2 r2)
    {cb1 cb2 : List (BitVec 8)} (C : Ctx2 S cb1 cb2)
    (a1 : r1 1#5 = S.inp) (b1 : r2 1#5 = S.inp)
    (a2 : r1 2#5 = BitVec.ofNat 64 S.len) (b2 : r2 2#5 = BitVec.ofNat 64 S.len)
    (a3 : r1 3#5 = S.out) (b3 : r2 3#5 = S.out)
    (a4 : r1 4#5 = S.q) (b4 : r2 4#5 = S.q)
    (a19 : r1 19#5 = S.ctx) (b19 : r2 19#5 = S.ctx)
    (a20 : r1 20#5 = BitVec.ofNat 64 S.len) (b20 : r2 20#5 = BitVec.ofNat 64 S.len)
    (a21 : r1 21#5 = S.out) (b21 : r2 21#5 = S.out)
    (a22 : r1 22#5 = S.inp) (b22 : r2 22#5 = S.inp)
    (a23 : r1 23#5 = g1.c.regs.regs 23#5) (b23 : r2 23#5 = g2.c.regs.regs 23#5)
    (a24 : r1 24#5 = g1.c.regs.regs 24#5) (b24 : r2 24#5 = g2.c.regs.regs 24#5)
    {x1 y1 x2 y2 : BitVec 64}
    (hm1 : S.Mem g1 m1 cb1 (ioPre S.io S.inp S.out g1.x g1.oo) x1 y1)
    (hm2 : S.Mem g2 m2 cb2 (ioPre S.io S.inp S.out g2.x g2.oo) x2 y2) :
    Obs2 S.pl S.ex stop₁ stop₂ s1 s2 D r1 r2 S.T ps1 ps2 m1 m2 v1 v2 := by
  obtain ⟨p0, p1, p2, p3, p8, p9, p10, p11, p12, p15, p16, pTs, eJ, e3⟩ := hD
  have hTal : S.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) W_.H.al
  have hlen : S.len < 2 ^ 64 := by have := W_.H.len; omega
  refine sCbz T hC1 hC2 D 4#5 (by decide) o0 p0 (by rw [a4]; exact hq0) (by rw [b4]; exact hq0) ?_
  -- stp x23, x24, [sp, #48]
  have e56 : S.T + 0x30#64 + 8#64 = S.T + 56#64 := by rw [BitVec.add_assoc]; rfl
  have st : ∀ (g : Own) (m : Memory) (cb : List (BitVec 8)) (IO : SepProp) (a b a' b' : BitVec 64),
      S.Mem g m cb IO a b →
      m.canWrite (S.T + 0x30#64) 8 = true ∧ m.canWrite (S.T + 0x30#64 + 8#64) 8 = true ∧
      S.Mem g ((m.write64 (S.T + 0x30#64) a').write64 (S.T + 0x30#64 + 8#64) b') cb IO a' b' := by
    intro g m cb IO a b a' b' hm
    unfold Sh.Mem Sh.Sav at hm ⊢
    generalize hR : (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ cb) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
      ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗ IO ∗ armcapRes S.pl S.ca S.cap ∗
      stackFrameAt S.T 304 ∗ AesGcmDebianCt.lib.dataInit S.pl ∗ g.F = R
    have hm' : m ⊨ ((S.T + 48#64) ↦₆₄ a) ∗ ((S.T + 56#64) ↦₆₄ b) ∗
        ((S.T ↦₆₄ g.c.regs.regs 29#5) ∗ ((S.T + 8#64) ↦₆₄ g.c.regs.regs 30#5) ∗
        ((S.T + 16#64) ↦₆₄ g.c.regs.regs 19#5) ∗ ((S.T + 24#64) ↦₆₄ g.c.regs.regs 20#5) ∗
        ((S.T + 32#64) ↦₆₄ g.c.regs.regs 21#5) ∗ ((S.T + 40#64) ↦₆₄ g.c.regs.regs 22#5) ∗ R) :=
      Satisfies.of_eq hm (by rw [← hR]; ac_rfl)
    have w := sat_stp hm' a' b'
    rw [e56]
    exact ⟨w.1, w.2.1, Satisfies.of_eq w.2.2 (by rw [← hR]; ac_rfl)⟩
  have S1 := st g1 m1 cb1 _ _ _ (g1.c.regs.regs 23#5) (g1.c.regs.regs 24#5) hm1
  have S2 := st g2 m2 cb2 _ _ _ (g2.c.regs.regs 23#5) (g2.c.regs.regs 24#5) hm2
  refine sStpSp T hC1 hC2 (D+1) 23#5 24#5 (by decide) (by decide) 0x30#64 p1 hTal S1.1 S1.2.1
    S2.1 S2.2.1 ?_
  rw [a23, a24, b23, b24]
  intro hC1' hC2'
  have M1 := S1.2.2
  have M2 := S2.2.2
  generalize (m1.write64 (S.T + 0x30#64) (g1.c.regs.regs 23#5)).write64 (S.T + 0x30#64 + 8#64)
    (g1.c.regs.regs 24#5) = n1 at M1 hC1' ⊢
  generalize (m2.write64 (S.T + 0x30#64) (g2.c.regs.regs 23#5)).write64 (S.T + 0x30#64 + 8#64)
    (g2.c.regs.regs 24#5) = n2 at M2 hC2' ⊢
  clear S1 S2 st hm1 hm2
  refine sCmpImm T hC1' hC2' (D+2) 2#5 (by decide) 0x1ff#12 p2 ?_
  have h511 : (BitVec.zeroExtend 64 (0x1ff#12)).toNat = 511 := by decide
  have hls : ∀ r : BitVec 5 → BitVec 64, r 2#5 = BitVec.ofNat 64 S.len →
      ConditionHolds .LS (AddWithCarry64 (r 2#5) (~~~(BitVec.zeroExtend 64 (0x1ff#12))) true).2 =
        decide (S.len ≤ 511) := by
    intro r hr
    rw [ls_cmp, hr, h511, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  by_cases hs : S.len ≤ 511
  · have br : at_ S.pl (D + 3) + o3 = at_ S.pl Ts := at_base S.pl _ rfl _ _ _ e3
    refine sBcond T hC1' hC2' (D+3) .LS o3 p3 Ts
      (by rw [hls r1 a2, decide_eq_true hs, if_pos rfl]; exact br)
      (by rw [hls r2 b2, decide_eq_true hs, if_pos rfl]; exact br) ?_
    refine sAddImm T hC1' hC2' Ts 23#5 19#5 (by decide) (by decide) 0x0f8#12 pTs ?_
    rw [eJ]
    have ef8 : S.ctx + BitVec.zeroExtend 64 (0x0f8#12) = S.ctx + 248#64 := rfl
    have zero : ∀ (g : Own) (m : Memory) (cb : List (BitVec 8)) (a b : BitVec 64),
        S.Mem g m cb (ioPre S.io S.inp S.out g.x g.oo) a b →
        S.Mem g m cb (prog S.io S.inp S.out g.x g.oo 0 []) a b := by
      intro g m cb a b h; rw [prog_zero]; exact h
    refine hk s1 s2 T _ _ _ _ n1 n2 v1 v2 hC1' hC2' (hi_upd hi1 _ _ (by decide))
      (hi_upd hi2 _ _ (by decide)) cb1 cb2 [] [] C 0 (by omega) rfl rfl ?_
      (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19, ef8])
      (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b19, ef8])
      (zero _ _ _ _ _ M1) (zero _ _ _ _ _ M2)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [upd_apply, BitVec.reduceEq, reduceIte, a19, b19, a4, b4, a20, b20, a21, b21, a22,
        b22, Nat.sub_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · refine sBcond T hC1' hC2' (D+3) .LS o3 p3 (D + 4)
      (by rw [hls r1 a2, decide_eq_false hs, if_neg (by decide)]; exact at_succ _ _)
      (by rw [hls r2 b2, decide_eq_false hs, if_neg (by decide)]; exact at_succ _ _) ?_
    refine got_ok W_ gA hsA hmA T hC1' hC2' ?_
    refine got_ok W_ gB hsB hmB T hC1' hC2' ?_
    rw [show D + 4 + 2 + 2 = D + 8 from by omega]
    refine sCmp T hC1' hC2' (D+8) 4#5 2#5 (by decide) (by decide) p8 ?_
    refine sCcmp T hC1' hC2' (D+9) 4#5 0#5 (by decide) (by decide) p9 ?_
    simp only [upd_apply, BitVec.reduceEq, reduceIte, a4, b4]
    obtain ⟨ps, hps⟩ : ∃ ps : PState, ps = (if ConditionHolds .NE (AddWithCarry64 S.q
        (~~~(S.pl.base + BitVec.ofNat 64 oA)) true).2 = true
        then (AddWithCarry64 S.q (~~~(S.pl.base + BitVec.ofNat 64 oB)) true).2
        else PState.ofBits4 0x4#4) := ⟨_, rfl⟩
    rw [← hps]
    have hne : ConditionHolds .NE ps = false := by
      rw [hps]
      by_cases h : S.q = S.pl.base + BitVec.ofNat 64 oA
      · rw [if_neg (by rw [ne_cmp]; simp [h])]
        decide
      · have h' := hq.resolve_left h
        rw [if_pos (by rw [ne_cmp]; simpa using h), ne_cmp]
        simp [h']
    refine sBcond T hC1' hC2' (D+10) .NE o10 p10 (D + 11)
      (by rw [hne, if_neg (by decide)]; exact at_succ _ _)
      (by rw [hne, if_neg (by decide)]; exact at_succ _ _) ?_
    -- ldr x2, [x19, #0x260]
    have ghR : ∀ (g : Own) (m : Memory) (cb : List (BitVec 8)) (IO : SepProp) (a b : BitVec 64),
        S.Mem g m cb IO a b → CtxOk S.pl (S.ctx + 704#64) cb →
        m.canRead (S.ctx + 0x260#64) 8 = true ∧
          m.read64 (S.ctx + 0x260#64) = lib.fnAddr S.pl "gcm_ghash_v8" := by
      intro g m cb IO a b hm hc
      have hrd : Readable m (S.ctx + 248#64) cb := by
        unfold Sh.Mem at hm
        refine readable_of_rw (F := (S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 696#64) ↦₆₄ S.q) ∗
          ((S.ctx + 704#64) ↦ₛ g.ks) ∗ ((S.ctx + 948#64) ↦ₛ g.rest) ∗ IO ∗
          armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗ AesGcmDebianCt.lib.dataInit S.pl ∗
          S.Sav g a b ∗ g.F) (Satisfies.of_eq hm (by ac_rfl))
      have e : S.ctx + 0x260#64 = S.ctx + 248#64 + BitVec.ofNat 64 360 := by
        rw [BitVec.add_assoc]; rfl
      have l := hc.1
      refine ⟨by rw [e]; exact canRead_slice hrd 360 8 (by omega), ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [e, load64_at hrd 360 (by omega), hc.2.1]
    have G1 := ghR g1 n1 cb1 _ _ _ M1 C.c1
    have G2 := ghR g2 n2 cb2 _ _ _ M2 C.c2
    refine sLdr T hC1' hC2' (D+11) 2#5 19#5 (by decide) (by decide) 0x260#64 p11
      (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19, b19])
      (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19]; exact G1.1)
      (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b19]; exact G2.1) ?_
    simp only [upd_apply, BitVec.reduceEq, reduceIte, a19, b19, G1.2, G2.2]
    refine sAddImm T hC1' hC2' (D+12) 23#5 19#5 (by decide) (by decide) 0x0f8#12 p12 ?_
    have ef8 : S.ctx + BitVec.zeroExtend 64 (0x0f8#12) = S.ctx + 248#64 := rfl
    simp only [upd_apply, BitVec.reduceEq, reduceIte, a19, b19, ef8]
    have hsymH : lookup "gcm_ghash_v8" opensslDebianAesGcmCtText.symbols = some
        ((lookup "gcm_ghash_v8" opensslDebianAesGcmCtText.symbols).getD 0) := by decide +kernel
    refine got_ok W_ gG hsymH (symbol_mem hsymH) T hC1' hC2' ?_
    rw [show D + 13 + 2 = D + 15 from by omega]
    refine sCmp T hC1' hC2' (D+15) 2#5 0#5 (by decide) (by decide) p15 ?_
    have hfn : lib.fnAddr S.pl "gcm_ghash_v8" = S.pl.base + BitVec.ofNat 64
        ((lookup "gcm_ghash_v8" opensslDebianAesGcmCtText.symbols).getD 0) := fnAddr_of hsymH
    have hne2 : ∀ a : BitVec 64, ConditionHolds .NE (AddWithCarry64 a (~~~a) true).2 = false := by
      intro a; rw [ne_cmp]; simp
    refine sBcond T hC1' hC2' (D+16) .NE o16 p16 (D + 17)
      (by
        simp only [upd_apply, BitVec.reduceEq, reduceIte, ← hfn]
        rw [hne2, if_neg (by decide)]; exact at_succ _ _)
      (by
        simp only [upd_apply, BitVec.reduceEq, reduceIte, ← hfn]
        rw [hne2, if_neg (by decide)]; exact at_succ _ _) ?_
    refine bulk W_ (D + 17) J o7 o23 hE hD' hblG hsymG hwG hG hfr hblA hsymA hwA hA hk T hC1' hC2'
      ?_ ?_ C (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ M1 M2
    · exact hi_upd (hi_upd (hi_upd (hi_upd (hi_upd hi1 _ _ (by decide)) _ _ (by decide)) _ _
        (by decide)) _ _ (by decide)) _ _ (by decide)
    · exact hi_upd (hi_upd (hi_upd (hi_upd (hi_upd hi2 _ _ (by decide)) _ _ (by decide)) _ _
        (by decide)) _ _ (by decide)) _ _ (by decide)
    all_goals
      simp only [upd_apply, BitVec.reduceEq, reduceIte, a1, b1, a3, b3, a19, b19, a20, b20, a21,
        b21, a22, b22]

end

end AesGcmCtUpd
end

section
/-! # `generic_aes_gcm_cipher_update` is constant-time at a call -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtUpd

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

theorem provUpdatePre_eq (pl : Placement) (pm eb : List (BitVec 8)) (io : Option Bool)
    (x o : List (BitVec 8)) (ca : BitVec 64) (cap : BitVec 32) (s : State) :
    provUpdatePre pl (pm, eb, io, x, o, ca, cap) s =
      (⌜pm.length = 88 ∧ (s.readReg64 .x2).toNat = x.length ∧ o.length = x.length ∧
          x.length ≤ 2 ^ 36 ∧ NoSignedWrap (s.readReg64 .x1) x.length ∧ CapOk cap⌝ ∗
        (s.readReg64 .x0 ↦ₛ pm) ∗ provEng pl (s.readReg64 .x0) eb ∗
        ioPre io (s.readReg64 .x1) (s.readReg64 .x3) x o ∗ armcapRes pl ca cap ∗
        stackFrame s 368) := rfl

/-- The precondition of one run, unfolded. -/
theorem entry_side {pl : Placement} {c : State} {pm eb : List (BitVec 8)} {io : Option Bool}
    {x o : List (BitVec 8)} {ca : BitVec 64} {cap : BitVec 32} {F : SepProp}
    (hm : c.mem ⊨ provUpdatePre pl (pm, eb, io, x, o, ca, cap) c ∗
      AesGcmDebianCt.lib.dataInit pl ∗ F) :
    (pm.length = 88 ∧ (c.regs.regs 2#5).toNat = x.length ∧ o.length = x.length ∧
      x.length ≤ 2 ^ 36 ∧ NoSignedWrap (c.regs.regs 1#5) x.length ∧ CapOk cap) ∧
    EngOk pl (c.regs.regs 0#5) eb ∧
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64,
      c.mem ⊨ ((c.sp - 64#64) ↦₆₄ v0) ∗ ((c.sp - 56#64) ↦₆₄ v1) ∗ ((c.sp - 48#64) ↦₆₄ v2) ∗
        ((c.sp - 40#64) ↦₆₄ v3) ∗ ((c.sp - 32#64) ↦₆₄ v4) ∗ ((c.sp - 24#64) ↦₆₄ v5) ∗
        ((c.sp - 16#64) ↦₆₄ v6) ∗ ((c.sp - 8#64) ↦₆₄ v7) ∗
        ((c.regs.regs 0#5 ↦ₛ pm) ∗ ((c.regs.regs 0#5 + 248#64) ↦ₛ eb) ∗
          ioPre io (c.regs.regs 1#5) (c.regs.regs 3#5) x o ∗ armcapRes pl ca cap ∗
          stackFrameAt (c.sp - 64#64) 304 ∗ AesGcmDebianCt.lib.dataInit pl ∗ F) := by
  have e0 : c.readReg64 .x0 = c.regs.regs 0#5 := rfl
  have e1 : c.readReg64 .x1 = c.regs.regs 1#5 := rfl
  have e2 : c.readReg64 .x2 = c.regs.regs 2#5 := rfl
  have e3 : c.readReg64 .x3 = c.regs.regs 3#5 := rfl
  rw [provUpdatePre_eq, e0, e1, e2, e3, region_frame c 368 rfl (by omega) (by omega),
    frame_split c.sp 64 304 368 rfl rfl (by omega) rfl (by omega), frame64] at hm
  unfold provEng at hm
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨hf, hm⟩ := hm
  have hm2 : c.mem ⊨ ⌜EngOk pl (c.regs.regs 0#5) eb⌝ ∗
      ((∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
        ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
        ((c.sp - 64#64) ↦₆₄ v0) ∗ ((c.sp - 56#64) ↦₆₄ v1) ∗ ((c.sp - 48#64) ↦₆₄ v2) ∗
        ((c.sp - 40#64) ↦₆₄ v3) ∗ ((c.sp - 32#64) ↦₆₄ v4) ∗ ((c.sp - 24#64) ↦₆₄ v5) ∗
        ((c.sp - 16#64) ↦₆₄ v6) ∗ ((c.sp - 8#64) ↦₆₄ v7)) ∗
        ((c.regs.regs 0#5 ↦ₛ pm) ∗ ((c.regs.regs 0#5 + 248#64) ↦ₛ eb) ∗
          ioPre io (c.regs.regs 1#5) (c.regs.regs 3#5) x o ∗ armcapRes pl ca cap ∗
          stackFrameAt (c.sp - 64#64) 304 ∗ AesGcmDebianCt.lib.dataInit pl ∗ F)) :=
    Satisfies.of_eq hm (by ac_rfl)
  rw [sat_pure_sep] at hm2
  obtain ⟨hE, hm2⟩ := hm2
  refine ⟨hf, hE, ?_⟩
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, h⟩ := hm2
  exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, Satisfies.of_eq h (by simp only [sepConj_assoc])⟩

section
variable {S : Sh} {g1 g2 : Own} {stop₁ stop₂ : State → Prop} (W_ : World S g1 g2 stop₁ stop₂)
include W_

/-- From the entry, for either direction. -/
theorem walk
    (hGE : GcmCall S 59840 4 false 176) (hGD : GcmCall S 60804 4 false 144)
    (hAE : ArmCall S 64292) (hAD : ArmCall S 64812)
    (hCE : GcmCall S ((lookup "CRYPTO_gcm128_encrypt_ctr32"
      opensslDebianAesGcmCtText.symbols).getD 0) 5 true 304)
    (hCD : GcmCall S ((lookup "CRYPTO_gcm128_decrypt_ctr32"
      opensslDebianAesGcmCtText.symbols).getD 0) 5 true 304)
    (s1 : lookup "CRYPTO_gcm128_encrypt" opensslDebianAesGcmCtText.symbols = some 59840)
    (s2 : lookup "CRYPTO_gcm128_decrypt" opensslDebianAesGcmCtText.symbols = some 60804)
    (s3 : lookup "armv8_aes_gcm_encrypt" opensslDebianAesGcmCtText.symbols = some 64292)
    (s4 : lookup "armv8_aes_gcm_decrypt" opensslDebianAesGcmCtText.symbols = some 64812)
    (hbit : encBit g1.pm = encBit g2.pm)
    {t1 t2 : State} (T : Two S.pl stop₁ stop₂ t1 t2)
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (hC1 : (P S.pl S.ex).CodeLoaded m1)
    (hC2 : (P S.pl S.ex).CodeLoaded m2) (hi1 : Hi g1 r1) (hi2 : Hi g2 r2)
    {cb1 cb2 : List (BitVec 8)} (C : Ctx2 S cb1 cb2)
    (a0 : r1 0#5 = S.ctx) (b0 : r2 0#5 = S.ctx)
    (a1 : r1 1#5 = S.inp) (b1 : r2 1#5 = S.inp)
    (a2 : r1 2#5 = BitVec.ofNat 64 S.len) (b2 : r2 2#5 = BitVec.ofNat 64 S.len)
    (a3 : r1 3#5 = S.out) (b3 : r2 3#5 = S.out)
    (a19 : r1 19#5 = S.ctx) (b19 : r2 19#5 = S.ctx)
    (a20 : r1 20#5 = BitVec.ofNat 64 S.len) (b20 : r2 20#5 = BitVec.ofNat 64 S.len)
    (a21 : r1 21#5 = S.out) (b21 : r2 21#5 = S.out)
    (a22 : r1 22#5 = S.inp) (b22 : r2 22#5 = S.inp)
    (a23 : r1 23#5 = g1.c.regs.regs 23#5) (b23 : r2 23#5 = g2.c.regs.regs 23#5)
    (a24 : r1 24#5 = g1.c.regs.regs 24#5) (b24 : r2 24#5 = g2.c.regs.regs 24#5)
    {x1 y1 x2 y2 : BitVec 64}
    (hm1 : S.Mem g1 m1 cb1 (ioPre S.io S.inp S.out g1.x g1.oo) x1 y1)
    (hm2 : S.Mem g2 m2 cb2 (ioPre S.io S.inp S.out g2.x g2.oo) x2 y2) :
    Obs2 S.pl S.ex stop₁ stop₂ t1 t2 9 r1 r2 S.T ps1 ps2 m1 m2 v1 v2 := by
  have o9 : Ok 9 (.ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x54#64)) := by
    decide +kernel
  have o10 : Ok 10 (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 19#5) 0x2b8#64)) := by
    decide +kernel
  have o11 : Ok 11 (.tbz .W32 false (.gpr 0#5) 0 0xa8#64) := by decide +kernel
  have rd : ∀ (g : Own) (G : Fine S g) (m : Memory) (cb : List (BitVec 8)) (IO : SepProp)
      (a b : BitVec 64), S.Mem g m cb IO a b →
      (m.canRead (S.ctx + 0x54#64) 1 = true ∧
        ((m.read8 (S.ctx + 0x54#64)).zeroExtend 64).getLsbD 0 = encBit g.pm) ∧
      (m.canRead (S.ctx + 696#64) 8 = true ∧ m.read64 (S.ctx + 696#64) = S.q) := by
    intro g G m cb IO a b hm
    unfold Sh.Mem at hm
    have hpm : Readable m S.ctx g.pm := by
      exact readable_of_rw (Satisfies.of_eq hm rfl)
    refine ⟨⟨canRead_slice hpm 84 1 (by rw [G.pm]; omega), ?_⟩, ?_⟩
    · have := read8_of hpm 84 (by rw [G.pm]; omega)
      have e : S.ctx + 0x54#64 = S.ctx + BitVec.ofNat 64 84 := rfl
      rw [e, this]
      unfold encBit
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [G.pm]; omega),
        Option.getD_some]
      simp
    · have h : m ⊨ ((S.ctx + 696#64) ↦₆₄ S.q) ∗ ((S.ctx ↦ₛ g.pm) ∗
          ((S.ctx + 248#64) ↦ₛ cb) ∗ ((S.ctx + 704#64) ↦ₛ g.ks) ∗
          ((S.ctx + 948#64) ↦ₛ g.rest) ∗ IO ∗ armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗
          AesGcmDebianCt.lib.dataInit S.pl ∗ S.Sav g a b ∗ g.F) :=
        Satisfies.of_eq hm (by ac_rfl)
      exact ⟨(sat64_read h).2.1, (sat64_read h).1⟩
  have R1 := rd g1 W_.G1 m1 cb1 _ _ _ hm1
  have R2 := rd g2 W_.G2 m2 cb2 _ _ _ hm2
  refine sLdrB T hC1 hC2 9 0#5 0#5 (by decide) (by decide) 0x54#64 o9 (a0.trans b0.symm)
    (by rw [a0]; exact R1.1.1) (by rw [b0]; exact R2.1.1) ?_
  simp only [a0, b0]
  refine sLdr T hC1 hC2 10 4#5 19#5 (by decide) (by decide) 0x2b8#64 o10
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19, b19])
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, a19]; exact R1.2.1)
    (by simp only [upd_apply, BitVec.reduceEq, reduceIte, b19]; exact R2.2.1) ?_
  have e2b8 : S.ctx + 0x2b8#64 = S.ctx + 696#64 := rfl
  simp only [upd_apply, BitVec.reduceEq, reduceIte, a19, b19, e2b8, R1.2.2, R2.2.2]
  have hq0 : S.q ≠ 0#64 := by
    intro e
    have hnw := base_nowrap T.hP
    have := congrArg BitVec.toNat e
    rcases W_.H.q with hq | hq <;>
    · rw [hq, BitVec.toNat_add, BitVec.toNat_ofNat] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
  have hk : ∀ (y z : BitVec 64) (g : Own) (r : BitVec 5 → BitVec 64), Hi g r →
      Hi g (upd (upd r 0#5 y) 4#5 z) := fun y z g r h =>
    hi_upd (hi_upd h _ _ (by decide)) _ _ (by decide)
  cases henc : encBit g1.pm
  · -- decryption
    have henc2 : encBit g2.pm = false := hbit ▸ henc
    refine sTbz T hC1 hC2 11 0#5 (by decide) 0 0xa8#64 o11 53
      (by
        simp only [upd_apply, BitVec.reduceEq, reduceIte]
        rw [R1.1.2, henc, if_pos rfl]; exact at_add _ 11 42 _ rfl)
      (by
        simp only [upd_apply, BitVec.reduceEq, reduceIte]
        rw [R2.1.2, henc2, if_pos rfl]; exact at_add _ 11 42 _ rfl) ?_
    refine dir W_ 53 115 116 0x14c#64 0xec#64 0xd0#64 0xbc#64 0x124#64 0x5c#64
      (by unfold DirOk; decide +kernel) (by unfold BulkOk; decide +kernel) (by omega)
      (symA := "aes_v8_ctr32_encrypt_blocks") (symB := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")
      (oA := 7872) (oB := 5248) (wA1 := 0x90000002#32) (wA2 := 0xf9400042#32)
      (wB1 := 0x90000000#32) (wB2 := 0xf9400000#32) (wG1 := 0x90000000#32) (wG2 := 0xf9400000#32)
      (by unfold GotOk; decide +kernel) (by unfold GotOk; decide +kernel)
      (by unfold GotOk; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) W_.H.q hq0
      (nameG := "CRYPTO_gcm128_decrypt") (nameA := "armv8_aes_gcm_decrypt")
      (by decide +kernel) s2 (by decide +kernel) hGD (Or.inr rfl)
      (by decide +kernel) s4 (by decide +kernel) hAD
      (tail_dec W_ _ (by decide +kernel) hCD) T hC1 hC2 (hk _ _ _ _ hi1) (hk _ _ _ _ hi2) C
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm1 hm2
    all_goals
      simp only [upd_apply, BitVec.reduceEq, reduceIte, a1, b1, a2, b2, a3, b3, a19, b19, a20,
        b20, a21, b21, a22, b22, a23, b23, a24, b24]
  · -- encryption
    have henc2 : encBit g2.pm = true := hbit ▸ henc
    refine sTbz T hC1 hC2 11 0#5 (by decide) 0 0xa8#64 o11 12
      (by
        simp only [upd_apply, BitVec.reduceEq, reduceIte]
        rw [R1.1.2, henc, if_neg (by decide)]; exact at_succ _ _)
      (by
        simp only [upd_apply, BitVec.reduceEq, reduceIte]
        rw [R2.1.2, henc2, if_neg (by decide)]; exact at_succ _ _) ?_
    refine dir W_ 12 94 95 0x20c#64 0x13c#64 0x120#64 0x10c#64 0x1c8#64 0xac#64
      (by unfold DirOk; decide +kernel) (by unfold BulkOk; decide +kernel) (by omega)
      (symA := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3") (symB := "aes_v8_ctr32_encrypt_blocks")
      (oA := 5248) (oB := 7872) (wA1 := 0x90000002#32) (wA2 := 0xf9400042#32)
      (wB1 := 0x90000000#32) (wB2 := 0xf9400000#32) (wG1 := 0x90000000#32) (wG2 := 0xf9400000#32)
      (by unfold GotOk; decide +kernel) (by unfold GotOk; decide +kernel)
      (by unfold GotOk; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) W_.H.q.symm hq0
      (nameG := "CRYPTO_gcm128_encrypt") (nameA := "armv8_aes_gcm_encrypt")
      (by decide +kernel) s1 (by decide +kernel) hGE (Or.inl rfl)
      (by decide +kernel) s3 (by decide +kernel) hAE
      (tail_enc W_ _ (by decide +kernel) hCE) T hC1 hC2 (hk _ _ _ _ hi1) (hk _ _ _ _ hi2) C
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm1 hm2
    all_goals
      simp only [upd_apply, BitVec.reduceEq, reduceIte, a1, b1, a2, b2, a3, b3, a19, b19, a20,
        b20, a21, b21, a22, b22, a23, b23, a24, b24]

end

end AesGcmCtUpd

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtUpd
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

theorem aesGcmCtUpdate_main :
    ctCallOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" 4 provUpdatePre
      provUpdatePub provUpdatePost := by
  refine callOk_intro 65344 (by decide +kernel) (fun pl ex hEnv => ?_)
  intro stop₁ stop₂ hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨pm1, eb1, io1, x1, o1, ca1, cap1⟩ := x1
  obtain ⟨pm2, eb2, io2, x2, o2, ca2, cap2⟩ := x2
  obtain ⟨hbit, heng, hio, hca, hcap⟩ := hpub
  subst hio hca hcap
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  have hP := placeable hEnv
  obtain ⟨⟨hpm1, hlen1, ho1, hlim1, hnw1, hcap⟩, hE1, v0, v1, v2, v3, v4, v5, v6, v7, M1⟩ :=
    entry_side hm1
  obtain ⟨⟨hpm2, hlen2, ho2, _, _, _⟩, hE2, w0, w1, w2, w3, w4, w5, w6, w7, M2⟩ :=
    entry_side hm2
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a1 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have a2 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  have a3 : c2.regs.regs 3#5 = c1.regs.regs 3#5 := (hargs 3#5 (by decide)).symm
  have hxlen : x2.length = x1.length := by rw [← hlen2, ← hlen1, a2]
  -- the engine's public bytes
  have lcb1 : (eb1.take 448).length = 448 := by rw [List.length_take, hE1.1]; omega
  obtain ⟨hpubC, hpubQ, _⟩ := engPub_split hE1.1 hE2.1 heng
  have htail : (eb1.drop 696).take 4 = (eb2.drop 696).take 4 := by
    unfold engPubBytes at heng
    refine (List.append_inj heng ?_).2
    have l1 := hE1.1
    have l2 := hE2.1
    rw [List.length_append, List.length_append, ctxPubBytes_length (by simp; omega),
      ctxPubBytes_length (by simp; omega)]
    simp; omega
  obtain ⟨q, hq⟩ := eight_bytes ((eb1.drop 448).take 8) (by have := hE1.1; simp; omega)
  have hq2 : (eb2.drop 448).take 8 = unpack64 q := by rw [hq, hpubQ]
  have hqv : q.toNat = uAt 8 eb1 448 := by
    rw [← uAt_unpack q, hq]
    apply uAt_congr
    intro k hk
    simp only [List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_take, if_pos hk,
      List.getElem?_drop]
  have hqf : q = pl.base + BitVec.ofNat 64 7872 ∨ q = pl.base + BitVec.ofNat 64 5248 := by
    rcases hE1.2.2.1 with h | h
    · left
      rw [← fnAddr_of (name := "aes_v8_ctr32_encrypt_blocks") (off := 7872) (pl := pl)
        (by decide +kernel)]
      exact BitVec.eq_of_toNat_eq (hqv.trans h)
    · right
      rw [← fnAddr_of (name := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3") (off := 5248)
        (pl := pl) (by decide +kernel)]
      exact BitVec.eq_of_toNat_eq (hqv.trans h)
  -- the shared data
  obtain ⟨S, hS⟩ : ∃ S : Sh, S = ⟨pl, ex, c1.regs.regs 0#5, c1.regs.regs 1#5,
      c1.regs.regs 3#5, x1.length, c1.sp, q, io1, ca1, cap1⟩ := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : Own, g = ⟨c1, pm1, eb1, x1, o1, (eb1.drop 456).take 244,
      eb1.drop 700, F1⟩ := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : Own, g = ⟨c2, pm2, eb2, x2, o2, (eb2.drop 456).take 244,
      eb2.drop 700, F2⟩ := ⟨_, rfl⟩
  have W_ : World S g1 g2 stop₁ stop₂ := by
    subst hS hg1 hg2
    refine ⟨⟨hEnv, hlim1, hnw1, hcap, hqf, hal⟩, ?_, ?_, rfl, rfl, a1, a3, ?_, ?_⟩
    · exact ⟨hpm1, rfl, ho1, by have := hE1.1; simp; omega, hE1.2.2.2,
        by have := hE1.1; simp; omega, rfl, rfl⟩
    · exact ⟨hpm2, hxlen, ho2, by have := hE2.1; simp; omega, hE2.2.2.2,
        by have := hE2.1; simp; omega, a0, hsp.symm⟩
    · show (((eb1.drop 456).take 244).drop 240).take 4 =
        (((eb2.drop 456).take 244).drop 240).take 4
      have e : ∀ eb : List (BitVec 8),
          (((eb.drop 456).take 244).drop 240).take 4 = (eb.drop 696).take 4 := by
        intro eb
        rw [List.drop_take, List.take_take, List.drop_drop]
        rfl
      rw [e, e, htail]
    · exact hk
  have C : Ctx2 S (eb1.take 448) (eb2.take 448) := by
    subst hS
    exact ⟨hE1.2.1, a0 ▸ hE2.2.1, hpubC⟩
  have s1 : lookup "CRYPTO_gcm128_encrypt" opensslDebianAesGcmCtText.symbols = some 59840 := by
    decide +kernel
  have s2 : lookup "CRYPTO_gcm128_decrypt" opensslDebianAesGcmCtText.symbols = some 60804 := by
    decide +kernel
  have s3 : lookup "armv8_aes_gcm_encrypt" opensslDebianAesGcmCtText.symbols = some 64292 := by
    decide +kernel
  have s4 : lookup "armv8_aes_gcm_decrypt" opensslDebianAesGcmCtText.symbols = some 64812 := by
    decide +kernel
  have gcm := AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_api
  have arm := AesGcmDebianCt.ctPublicCallOk_armv8_aes_gcm_encrypt_decrypt_returns_len
  have hGE : CallCT pl ex (pl.base + BitVec.ofNat 64 59840) 4 (gcmCryptPre false 176)
      gcmCryptPub (gcmCryptPost 176 pl) := call_of gcm.2.2.2.1.2 59840 s1 hEnv
  have hGD : CallCT pl ex (pl.base + BitVec.ofNat 64 60804) 4 (gcmCryptPre false 144)
      gcmCryptPub (gcmCryptPost 144 pl) := call_of gcm.2.2.2.2.1.2 60804 s2 hEnv
  have hCE := call_of (pl := pl) (ex := ex) gcm.2.2.2.2.2.1.2
    ((lookup "CRYPTO_gcm128_encrypt_ctr32" opensslDebianAesGcmCtText.symbols).getD 0)
    (by decide +kernel) hEnv
  have hCD := call_of (pl := pl) (ex := ex) gcm.2.2.2.2.2.2.1.2
    ((lookup "CRYPTO_gcm128_decrypt_ctr32" opensslDebianAesGcmCtText.symbols).getD 0)
    (by decide +kernel) hEnv
  have hAE := call_of (pl := pl) (ex := ex) arm.1.2 64292 s3 hEnv
  have hAD := call_of (pl := pl) (ex := ex) arm.2.2 64812 s4 hEnv
  -- the prologue
  have T : Two S.pl stop₁ stop₂ c1 c2 := by subst hS; exact ⟨hc, hrun1, hrun2, hP⟩
  have hTal : S.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) W_.H.al
  have eS : S.pl = pl := by subst hS; rfl
  have eX : S.ex = ex := by subst hS; rfl
  have esp : S.sp = c1.sp := by subst hS; rfl
  have ec1 : g1.c = c1 := by subst hg1; rfl
  have ec2 : g2.c = c2 := by subst hg2; rfl
  have t : ∀ (k j : Nat), j + k = 64 → c1.sp - BitVec.ofNat 64 j = S.T + BitVec.ofNat 64 k := by
    intro k j h
    unfold Sh.T
    rw [esp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := c1.sp.isLt
    omega
  have t0 : c1.sp - 64#64 = S.T := by unfold Sh.T; rw [esp]
  have t8 : c1.sp - 56#64 = S.T + 8#64 := t 8 56 rfl
  have t16 : c1.sp - 48#64 = S.T + 16#64 := t 16 48 rfl
  have t24 : c1.sp - 40#64 = S.T + 24#64 := t 24 40 rfl
  have t32 : c1.sp - 32#64 = S.T + 32#64 := t 32 32 rfl
  have t40 : c1.sp - 24#64 = S.T + 40#64 := t 40 24 rfl
  have t48 : c1.sp - 16#64 = S.T + 48#64 := t 48 16 rfl
  have t56 : c1.sp - 8#64 = S.T + 56#64 := t 56 8 rfl
  rw [← hsp] at M2
  rw [t0, t8, t16, t24, t32, t40, t48, t56] at M1 M2
  have side : ∀ (g : Own) (eb : List (BitVec 8)) (m : Memory) (u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
      eb.length = 712 → (eb.drop 448).take 8 = unpack64 S.q → g.ks = (eb.drop 456).take 244 →
      g.rest = eb.drop 700 →
      (m ⊨ (S.T ↦₆₄ u0) ∗ ((S.T + 8#64) ↦₆₄ u1) ∗ ((S.T + 16#64) ↦₆₄ u2) ∗
        ((S.T + 24#64) ↦₆₄ u3) ∗ ((S.T + 32#64) ↦₆₄ u4) ∗ ((S.T + 40#64) ↦₆₄ u5) ∗
        ((S.T + 48#64) ↦₆₄ u6) ∗ ((S.T + 56#64) ↦₆₄ u7) ∗
        ((S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ eb) ∗ ioPre S.io S.inp S.out g.x g.oo ∗
          armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗
          AesGcmDebianCt.lib.dataInit S.pl ∗ g.F)) →
      m ⊨ (S.T ↦₆₄ u0) ∗ ((S.T + 8#64) ↦₆₄ u1) ∗ ((S.T + 16#64) ↦₆₄ u2) ∗
        ((S.T + 24#64) ↦₆₄ u3) ∗ ((S.T + 32#64) ↦₆₄ u4) ∗ ((S.T + 40#64) ↦₆₄ u5) ∗
        ((S.T + 48#64) ↦₆₄ u6) ∗ ((S.T + 56#64) ↦₆₄ u7) ∗
        ((S.ctx ↦ₛ g.pm) ∗ ((S.ctx + 248#64) ↦ₛ eb.take 448) ∗
          ((S.ctx + 696#64) ↦₆₄ S.q) ∗ ((S.ctx + 704#64) ↦ₛ g.ks) ∗
          ((S.ctx + 948#64) ↦ₛ g.rest) ∗ ioPre S.io S.inp S.out g.x g.oo ∗
          armcapRes S.pl S.ca S.cap ∗ stackFrameAt S.T 304 ∗
          AesGcmDebianCt.lib.dataInit S.pl ∗ g.F) := by
    intro g eb m u0 u1 u2 u3 u4 u5 u6 u7 l hq hks hrest h
    rw [eng_split S.ctx eb l, hq, ← pointsTo64_eq_bytes, ← hks, ← hrest] at h
    exact Satisfies.of_eq h (by simp only [sepConj_assoc])
  have eq1 : (eb1.drop 448).take 8 = unpack64 S.q := by rw [hS]; exact hq.symm
  have eq2 : (eb2.drop 448).take 8 = unpack64 S.q := by rw [hS]; exact hq2
  rw [a0, a1, a3] at M2
  have M1' := side g1 eb1 c1.mem v0 v1 v2 v3 v4 v5 v6 v7 hE1.1 eq1 (by rw [hg1])
    (by rw [hg1]) (by rw [hg1]; subst hS; exact M1)
  have M2' := side g2 eb2 c2.mem w0 w1 w2 w3 w4 w5 w6 w7 hE2.1 eq2 (by rw [hg2])
    (by rw [hg2]) (by rw [hg2]; subst hS; exact M2)
  clear M1 M2 side
  have hC1' : (P S.pl S.ex).CodeLoaded c1.mem := by rw [eS, eX]; exact hCL1
  have hC2' : (P S.pl S.ex).CodeLoaded c2.mem := by rw [eS, eX]; exact hCL2
  have es1 : c1 = mkS c1 (at_ S.pl 0) g1.c.regs.regs S.sp c1.pstate c1.mem c1.vregs.regs := by
    conv => lhs; rw [← mkS_self c1]
    rw [ec1, esp, eS, hpc1]; rfl
  have es2 : c2 = mkS c2 (at_ S.pl 0) g2.c.regs.regs S.sp c2.pstate c2.mem c2.vregs.regs := by
    conv => lhs; rw [← mkS_self c2]
    rw [ec2, esp, eS, hpc2, ← hsp]; rfl
  rw [← eS, ← eX]
  refine oe_congr es1 es2 ?_
  have eT : S.sp + 0xffffffffffffffc0#64 = S.T := by unfold Sh.T; bv_omega
  have a8 : S.T + 8#64 = S.T + 8#64 := rfl
  refine sHint T hC1' hC2' 0 0x19#7 (by decide +kernel) ?_
  -- stp x29, x30, [sp, #-64]!
  have W1a := two_write M1' (g1.c.regs.regs 29#5) (g1.c.regs.regs 30#5)
  have W2a := two_write M2' (g2.c.regs.regs 29#5) (g2.c.regs.regs 30#5)
  refine sStpPre T hC1' hC2' 1 29#5 30#5 (by decide) (by decide) 0xffffffffffffffc0#64
    (by decide +kernel) W_.H.al (by rw [eT]; exact W1a.1) (by rw [eT]; exact W1a.2.1)
    (by rw [eT]; exact W2a.1) (by rw [eT]; exact W2a.2.1) ?_
  rw [eT]
  intro hC1a hC2a
  have M1a := W1a.2.2
  have M2a := W2a.2.2
  generalize (c1.mem.write64 S.T (g1.c.regs.regs 29#5)).write64 (S.T + 8#64)
    (g1.c.regs.regs 30#5) = n1 at M1a hC1a ⊢
  generalize (c2.mem.write64 S.T (g2.c.regs.regs 29#5)).write64 (S.T + 8#64)
    (g2.c.regs.regs 30#5) = n2 at M2a hC2a ⊢
  clear W1a W2a M1' M2'
  refine sFp T hC1a hC2a 2 29#5 (by decide) 0x000#12 (by decide +kernel) ?_
  -- stp x19, x20, [sp, #16]
  have e24 : S.T + 0x10#64 + 8#64 = S.T + 24#64 := by rw [BitVec.add_assoc]; rfl
  have pull2 : ∀ {A B X Y Z : SepProp} {m : Memory}, (m ⊨ A ∗ B ∗ X ∗ Y ∗ Z) →
      m ⊨ X ∗ Y ∗ (A ∗ B ∗ Z) := fun h => Satisfies.of_eq h (by ac_rfl)
  have W1b := two_write (pull2 M1a) (g1.c.regs.regs 19#5) (g1.c.regs.regs 20#5)
  have W2b := two_write (pull2 M2a) (g2.c.regs.regs 19#5) (g2.c.regs.regs 20#5)
  refine sStpSp T hC1a hC2a 3 19#5 20#5 (by decide) (by decide) 0x10#64 (by decide +kernel) hTal
    W1b.1 (by rw [e24]; exact W1b.2.1) W2b.1 (by rw [e24]; exact W2b.2.1) ?_
  rw [e24]
  simp only [upd_apply, BitVec.reduceEq, reduceIte]
  intro hC1b hC2b
  have M1b := W1b.2.2
  have M2b := W2b.2.2
  generalize (n1.write64 (S.T + 0x10#64) (g1.c.regs.regs 19#5)).write64 (S.T + 24#64)
    (g1.c.regs.regs 20#5) = o1m at M1b hC1b ⊢
  generalize (n2.write64 (S.T + 0x10#64) (g2.c.regs.regs 19#5)).write64 (S.T + 24#64)
    (g2.c.regs.regs 20#5) = o2m at M2b hC2b ⊢
  clear W1b W2b M1a M2a
  refine sMov T hC1b hC2b 4 19#5 0#5 (by decide) (by decide) (by decide +kernel) ?_
  refine sMov T hC1b hC2b 5 20#5 2#5 (by decide) (by decide) (by decide +kernel) ?_
  simp only [upd_apply, BitVec.reduceEq, reduceIte]
  -- stp x21, x22, [sp, #32]
  have e40 : S.T + 0x20#64 + 8#64 = S.T + 40#64 := by rw [BitVec.add_assoc]; rfl
  have pull4 : ∀ {X Y A B C D Z : SepProp} {m : Memory},
      (m ⊨ X ∗ Y ∗ (A ∗ B ∗ C ∗ D ∗ Z)) → m ⊨ C ∗ D ∗ (X ∗ Y ∗ A ∗ B ∗ Z) :=
    fun h => Satisfies.of_eq h (by ac_rfl)
  have W1c := two_write (pull4 M1b) (g1.c.regs.regs 21#5) (g1.c.regs.regs 22#5)
  have W2c := two_write (pull4 M2b) (g2.c.regs.regs 21#5) (g2.c.regs.regs 22#5)
  refine sStpSp T hC1b hC2b 6 21#5 22#5 (by decide) (by decide) 0x20#64 (by decide +kernel) hTal
    W1c.1 (by rw [e40]; exact W1c.2.1) W2c.1 (by rw [e40]; exact W2c.2.1) ?_
  rw [e40]
  simp only [upd_apply, BitVec.reduceEq, reduceIte]
  intro hC1c hC2c
  have M1c : S.Mem g1 ((o1m.write64 (S.T + 0x20#64) (g1.c.regs.regs 21#5)).write64 (S.T + 40#64)
      (g1.c.regs.regs 22#5)) (eb1.take 448) (ioPre S.io S.inp S.out g1.x g1.oo) v6 v7 := by
    unfold Sh.Mem Sh.Sav
    exact Satisfies.of_eq W1c.2.2 (by ac_rfl)
  have M2c : S.Mem g2 ((o2m.write64 (S.T + 0x20#64) (g2.c.regs.regs 21#5)).write64 (S.T + 40#64)
      (g2.c.regs.regs 22#5)) (eb2.take 448) (ioPre S.io S.inp S.out g2.x g2.oo) w6 w7 := by
    unfold Sh.Mem Sh.Sav
    exact Satisfies.of_eq W2c.2.2 (by ac_rfl)
  generalize (o1m.write64 (S.T + 0x20#64) (g1.c.regs.regs 21#5)).write64 (S.T + 40#64)
    (g1.c.regs.regs 22#5) = q1m at M1c hC1c ⊢
  generalize (o2m.write64 (S.T + 0x20#64) (g2.c.regs.regs 21#5)).write64 (S.T + 40#64)
    (g2.c.regs.regs 22#5) = q2m at M2c hC2c ⊢
  clear W1c W2c M1b M2b
  refine sMov T hC1c hC2c 7 21#5 3#5 (by decide) (by decide) (by decide +kernel) ?_
  refine sMov T hC1c hC2c 8 22#5 1#5 (by decide) (by decide) (by decide +kernel) ?_
  simp only [upd_apply, BitVec.reduceEq, reduceIte]
  have hi : ∀ (g : Own) (y29 y19 y20 y21 y22 : BitVec 64),
      Hi g (upd (upd (upd (upd (upd g.c.regs.regs 29#5 y29) 19#5 y19) 20#5 y20) 21#5 y21)
        22#5 y22) := fun g _ _ _ _ _ =>
    hi_upd (hi_upd (hi_upd (hi_upd (hi_upd (fun _ _ _ => rfl) _ _ (by decide)) _ _
      (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)
  have r0 : g1.c.regs.regs 0#5 = S.ctx := W_.G1.r0
  have s0 : g2.c.regs.regs 0#5 = S.ctx := W_.G2.r0
  have r2 : g1.c.regs.regs 2#5 = BitVec.ofNat 64 S.len := by
    subst hS hg1
    apply BitVec.eq_of_toNat_eq
    show (c1.regs.regs 2#5).toNat = (BitVec.ofNat 64 x1.length).toNat
    rw [hlen1, BitVec.toNat_ofNat]; omega
  have sr2 : g2.c.regs.regs 2#5 = BitVec.ofNat 64 S.len := by
    rw [← r2, ec1, ec2, a2]
  have r1' : g1.c.regs.regs 1#5 = S.inp := W_.A1
  have s1' : g2.c.regs.regs 1#5 = S.inp := W_.B1
  have r3 : g1.c.regs.regs 3#5 = S.out := W_.A3
  have sr3 : g2.c.regs.regs 3#5 = S.out := W_.B3
  have hGE' : GcmCall S 59840 4 false 176 := by subst hS; exact hGE
  have hGD' : GcmCall S 60804 4 false 144 := by subst hS; exact hGD
  have hAE' : ArmCall S 64292 := by subst hS; exact hAE
  have hAD' : ArmCall S 64812 := by subst hS; exact hAD
  have hCE' : GcmCall S ((lookup "CRYPTO_gcm128_encrypt_ctr32"
      opensslDebianAesGcmCtText.symbols).getD 0) 5 true 304 := by subst hS; exact hCE
  have hCD' : GcmCall S ((lookup "CRYPTO_gcm128_decrypt_ctr32"
      opensslDebianAesGcmCtText.symbols).getD 0) 5 true 304 := by subst hS; exact hCD
  have hbit' : encBit g1.pm = encBit g2.pm := by subst hg1 hg2; exact hbit
  refine walk W_ hGE' hGD' hAE' hAD' hCE' hCD' s1 s2 s3 s4 hbit' T hC1c hC2c (hi g1 _ _ _ _ _)
    (hi g2 _ _ _ _ _) C ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ M1c M2c
  all_goals
    simp only [upd_apply, BitVec.reduceEq, reduceIte, r0, s0, r1', s1', r2, sr2, r3, sr3]
end

open AesGcmDebianCt in
theorem solution :
    ctCallOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" 4 provUpdatePre
      provUpdatePub provUpdatePost :=
  aesGcmCtUpdate_main
