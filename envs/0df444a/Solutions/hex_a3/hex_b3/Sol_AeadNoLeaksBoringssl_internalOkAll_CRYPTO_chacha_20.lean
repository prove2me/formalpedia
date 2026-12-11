-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOkAll_CRYPTO_chacha_20
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T01:43:11.848787+00:00
-- url     : https://prove2.me/submissions/fd2b6b59-4c91-4ae3-97c1-9ce3de701010

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Theorems.hex_4a.hex_9d.Thm_AeadNoLeaksBoringssl_internalOkAll_ChaCha20_ctr32_nohw
import Theorems.hex_c5.hex_ec.Thm_AeadNoLeaksBoringssl_internalOkAll_ChaCha20_ctr32_neon
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_05.hex_06.Def_ChachaPolyBoringssl_Ctr32Lent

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

namespace ChachaPoly2Fw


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

end ChachaPoly2Fw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Fw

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

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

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

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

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

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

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

theorem al16_sub (x : BitVec 64) (k : Nat) (hk : k % 16 = 0) (hk2 : k < 2 ^ 64)
    (h : x &&& 0b1111#64 = 0#64) : (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  rw [al16_iff] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end ChachaPoly2Fw

end
end

section
section
/-! # 32-bit integer instruction lemmas on abstract states (the ChaCha rounds) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

/-- A `W` register value: the 32-bit word zero-extended. -/
abbrev w32 (a : BitVec 32) : BitVec 64 := a.zeroExtend 64

/-- The low word of a register. -/
abbrev lo32 (a : BitVec 64) : BitVec 32 := a.truncate 32

theorem lo32_w32 (a : BitVec 32) : lo32 (w32 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi, show i < 64 by omega]

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

end ChachaPoly2Chacha

end
end

section
section
/-! # A symbolic executor for the ChaCha round code

A straight-line run of 32-bit additions, XORs and rotations (and a few 64-bit counter updates and
compares) is executed on symbolic words `W` by kernel evaluation (`run`), and `run_sound` turns the
result into facts about the concrete state. Additions and XORs are built by `mkAdd`/`mkXor`, which
order their operands by a cached hash, so that two computations differing only in operand order
give the same term; this is what lets a check compare the code's result with the RFC's quarter
round term for term. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

def mix (k a b : Nat) : Nat := (k * 1000003 + a * 7919 + b * 104729 + 17) % 1000000007

/-- Symbolic 32-bit words. The first argument of each compound constructor is a cached hash. -/
inductive W where
  | var (i : Nat)
  | vl (i j : Nat)
  | add (h : Nat) (a b : W)
  | xor (h : Nat) (a b : W)
  | rotr (h : Nat) (k : Nat) (a : W)
  | shr (h : Nat) (k : Nat) (a : W)
  deriving DecidableEq, Inhabited

def W.h : W → Nat
  | .var i => mix 1 i 0
  | .vl i j => mix 2 i j
  | .add h _ _ => h
  | .xor h _ _ => h
  | .rotr h _ _ => h
  | .shr h _ _ => h

def mkAdd (a b : W) : W :=
  if a.h ≤ b.h then .add (mix 3 a.h b.h) a b else .add (mix 3 b.h a.h) b a
def mkXor (a b : W) : W :=
  if a.h ≤ b.h then .xor (mix 4 a.h b.h) a b else .xor (mix 4 b.h a.h) b a
def mkRotr (k : Nat) (a : W) : W := .rotr (mix 5 k a.h) k a
def mkShr (k : Nat) (a : W) : W := .shr (mix 6 k a.h) k a

/-- The value of a symbolic word, `g` giving the initial words of the general registers and `gv`
the lanes of the initial vector registers. -/
def W.den (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32) : W → BitVec 32
  | .var i => g i
  | .vl i j => gv i j
  | .add _ a b => a.den g gv + b.den g gv
  | .xor _ a b => a.den g gv ^^^ b.den g gv
  | .rotr _ k a => (a.den g gv).rotateRight k
  | .shr _ k a => a.den g gv >>> k

section
variable (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32)

@[simp] theorem den_mkAdd (a b : W) : (mkAdd a b).den g gv = a.den g gv + b.den g gv := by
  unfold mkAdd; split <;> simp [W.den, BitVec.add_comm]
@[simp] theorem den_mkXor (a b : W) : (mkXor a b).den g gv = a.den g gv ^^^ b.den g gv := by
  unfold mkXor; split <;> simp [W.den, BitVec.xor_comm]
@[simp] theorem den_mkRotr (k : Nat) (a : W) : (mkRotr k a).den g gv = (a.den g gv).rotateRight k := rfl
@[simp] theorem den_mkShr (k : Nat) (a : W) : (mkShr k a).den g gv = a.den g gv >>> k := rfl
end

/-! ## Agreement with a concrete state -/

section den
variable (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32) (g64 : Nat → BitVec 64)

end den

section sound
variable {g : Nat → BitVec 32} {gv : Nat → Nat → BitVec 32} {g64 : Nat → BitVec 64} {ps0 : PState}

end sound

end ChachaPoly2Chacha

end
end

section
section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace ChachaPoly2Fw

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

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end ChachaPoly2Fw

end
end

section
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

namespace ChachaPoly2Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2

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

end ChachaPoly2Fw

end
end

section
section
/-! # Running a straight-line block symbolically

`reach_run`: a block of instructions fetched from a code slice, all modelled by `sstep`, run from an
abstract state whose registers agree with the symbolic initial state; the continuation gets the
registers agreeing with the symbolic result. Memory and the stack pointer are unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {g : Nat → BitVec 32} {gv : Nat → Nat → BitVec 32} {g64 : Nat → BitVec 64} {ps0 : PState}

/-- The capability bits of ChaCha's code: FP and Advanced SIMD. -/
abbrev cbits : List V2.HwcapBit := [V2.Hwcap.FP, V2.Hwcap.ASIMD]

theorem cpuHas_of {cpu : V2.Cpu} (h : CpuOk cpu) : CpuHas cbits cpu := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h.1
  · exact h.2

end

/-- A block at offset `F` of the text: its words decode to `is`, none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some)
    (hlen : F + 4 * W.length ≤ 28888) (hF : F % 4 = 0)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    ∀ (k : Nat) (h : k < is.length),
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro k hk
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 28888 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : bsslAeadText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk

end ChachaPoly2Chacha

end
end

section
section
/-! # The RFC 8439 round on symbolic words

`symQR` is the quarter round built from `mkAdd`/`mkXor`/`mkRotr` (rotations written as the code
writes them, `ror` by 16, 20, 24, 25); `symInner` is `inner_block` on a list of 16 symbolic words.
`den_symInner`: its value is `innerBlock` of the values. Proved once, used by every kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32)

end

end ChachaPoly2Chacha

end
end

section
section
set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
/-! # Word loads and stores, `movk`, `movn` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldpw_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 4 = true)
    (hr2 : m.canRead (r n + off + 4#64) 4 = true) :
    execInstWithSvc svc (.ldp .W32 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (w32 (m.read32 (r n + off)))) b (w32 (m.read32 (r n + off + 4#64))))
        sp ps m v := by
  have e : ∀ x : BitVec 32, ((x.zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64 = w32 x := by
    intro x; rw [show (x.zeroExtend 64 : BitVec 64).truncate 32 = lo32 (w32 x) from rfl, lo32_w32]
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg, MemWidth.bytes, e]

end exec

end ChachaPoly2Chacha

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

namespace ChachaPoly2Fw

open Arm64 Arm64.Obj

/-- The `n` little-endian bytes of `v`. -/
def leBytes {w : Nat} (n : Nat) (v : BitVec w) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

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
    {F : SepProp} (hs : m ⊨ ChachaPolyBoringsslV2.bytesIn ro a bs ∗ F) : Readable m a bs := by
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

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

end ChachaPoly2Fw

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

namespace ChachaPoly2Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2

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

theorem reloc_range {pl : Placement} (hP : bsslAeadLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 28888 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = bsslAeadPlacedCode from text_code, code_length] at this
  exact this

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

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end ChachaPoly2Fw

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

namespace ChachaPoly2Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 VerifiedLibraries.Musl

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

/-- The entry address of a symbol of the block. -/
theorem fnAddr_entry {name : String} {off : Nat} (hsym : lookup name bsslAeadText.symbols = some off) :
    (fun pl => bsslAeadLib.fnAddr pl name) = fun pl => pl.base + BitVec.ofNat 64 off := by
  funext pl; exact fnAddr_of hsym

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

/-! ## Hooks -/

section
variable {env : LibEnv} {ex : String → Option (State → State)}

end

end ChachaPoly2Fw

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Fw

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

end ChachaPoly2Fw

end
end

section
section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open ChachaPoly2Fw (P)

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
end

section
section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open ChachaPoly2Fw (P lo hi pm revD trunc64_eq_lo ext8_eq)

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
  have _ := (@ChachaPoly2Fw.lo, @ChachaPoly2Fw.hi, @ChachaPoly2Fw.pm, @ChachaPoly2Fw.revD)
  have _ := @ChachaPoly2Fw.trunc64_eq_lo
  have _ := @ChachaPoly2Fw.ext8_eq
  have _ := @ChachaPoly2Fw.lo_append
  have _ := @ChachaPoly2Fw.hi_append
  have _ := @ChachaPoly2Fw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort

end
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open ChachaPoly2Fw (lo hi revD lo_append hi_append)

end ChachaPolyPort

end
end

section
section
/-! # Memory facts for the HChaCha20 proof: 8-byte cells, word reads, the output bytes -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem cell_write {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 8 ∗ F)
    (w : BitVec 64) : m.canWrite a 8 = true ∧ m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  have h' := sat_sep_mono h (memRegion_entails_bytes a 8 (by decide))
  rw [sepExists_sepConj] at h'
  obtain ⟨bs, hb⟩ := sat_sepExists.mp h'
  rw [sepConj_assoc] at hb
  obtain ⟨hl, hb⟩ := sat_pure_sep.mp hb
  have w1 := sat_write64' hb 0 (by omega) w
  have z0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [z0] at w1
  have e : splice bs 0 (unpack64 w) = unpack64 w := by
    simp [splice, List.drop_of_length_le (show bs.length ≤ 8 by omega)]
  rw [e, ← pointsTo64_eq_bytes] at w1
  exact w1

theorem pair_write {m : Memory} {a b : BitVec 64} {F : SepProp}
    (h : m ⊨ memRegion a 8 ∗ memRegion b 8 ∗ F) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      (m.write64 a x).write64 b y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  have c1 := cell_write h x
  have h' : m ⊨ memRegion b 8 ∗ memRegion a 8 ∗ F := Satisfies.of_eq h (by ac_rfl)
  have c2 := (cell_write h' y).1
  have c3 := cell_write (Satisfies.of_eq c1.2 (Q := memRegion b 8 ∗ (a ↦₆₄ x) ∗ F) (by ac_rfl)) y
  refine ⟨c1.1, ?_, Satisfies.of_eq c3.2 (by ac_rfl)⟩
  exact c2

theorem pair_read {m : Memory} {a b x y : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F) :
    m.read64 a = x ∧ m.canRead a 8 = true ∧ m.read64 b = y ∧ m.canRead b 8 = true := by
  have h1 := sat64_read h
  have h2 := sat64_read (Satisfies.of_eq h (Q := (b ↦₆₄ y) ∗ (a ↦₆₄ x) ∗ F) (by ac_rfl))
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩

theorem open48 (a : BitVec 64) : memRegion a 48 ⊢
    memRegion a 8 ∗ memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 8 ∗
      memRegion (a + 32#64) 8 ∗ memRegion (a + 40#64) 8 := by
  intro h hh
  have h1 := memRegion_split a 8 40 (by norm_num) h hh
  have h2 := sepConj_mono (Entails.refl _) (memRegion_split _ 8 32 (by norm_num)) h h1
  have h3 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (memRegion_split _ 8 24 (by norm_num))) h h2
  have h4 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono
    (Entails.refl _) (memRegion_split _ 8 16 (by norm_num)))) h h3
  have h5 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono
    (Entails.refl _) (sepConj_mono (Entails.refl _) (memRegion_split _ 8 8 (by norm_num))))) h h4
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5
  exact h5

theorem foldl_range_iterate {α : Type} (f : α → α) : ∀ (n : Nat) (x : α),
    (List.range n).foldl (fun st _ => f st) x = f^[n] x
  | 0, x => rfl
  | n + 1, x => by
    rw [List.range_succ, List.foldl_append, foldl_range_iterate f n x, Function.iterate_succ_apply']
    rfl

end ChachaPoly2Chacha

end
end

section
section
/-! # The HChaCha20 round loop (offsets 4068–4460): ten double rounds -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem toNat_ofNat5' (i : Nat) (h : i < 32) : (BitVec.ofNat 5 i).toNat = i := by
  simp [Nat.mod_eq_of_lt h]

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # More integer instruction lemmas (`ChaCha20_ctr32_nohw`): `mov w`, `lsr #32`, 64-bit `eor`,
`add` with a shifted register, `cbnz`, `ldrb`/`strb` with a register offset -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_movw (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (w32 (lo32 (r n)))) sp ps m v := by
  have e : ∀ a : BitVec 64, ((0#64 ||| (a.truncate 32).zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64 =
      w32 (lo32 a) := by
    intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : i < 32 <;> simp [BitVec.truncate_eq_setWidth, h]
  rw [← e]
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32, shiftVal,
    shift32, hd, hn]

end exec

end ChachaPoly2Chacha

end
end

section
section
/-! # Stack-pointer arithmetic, `add xd, sp, xk`, `neg`, `stp xzr, xzr` (`ChaCha20_ctr32_nohw`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_addsp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst]

theorem ex_subsp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp - imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub]

end exec

end ChachaPoly2Chacha

end
end

section
section
/-! # The round loop of `ChaCha20_ctr32_nohw` (offsets 21984–22372): ten double rounds -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # The ChaCha `.rodata` object (`sigma`) among the lent read-only data -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
/-! # One ChaCha20 block of `ChaCha20_ctr32_nohw` in registers (offsets 21912–22440)

The loop head unpacks the packed state `x22`–`x28`, `x30` (two words each) into sixteen W registers,
sets `x4 = 10`, `subs x2, x2, #64`, runs ten double rounds and adds the packed state back. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem fetchAt {pl : Placement} {ex : String → Option (State → State)} {m : Memory} {F : Nat}
    {is : List Instr}
    (hf : ∀ (k : Nat) (h : k < is.length),
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k])
    (k N : Nat) {i : Instr} (hk : is[k]? = some i) (hN : F + 4 * k = N) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 N) = some i := by
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp hk
  rw [← hN, ← pc_add, ← e]
  exact hf k h

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # `chacha20Encrypt` block by block -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem xorBytes_length (xs ks : List (BitVec 8)) : (xorBytes xs ks).length = min xs.length ks.length := by
  simp [xorBytes]

theorem serialize_length (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  induction st with
  | nil => simp [serialize]
  | cons a l ih => simp [serialize, List.flatMap_cons] at ih ⊢; omega

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround]

theorem iterate_innerBlock_length (n : Nat) (st : List (BitVec 32)) :
    (innerBlock^[n] st).length = st.length := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, innerBlock_length]

theorem block_length (key nonce : List (BitVec 8)) (c : BitVec 32) :
    (chacha20Block key c nonce).length = 64 := by
  unfold chacha20Block
  rw [serialize_length, List.length_zipWith, foldl_range_iterate, iterate_innerBlock_length]
  simp [initState, constants, leWords]

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The blocks of an input prefix. -/
theorem enc_take_succ (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (j : Nat)
    (hj : 64 * j < x.length) :
    chacha20Encrypt key ctr nonce (x.take (64 * (j + 1))) =
      chacha20Encrypt key ctr nonce (x.take (64 * j)) ++
        xorBytes ((x.drop (64 * j)).take 64) (chacha20Block key (ctr + BitVec.ofNat 32 j) nonce) := by
  unfold chacha20Encrypt
  have l1 : ((x.take (64 * (j + 1))).length + 63) / 64 = j + 1 := by
    simp only [List.length_take]; omega
  have l0 : ((x.take (64 * j)).length + 63) / 64 = j := by
    simp only [List.length_take]; omega
  rw [l1, l0, List.range_succ, List.flatMap_append]
  congr 1
  · apply flatMap_congr'
    intro k hk
    rw [List.mem_range] at hk
    congr 1
    rw [List.drop_take, List.drop_take, List.take_take, List.take_take]
    congr 1; omega
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    rw [List.drop_take, List.take_take]
    congr 1; omega

end ChachaPoly2Chacha

end
end

section
section
/-! # Bytes of the packed output words and of the input reads (`ChaCha20_ctr32_nohw`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- The bytes of a `read64` from readable memory. -/
theorem unpack64_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    unpack64 (m.read64 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 8 := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [unpack64_length] at h1
    rw [List.getElem_take, List.getElem_drop]
    rw [← read64_of h off hn j h1]
    interval_cases j <;> rfl

end ChachaPoly2Chacha

namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
/-! # A full 64-byte block of `ChaCha20_ctr32_nohw` (offsets 22440–22552)

`b.cc` not taken: the packed keystream words are XORed with eight input words and stored at `x0`;
`x0`, `x1` advance by 64, the counter in `x28` by one, and `b.hi` decides between the loop head and
the epilogue. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # The last partial block of `ChaCha20_ctr32_nohw` (offsets 22592–22700)

The keystream block goes to the 64-byte stack buffer, a byte loop XORs the `rem < 64` remaining
input bytes with it, and the buffer is zeroed. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # The input and output buffers of the ChaCha20 kernels (`IoBuf`, in place or separate) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem readable_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (k : Nat) :
    Readable m (a + BitVec.ofNat 64 k) (bs.drop k) := by
  intro j hj
  rw [add_add_ofNat]
  simp only [List.length_drop] at hj
  have := h (k + j) (by omega)
  simpa using this

/-- The buffers of a kernel call: the output region, a frame `G` (the separate input), and how the
input is read at any offset while the output is partly written. -/
theorem io_open (b : IoBuf) (hna : b.NoAlias) (hol : b.o.length = b.x.length) {m : Memory} {F0 : SepProp}
    (h : m ⊨ b.pre ∗ F0) :
    ∃ (ip : Bool) (G : SepProp),
      (m ⊨ (b.out ↦ₛ b.o) ∗ G ∗ F0) ∧ (ip = true → b.o = b.x) ∧
      (∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
        (m' ⊨ ((b.out + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = b.x.drop k) →
        Readable m' (b.inp + BitVec.ofNat 64 k) (b.x.drop k)) ∧
      (∀ (m' : Memory) (y : List (BitVec 8)) (F' : SepProp),
        (m' ⊨ (b.out ↦ₛ y) ∗ G ∗ F') → m' ⊨ b.post y ∗ F') := by
  unfold IoBuf.pre at h
  rw [sepConj_assoc] at h
  obtain ⟨hok, h⟩ := sat_pure_sep.mp h
  unfold IoBuf.Ok at hok
  unfold IoBuf.NoAlias at hna
  rcases hmode : b.mode with _ | ro | _
  · rw [hmode] at hok h
    obtain ⟨e, hl, ht⟩ := hok
    have hox : b.o = b.x := by
      rw [← ht, List.take_of_length_le (by omega)]
    refine ⟨true, emp, Satisfies.of_eq h (by rw [emp_sepConj]), fun _ => hox, ?_, ?_⟩
    · intro m' k y F' hm hy
      have r := readable_of_rw hm
      rw [e, ← hy rfl]; exact r
    · intro m' y F' hm
      simp only [IoBuf.post, hmode]
      exact Satisfies.of_eq hm (by rw [emp_sepConj])
  · rw [hmode] at h
    refine ⟨false, bytesIn ro b.inp b.x, Satisfies.of_eq h (by ac_rfl), fun h => absurd h (by decide), ?_, ?_⟩
    · intro m' k y F' hm _
      have r : Readable m' b.inp b.x := readable_of_bytesIn (ro := ro)
        (F := ((b.out + BitVec.ofNat 64 k) ↦ₛ y) ∗ F') (Satisfies.of_eq hm (by ac_rfl))
      exact readable_drop r k
    · intro m' y F' hm
      simp only [IoBuf.post, hmode]
      exact Satisfies.of_eq hm (by ac_rfl)
  · exact absurd hmode hna

end ChachaPoly2Chacha

end
end

section
section
/-! # The frame of `ChaCha20_ctr32_nohw` and its epilogue (offsets 22556–22584 and 22704–22732) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # The block loop of `ChaCha20_ctr32_nohw` (offset 21912 to the epilogues) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem enc_prefix_length (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) :
    ∀ j, 64 * j ≤ x.length → (chacha20Encrypt key ctr nonce (x.take (64 * j))).length = 64 * j
  | 0, _ => by simp [chacha20Encrypt]
  | j + 1, h => by
    rw [enc_take_succ key nonce ctr x j (by omega), List.length_append,
      enc_prefix_length key nonce ctr x j (by omega), xorBytes_length, block_length]
    simp; omega

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # The packed input state of `ChaCha20_ctr32_nohw` from the loaded words -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
/-! # `ChaCha20_ctr32_nohw` from the end of the prologue (offset 21912) to the return -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: the buffers cut at an offset, and `chacha20_encrypt` cut at a block -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-! ## `chacha20_encrypt` of a prefix of whole blocks and of the rest -/

theorem enc_split (key nonce : List (BitVec 8)) (c : BitVec 32) (x : List (BitVec 8)) (k : Nat)
    (hk : 64 * k ≤ x.length) :
    chacha20Encrypt key c nonce x = chacha20Encrypt key c nonce (x.take (64 * k)) ++
      chacha20Encrypt key (c + BitVec.ofNat 32 k) nonce (x.drop (64 * k)) := by
  unfold chacha20Encrypt
  have e1 : ((x.take (64 * k)).length + 63) / 64 = k := by simp; omega
  have e2 : ((x.drop (64 * k)).length + 63) / 64 = (x.length + 63) / 64 - k := by simp; omega
  have e3 : (x.length + 63) / 64 = k + ((x.length + 63) / 64 - k) := by omega
  have e4 : List.range ((x.length + 63) / 64) = List.range (k + ((x.length + 63) / 64 - k)) := by
    rw [← e3]
  rw [e1, e2, e4, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  · apply flatMap_congr'
    intro j hj
    rw [List.mem_range] at hj
    congr 1
    rw [List.drop_take, List.take_take]; congr 1; omega
  · apply flatMap_congr'
    intro j _
    rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 3; omega

/-! ## Byte runs, owned or read-only -/

theorem bytesIn_append (ro : Bool) (a : BitVec 64) (xs ys : List (BitVec 8)) :
    bytesIn ro a (xs ++ ys) = bytesIn ro a xs ∗ bytesIn ro (a + BitVec.ofNat 64 xs.length) ys := by
  cases ro
  · exact pointsToBytes_append a xs ys
  · exact pointsToBytesRO_append a xs ys

theorem bytesIn_split (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    bytesIn ro a bs = bytesIn ro a (bs.take n) ∗ bytesIn ro (a + BitVec.ofNat 64 n) (bs.drop n) := by
  have h := bytesIn_append ro a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-! ## The buffers cut at offset `k` -/

/-- The first `k` bytes of the input and of the output region. -/
def ioTake (b : IoBuf) (k : Nat) : IoBuf := ⟨b.mode, b.inp, b.out, b.base, b.x.take k, b.o.take k, b.buf, b.chk⟩

/-- The input and the output region from offset `k` on. -/
def ioDrop (b : IoBuf) (k : Nat) : IoBuf :=
  ⟨b.mode, b.inp + BitVec.ofNat 64 k, b.out + BitVec.ofNat 64 k, b.base, b.x.drop k, b.o.drop k, b.buf, b.chk⟩

theorem ioTake_ioTake (b : IoBuf) (j k : Nat) (h : j ≤ k) : ioTake (ioTake b k) j = ioTake b j := by
  simp only [ioTake, List.take_take, Nat.min_eq_left h]

theorem ioDrop_ioTake (b : IoBuf) (j k : Nat) :
    ioDrop (ioTake b (j + k)) j = ioTake (ioDrop b j) k := by
  simp only [ioDrop, ioTake, List.drop_take, Nat.add_sub_cancel_left]

theorem ioDrop_ioDrop (b : IoBuf) (j k : Nat) : ioDrop (ioDrop b j) k = ioDrop b (j + k) := by
  simp only [ioDrop, List.drop_drop, add_add_ofNat]

theorem ioTake_len (b : IoBuf) (k : Nat) (h : b.x.length ≤ k) (ho : b.o.length = b.x.length) :
    ioTake b k = b := by
  simp only [ioTake, List.take_of_length_le h, List.take_of_length_le (show b.o.length ≤ k by omega)]

/-- In place or separate, with the output region as long as the input. -/
def IoGood (b : IoBuf) : Prop := b.NoAlias ∧ b.o.length = b.x.length

theorem ioTake_good (b : IoBuf) (h : IoGood b) (k : Nat) : IoGood (ioTake b k) :=
  ⟨h.1, by simp [ioTake, h.2]⟩

theorem ioDrop_good (b : IoBuf) (h : IoGood b) (k : Nat) : IoGood (ioDrop b k) :=
  ⟨h.1, by simp only [ioDrop, List.length_drop, h.2]⟩

theorem io_pre_split (b : IoBuf) (h : IoGood b) (k : Nat) (hk : k ≤ b.x.length) :
    b.pre ⊢ (ioTake b k).pre ∗ (ioDrop b k).pre := by
  obtain ⟨hna, hol⟩ := h
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := b
  unfold IoBuf.NoAlias at hna
  simp only at hna hol hk
  intro hh hp
  cases mode with
  | inPlace =>
    simp only [IoBuf.pre, IoBuf.Ok, ioTake, ioDrop] at hp ⊢
    have hp' := (pure_sepConj_holds.mp hp).2
    obtain ⟨hio, -, hox⟩ := (pure_sepConj_holds.mp hp).1
    have hox' : o = x := by rw [← hox, List.take_of_length_le (by omega)]
    subst hox' hio
    rw [pointsToBytes_split _ _ k (by omega)] at hp'
    exact sepConj_mono (fun h' hh' => pure_sepConj_holds.mpr
        ⟨⟨rfl, le_refl _, List.take_of_length_le (by simp)⟩, hh'⟩)
      (fun h' hh' => pure_sepConj_holds.mpr ⟨⟨rfl, le_refl _, List.take_of_length_le (by simp)⟩, hh'⟩) hh hp'
  | separate ro =>
    simp only [IoBuf.pre, IoBuf.Ok, ioTake, ioDrop] at hp ⊢
    obtain ⟨-, hp⟩ := pure_sepConj_holds.mp hp
    rw [bytesIn_split ro inp x k hk, pointsToBytes_split out o k (by omega)] at hp
    have e : ((bytesIn ro inp (x.take k) ∗ bytesIn ro (inp + BitVec.ofNat 64 k) (x.drop k)) ∗
          ((out ↦ₛ o.take k) ∗ ((out + BitVec.ofNat 64 k) ↦ₛ o.drop k))) =
        ((bytesIn ro inp (x.take k) ∗ (out ↦ₛ o.take k)) ∗
          (bytesIn ro (inp + BitVec.ofNat 64 k) (x.drop k) ∗ ((out + BitVec.ofNat 64 k) ↦ₛ o.drop k))) := by
      ac_rfl
    rw [e] at hp
    exact sepConj_mono (fun h' hh' => pure_sepConj_holds.mpr ⟨trivial, hh'⟩)
      (fun h' hh' => pure_sepConj_holds.mpr ⟨trivial, hh'⟩) hh hp
  | overlap => exact absurd rfl hna

theorem io_post_merge (b : IoBuf) (h : IoGood b) (k : Nat) (hk : k ≤ b.x.length)
    (y1 y2 : List (BitVec 8)) (h1 : y1.length = k) :
    (ioTake b k).post y1 ∗ (ioDrop b k).post y2 ⊢ b.post (y1 ++ y2) := by
  obtain ⟨hna, hol⟩ := h
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := b
  unfold IoBuf.NoAlias at hna
  simp only at hna hol hk
  cases mode with
  | inPlace =>
    simp only [IoBuf.post, ioTake, ioDrop]
    rw [pointsToBytes_append, h1]; exact Entails.refl _
  | separate ro =>
    simp only [IoBuf.post, ioTake, ioDrop]
    rw [bytesIn_split ro inp x k hk, pointsToBytes_append, h1]
    intro hh hp
    exact (by ac_rfl : (bytesIn ro inp (List.take k x) ∗ (out ↦ₛ y1)) ∗
      bytesIn ro (inp + BitVec.ofNat 64 k) (List.drop k x) ∗ ((out + BitVec.ofNat 64 k) ↦ₛ y2) =
      (bytesIn ro inp (List.take k x) ∗ bytesIn ro (inp + BitVec.ofNat 64 k) (List.drop k x)) ∗
        (out ↦ₛ y1) ∗ ((out + BitVec.ofNat 64 k) ↦ₛ y2)) ▸ hp
  | overlap => exact absurd rfl hna

/-- The pre of an empty remainder gives nothing. -/
theorem io_pre_nil (b : IoBuf) (h : IoGood b) (hx : b.x = []) : b.pre ⊢ (ioTake b 0).post [] := by
  obtain ⟨hna, hol⟩ := h
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := b
  unfold IoBuf.NoAlias at hna
  simp only at hna hol hx
  subst hx
  have ho : o = [] := List.eq_nil_of_length_eq_zero (by simpa using hol)
  subst ho
  intro hh hp
  cases mode with
  | inPlace =>
    simp only [IoBuf.pre, IoBuf.post, ioTake, List.take_nil] at hp ⊢
    exact (pure_sepConj_holds.mp hp).2
  | separate ro =>
    simp only [IoBuf.pre, IoBuf.post, ioTake, List.take_nil] at hp ⊢
    exact (pure_sepConj_holds.mp hp).2
  | overlap => exact absurd rfl hna

end ChachaPoly2Chacha

end
end

section
section
/-! # The code of `CRYPTO_chacha_20` (text offsets 4496 to 4792), cut around its four relocated `bl` -/

set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

def w_c20A : List (BitVec 32) := [
  0xd101c3ff#32,
  0xf9400088#32,
  0xb9400889#32,
  0xf240047f#32,
  0xa9037bfd#32,
  0x9100c3fd#32,
  0xa90557f6#32,
  0xaa0203f6#32,
  0xaa0103f5#32,
  0xa9064ff4#32,
  0xaa0303f3#32,
  0xaa0003f4#32,
  0xa9045ff8#32,
  0xb81f03a5#32,
  0xf81f43a8#32,
  0xb81fc3a9#32,
  0x54000180#32,
  0x29402668#32,
  0xf940066a#32,
  0x290027e8#32,
  0xb9401268#32,
  0xf8414269#32,
  0xf90007ea#32,
  0xb90013e8#32,
  0xb9401e68#32,
  0x910003f3#32,
  0xf80143e9#32,
  0xb9001fe8#32,
  0xb4000516#32,
  0x2a0503e8#32,
  0xd2c00809#32,
  0xd10043a4#32,
  0xcb081928#32,
  0xaa1403e0#32,
  0xaa1503e1#32,
  0xaa1303e3#32,
  0xeb16011f#32,
  0x9a963117#32,
  0xaa1703e2#32,
  0xf10302ff#32,
  0x54000062#32]

theorem sl_c20A : Slice 4496 w_c20A := by unfold Slice w_c20A; decide +kernel

def i_c20A : List Instr := [
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.sp) (Arm64.Reg.sp) 0x070#12 false,
  Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x0000000000000000#64),
  Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x0000000000000008#64),
  Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.ANDS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) 0x0000000000000003#64,
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x030#12 false,
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64),
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000060#64),
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64),
  Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x1d#5) 0xfffffffffffffff0#64),
  Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x1d#5) 0xfffffffffffffff4#64),
  Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x1d#5) 0xfffffffffffffffc#64),
  Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000030#64,
  Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000000#64),
  Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000008#64),
  Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000000#64),
  Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000010#64),
  Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x13#5) 0x0000000000000014#64),
  Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000008#64),
  Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
  Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000001c#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.sp) 0x000#12 false,
  Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.sp) 0x0000000000000014#64),
  Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x000000000000001c#64),
  Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x16#5) 0x00000000000000a0#64,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x09#5) 0x0040#16 32,
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x1d#5) 0x010#12 false,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 6,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x16#5) (Arm64.CondCode.CC),
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x17#5) 0x0c0#12 false,
  Arm64.Instr.bCond (Arm64.CondCode.CS) 0x000000000000000c#64]

theorem d_c20A : w_c20A.map decode = i_c20A.map some := by decide +kernel

theorem r_c20A : (bsslAeadText.relocs.all fun r => decide (r.off < 4496 ∨ 4496 + 4 * w_c20A.length ≤ r.off)) = true := by decide +kernel

def w_c20B : List (BitVec 32) := [
  0x14000002#32]

theorem sl_c20B : Slice 4664 w_c20B := by unfold Slice w_c20B; decide +kernel

def i_c20B : List Instr := [
  Arm64.Instr.b 0x0000000000000008#64]

theorem d_c20B : w_c20B.map decode = i_c20B.map some := by decide +kernel

theorem r_c20B : (bsslAeadText.relocs.all fun r => decide (r.off < 4664 ∨ 4664 + 4 * w_c20B.length ≤ r.off)) = true := by decide +kernel

def w_c20C : List (BitVec 32) := [
  0xeb1702d8#32,
  0xb81f03bf#32,
  0x540002c0#32,
  0x8b1702b5#32,
  0x8b170294#32,
  0xd2c00817#32,
  0x14000007#32]

theorem sl_c20C : Slice 4672 w_c20C := by unfold Slice w_c20C; decide +kernel

def i_c20C : List Instr := [
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.xzr) (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x1d#5) 0xfffffffffffffff0#64),
  Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000058#64,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x17#5) 0x0040#16 32,
  Arm64.Instr.b 0x000000000000001c#64]

theorem d_c20C : w_c20C.map decode = i_c20C.map some := by decide +kernel

theorem r_c20C : (bsslAeadText.relocs.all fun r => decide (r.off < 4672 ∨ 4672 + 4 * w_c20C.length ≤ r.off)) = true := by decide +kernel

def w_c20D : List (BitVec 32) := [
  0xeb160318#32,
  0x8b1602b5#32,
  0x8b160294#32,
  0xb81f03bf#32,
  0x54000180#32,
  0xeb17031f#32,
  0xd10043a4#32,
  0xaa1403e0#32,
  0x9a973316#32,
  0xaa1503e1#32,
  0xaa1303e3#32,
  0xaa1603e2#32,
  0xf103031f#32,
  0x54fffe43#32]

theorem sl_c20D : Slice 4704 w_c20D := by unfold Slice w_c20D; decide +kernel

def i_c20D : List Instr := [
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.xzr) (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x1d#5) 0xfffffffffffffff0#64),
  Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000030#64,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x1d#5) 0x010#12 false,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x17#5) (Arm64.CondCode.CC),
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x18#5) 0x0c0#12 false,
  Arm64.Instr.bCond (Arm64.CondCode.CC) 0xffffffffffffffc8#64]

theorem d_c20D : w_c20D.map decode = i_c20D.map some := by decide +kernel

theorem r_c20D : (bsslAeadText.relocs.all fun r => decide (r.off < 4704 ∨ 4704 + 4 * w_c20D.length ≤ r.off)) = true := by decide +kernel

def w_c20E : List (BitVec 32) := [
  0x17fffff1#32,
  0xa9464ff4#32,
  0xa94557f6#32,
  0xa9445ff8#32,
  0xa9437bfd#32,
  0x9101c3ff#32,
  0xd65f03c0#32]

theorem sl_c20E : Slice 4764 w_c20E := by unfold Slice w_c20E; decide +kernel

def i_c20E : List Instr := [
  Arm64.Instr.b 0xffffffffffffffc4#64,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000060#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.sp) (Arm64.Reg.sp) 0x070#12 false,
  Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)]

theorem d_c20E : w_c20E.map decode = i_c20E.map some := by decide +kernel

theorem r_c20E : (bsslAeadText.relocs.all fun r => decide (r.off < 4764 ∨ 4764 + 4 * w_c20E.length ≤ r.off)) = true := by decide +kernel

end ChachaPoly2Chacha

end
end

section
section
set_option autoImplicit false
namespace ChachaPoly2Chacha.Frozen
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

end ChachaPoly2Chacha.Frozen

end
end

section
section
/-! # A key read inside the data buffers (second edition: `ChachaG.keyIn`)

When the key lies inside the buffers, its bytes are those of the entry memory; any later memory that
still holds the buffers' entry contents holds the key too. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem kreadBytes_length (m : Memory) : ∀ (n : Nat) (a : BitVec 64), (m.readBytes a n).length = n
  | 0, _ => rfl
  | n + 1, a => by simp [Memory.readBytes, kreadBytes_length m n]

theorem kreadBytes_getElem (m : Memory) : ∀ (n : Nat) (a : BitVec 64) (i : Nat) (hi : i < n),
    (m.readBytes a n)[i]'(by rw [kreadBytes_length]; exact hi) = m.read8 (a + BitVec.ofNat 64 i)
  | n + 1, a, 0, _ => by simp [Memory.readBytes]
  | n + 1, a, i + 1, hi => by
    simp only [Memory.readBytes, List.getElem_cons_succ]
    rw [kreadBytes_getElem m n (a + 1#64) i (by omega), add_add_ofNat, Nat.add_comm 1 i]

theorem koff_eq (out b : BitVec 64) : out + BitVec.ofNat 64 (b - out).toNat = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  have := out.isLt; have := b.isLt
  rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  omega

/-- Bytes read inside regions that are readable with the same contents in the entry memory and in
`m` are readable in `m`. -/
theorem readable_of_inside {s0 : State} {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    {rs : List (BitVec 64 × Nat)} (h : ReadInside s0 a bs rs)
    (hr : ∀ r ∈ rs, ∃ c : List (BitVec 8), c.length = r.2 ∧ Readable s0.mem r.1 c ∧ Readable m r.1 c) :
    Readable m a bs := by
  intro j hj
  obtain ⟨r, hr', hin⟩ := h.2 j hj
  obtain ⟨c, hc, h1, h2⟩ := hr r hr'
  unfold InRegion at hin
  rw [← hc] at hin
  obtain ⟨e2, p2, l2⟩ := h2 _ hin
  have e1 := (h1 _ hin).1
  rw [koff_eq] at e1 e2 p2 l2
  have e0 := kreadBytes_getElem s0.mem bs.length a j hj
  simp only [h.1] at e0
  exact ⟨by rw [e2, ← e1, ← e0], p2, l2⟩

theorem keyPre_split {m : Memory} {g : ChachaG} {s0 : State} {a : BitVec 64} {F : SepProp}
    (h : m ⊨ g.keyPre s0 a ∗ F) :
    (g.keyIn = true → ReadInside s0 a g.key g.keyRegions) ∧ (m ⊨ g.keyPost a ∗ F) := by
  unfold ChachaG.keyPre ChachaG.keyPost at *
  cases hk : g.keyIn
  · simp only [hk, Bool.false_eq_true, if_false, argPre, argPost] at h ⊢
    exact ⟨fun h => absurd h (by decide), h⟩
  · simp only [hk, if_true, argPre, argPost] at h ⊢
    obtain ⟨hri, hF⟩ := sat_pure_sep.mp h
    exact ⟨fun _ => hri, Satisfies.of_eq hF (by rw [emp_sepConj])⟩

theorem keyRegions_eq (g : ChachaG) (h : g.ctr.toNat + (g.io.x.length + 63) / 64 ≤ 2 ^ 32) :
    g.keyRegions = g.bufRegions := by
  unfold ChachaG.keyRegions; rw [if_pos h]

/-! ## The key resource of a ChaCha20 call -/

/-- The key's own resource: nothing when it lies inside the buffers (`kin`), its bytes otherwise. -/
def kRes (kin roK : Bool) (Kp : BitVec 64) (key : List (BitVec 8)) : SepProp :=
  if kin then emp else bytesIn roK Kp key

theorem kRes_false (roK : Bool) (Kp : BitVec 64) (key : List (BitVec 8)) :
    kRes false roK Kp key = bytesIn roK Kp key := rfl

theorem keyPost_eq (io : IoBuf) (roK roC : Bool) (key : List (BitVec 8)) (c : BitVec 32)
    (nonce : List (BitVec 8)) (kin nin : Bool) (Kp : BitVec 64) :
    ChachaG.keyPost ⟨io, roK, roC, key, c, nonce, kin, nin⟩ Kp = kRes kin roK Kp key := by
  cases kin <;> rfl

theorem keyPre_of_kRes {m : Memory} {s : State} {io : IoBuf} {roK roC : Bool} {key : List (BitVec 8)}
    {c : BitVec 32} {nonce : List (BitVec 8)} {kin nin : Bool} {Kp : BitVec 64} {F : SepProp}
    (hri : kin = true → ReadInside s Kp key (ChachaG.keyRegions ⟨io, roK, roC, key, c, nonce, kin, nin⟩))
    (h : m ⊨ kRes kin roK Kp key ∗ F) :
    m ⊨ ChachaG.keyPre ⟨io, roK, roC, key, c, nonce, kin, nin⟩ s Kp ∗ F := by
  unfold ChachaG.keyPre
  cases kin
  · exact h
  · simp only [if_true, argPre]
    exact sat_pure_sep.mpr ⟨hri rfl, by unfold kRes at h; simpa [emp_sepConj] using h⟩

/-- Bytes readable in `s.mem`, each inside one of `rs`, are read inside `rs`. -/
theorem readInside_of_readable {s : State} {a : BitVec 64} {bs : List (BitVec 8)}
    {rs : List (BitVec 64 × Nat)} (hr : Readable s.mem a bs)
    (hin : ∀ i, i < bs.length → ∃ r ∈ rs, InRegion r.1 r.2 (a + BitVec.ofNat 64 i)) :
    ReadInside s a bs rs := by
  refine ⟨?_, hin⟩
  apply List.ext_getElem (by rw [kreadBytes_length])
  intro i h1 h2
  rw [kreadBytes_getElem s.mem bs.length a i h2]
  exact (hr i h2).1

/-- The buffers of an in-place or separate `IoBuf` are readable. -/
theorem io_readable {io : IoBuf} (hna : io.NoAlias) (hol : io.o.length = io.x.length) {m : Memory}
    {F : SepProp} (h : m ⊨ io.pre ∗ F) : Readable m io.inp io.x ∧ Readable m io.out io.o := by
  obtain ⟨ip, G, hmo, hip, hrd, -⟩ := io_open io hna hol h
  refine ⟨?_, readable_of_rw hmo⟩
  have h0 := hrd m 0 io.o F (by simpa using hmo) (fun h => by simpa using hip h)
  simpa using h0

theorem keyRegions_sub (g : ChachaG) : ∀ r ∈ g.keyRegions, r ∈ g.bufRegions := by
  intro r hr
  unfold ChachaG.keyRegions at hr
  split at hr
  · exact hr
  · split at hr
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      subst hr; simp [ChachaG.bufRegions]
    · simp at hr

/-- A key read inside `g`'s key regions at the entry, read again in a memory that still holds the
buffers' entry contents. -/
theorem key_readable {s0 : State} {g : ChachaG} {Kp : BitVec 64} {m : Memory} {F0 F : SepProp}
    (hna : g.io.NoAlias) (hol : g.io.o.length = g.io.x.length)
    (hri : ReadInside s0 Kp g.key g.keyRegions) (h0 : s0.mem ⊨ g.io.pre ∗ F0) (h : m ⊨ g.io.pre ∗ F) :
    Readable m Kp g.key := by
  obtain ⟨a0, b0⟩ := io_readable hna hol h0
  obtain ⟨a1, b1⟩ := io_readable hna hol h
  refine readable_of_inside hri fun r hr => ?_
  have hr' := keyRegions_sub g r hr
  simp only [ChachaG.bufRegions, List.mem_cons, List.mem_nil_iff, or_false] at hr'
  rcases hr' with rfl | rfl
  · exact ⟨g.io.x, rfl, a0, a1⟩
  · exact ⟨g.io.o, rfl, b0, b1⟩

/-- The same for an argument read inside the buffers (the nonce). -/
theorem arg_readable {s0 : State} {io : IoBuf} {a : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    {F0 F : SepProp} (hna : io.NoAlias) (hol : io.o.length = io.x.length)
    (hri : ReadInside s0 a bs [(io.inp, io.x.length), (io.out, io.o.length)]) (h0 : s0.mem ⊨ io.pre ∗ F0)
    (h : m ⊨ io.pre ∗ F) : Readable m a bs := by
  obtain ⟨a0, b0⟩ := io_readable hna hol h0
  obtain ⟨a1, b1⟩ := io_readable hna hol h
  refine readable_of_inside hri fun r hr => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨io.x, rfl, a0, a1⟩
  · exact ⟨io.o, rfl, b0, b1⟩

theorem argPre_split {m : Memory} {nin roC : Bool} {s0 : State} {rs : List (BitVec 64 × Nat)}
    {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ argPre (if nin then .inside else .own roC) s0 rs a bs ∗ F) :
    (nin = true → ReadInside s0 a bs rs) ∧ (m ⊨ argPost (if nin then .inside else .own roC) a bs ∗ F) := by
  cases nin
  · simp only [Bool.false_eq_true, if_false, argPre, argPost] at h ⊢
    exact ⟨fun h => absurd h (by decide), h⟩
  · simp only [if_true, argPre, argPost] at h ⊢
    obtain ⟨hri, hF⟩ := sat_pure_sep.mp h
    exact ⟨fun _ => hri, Satisfies.of_eq hF (by rw [emp_sepConj])⟩

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: a call of `ChaCha20_ctr32_nohw` or `ChaCha20_ctr32_neon` through its
published contract -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-! ## The judgment of this mission -/

/-- `EntryOk` with this mission's `EnvOk`. -/
def EntryOkT {α : Type} (cpu : V2.Cpu) (env : AeadNoLeaksBoringssl.LibEnv) (ex : String → Option (State → State))
    (entry : BitVec 64) (spec : Spec α) (x : α) (R : SepProp) (s0 : State) : Prop :=
  AeadNoLeaksBoringssl.EnvOk cpu env ex ∧ s0.pc = entry ∧ s0.status = .Running ∧
    (s0.mem ⊨ spec.pre x s0 ∗ Lent env.pl ∗ R) ∧ (s0.sp &&& 0b1111#64) = 0#64 ∧
    (P env.pl ex).CodeLoaded s0.mem

theorem codeOkAll_ofT {α : Type} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → AeadNoLeaksBoringssl.LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : AeadNoLeaksBoringssl.LibEnv) (ex : String → Option (State → State)) (x : α)
      (R : SepProp) (s0 : State), EntryOkT cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    AeadNoLeaksBoringssl.codeOkAll entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨sf, hst, ho⟩ := Reach.mono (h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq hpre (by simp only [withData, Lent, sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩) fun _ hd => outcome_of_done hd
  exact ⟨sf, hst, ho⟩

theorem internalOkAll_ofT {α : Type} {name : String} {spec : V2.Cpu → AeadNoLeaksBoringssl.LibEnv → Spec α}
    (off : Nat) (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : AeadNoLeaksBoringssl.codeOkAll (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    AeadNoLeaksBoringssl.internalOkAll name spec :=
  ⟨hmem, by rw [show (fun pl => lib.fnAddr pl name) = _ from fnAddr_entry hsym]; exact h⟩

/-- A call through a `codeOkAll` judgment of this mission. -/
theorem call_codeOkAllT {α : Type} {cpu : V2.Cpu} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → AeadNoLeaksBoringssl.LibEnv → Spec α} (x : α)
    (hI : AeadNoLeaksBoringssl.codeOkAll entry spec) {env : AeadNoLeaksBoringssl.LibEnv}
    {ex : String → Option (State → State)} (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex)
    (hpan : ∀ x s s', (spec cpu env).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu env).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec cpu env).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P env.pl ex) (mkS sb tgt r sp ps m v) sf →
      (P env.pl ex).CodeLoaded sf.mem)
    (hpre : m ⊨ ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry (withData env.pl (spec cpu env)) x hOk hpan hexit hoom F
    hrun hal hCL hpres (by simpa only [withData, Lent] using hpre)
    fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [withData, Lent, sepConj_assoc]))

end ChachaPoly2Chacha

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- The relocation of a `bl sym` at `off` (as in `ChachaPolyXGlue.Code`, same mission). -/
def blChk (off : Nat) (sym : String) : Bool :=
  match bsslAeadText.relocAt? off with
  | some r => (r.kind == .call26) && (r.sym == sym) && (r.addend == 0) &&
      (bsslAeadText.b2bNext? r).isNone && !(bsslAeadText.weakRefs.contains r.sym)
  | none => false

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- `bl sym` at `off`, for a function `sym` of the block at offset `o` (as in `ChachaPolyXGlue.Code`). -/
theorem bl_fn (hP : bsslAeadLib.Placeable pl) {off o : Nat} {sym : String}
    (hc : blChk off sym = true) (hsym : lookup sym bsslAeadText.symbols = some o)
    (hw : bsslAeadText.wordAt off = 0x94000000#32)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 o)
      (upd r 30#5 (pl.base + BitVec.ofNat 64 off + 4#64)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hc
    obtain ⟨⟨⟨⟨k, es⟩, ea⟩, hb⟩, hnw⟩ := hc
    have f := fetch_bl hP hCL h1 k hb hnw hw
    refine Reach.step hrun f (ex_bl _) ?_
    rw [target_symbol es ea hsym,
      show pl.base + BitVec.ofNat 64 off + (pl.base + BitVec.ofNat 64 o -
        (pl.base + BitVec.ofNat 64 off)) = pl.base + BitVec.ofNat 64 o by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    exact h
  · cases hc
end

theorem frame_eq (s : State) (n : Nat) : frame s n = memRegion (s.sp - BitVec.ofNat 64 n) n := rfl

/-- At a `bl` of a ChaCha20 kernel `name` (offset `o`, frame `F`): the call runs its contract on the
buffers `b`, the key at `Kp`, the counter block at `Cp` holding `c` and the nonce. -/
theorem ctr_call {name : String} {o F : Nat}
    (hI : AeadNoLeaksBoringssl.internalOkAll name (fun _ _ => (ctr32Spec F 1).keepsTrace))
    (hsym : lookup name bsslAeadText.symbols = some o) {off : Nat} (hc : blChk off name = true)
    (hw : bsslAeadText.wordAt off = 0x94000000#32)
    {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)} (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (b : IoBuf) (hb : IoGood b) (hpos : 0 < b.x.length) (roK roC : Bool)
    (key nonce : List (BitVec 8)) (c : BitVec 32) (hkl : key.length = 32) (hnl : nonce.length = 12)
    (hc32 : c.toNat + (b.x.length + 63) / 64 ≤ 2 ^ 32)
    (Kp Cp : BitVec 64) (h0 : r 0#5 = b.out) (h1 : r 1#5 = b.inp) (h2 : (r 2#5).toNat = b.x.length)
    (h3 : r 3#5 = Kp) (h4 : r 4#5 = Cp) (W : SepProp) (kin : Bool)
    (hki : kin = true → ∀ s : State, s.mem = m → ReadInside s Kp key [(b.inp, b.x.length), (b.out, b.o.length)])
    (hm : m ⊨ b.pre ∗ kRes kin roK Kp key ∗ bytesIn roC Cp (leN 4 c.toNat ++ nonce) ∗
      memRegion (sp - BitVec.ofNat 64 F) F ∗ Lent env.pl ∗ W)
    (hcont : ∀ sf : State, Ret (P env.pl ex) (upd r 30#5 (env.pl.base + BitVec.ofNat 64 off + 4#64)) sp v sf → sf.trace = sb.trace →
      (sf.mem ⊨ b.post (chacha20Encrypt key c nonce b.x) ∗ kRes kin roK Kp key ∗
        bytesIn roC Cp (leN 4 c.toNat ++ nonce) ∗ memRegion (sp - BitVec.ofNat 64 F) F ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  refine bl_fn hP hc hsym hw hrun hCL ?_
  have n0 : (0#5 : BitVec 5) ≠ 31#5 := by decide
  have n1 : (1#5 : BitVec 5) ≠ 31#5 := by decide
  have n2 : (2#5 : BitVec 5) ≠ 31#5 := by decide
  have n3 : (3#5 : BitVec 5) ≠ 31#5 := by decide
  have n4 : (4#5 : BitVec 5) ≠ 31#5 := by decide
  refine call_codeOkAllT (spec := fun _ _ => (ctr32Spec F 1).keepsTrace) (⟨b, roK, roC, key, c, nonce, kin, false⟩ : ChachaG) hI.2 hE
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fnAddr_of hsym).symm W hrun hal hCL
    (fun sf hs => Frozen.steps_cl hs _ hCL) ?_ ?_
  · simp only [Spec.keepsTrace, ctr32Spec, frame_eq, mkS_sp, mkS_readGpr, n0, n1, n2, n3, n4, if_false]
    simp (disch := decide) only [upd_ne]
    rw [h0, h1, h3, h4, sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨hb.1, hkl, hnl, hb.2, h2, hpos, hpos, hc32, rfl, rfl⟩, ?_⟩
    have hk := keyPre_of_kRes (s := mkS sb (env.pl.base + BitVec.ofNat 64 o)
        (upd r 30#5 (env.pl.base + BitVec.ofNat 64 off + 4#64)) sp ps m v) (io := b) (roC := roC) (c := c)
        (nonce := nonce) (nin := false)
        (fun hk => by rw [keyRegions_eq _ hc32]; exact hki hk _ rfl)
        (Satisfies.of_eq hm (Q := kRes kin roK Kp key ∗ (b.pre ∗ bytesIn roC Cp (leN 4 c.toNat ++ nonce) ∗
          memRegion (sp - BitVec.ofNat 64 F) F ∗ Lent env.pl ∗ W)) (by ac_rfl))
    exact Satisfies.of_eq hk (by ac_rfl)
  · intro sf hR hs
    simp only [Spec.keepsTrace, ctr32Spec, frame_eq, mkS_sp, mkS_readGpr, n3, n4, if_false] at hs
    rw [sepConj_assoc, sat_pure_sep] at hs
    obtain ⟨htt, hs⟩ := hs
    refine hcont sf hR htt ?_
    simp (disch := decide) only [upd_ne] at hs
    rw [h3, h4, keyPost_eq] at hs
    exact Satisfies.of_eq hs (by ac_rfl)

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: one call on the chunk `[t, t + todo)` of the buffers -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem enc_short (key nonce : List (BitVec 8)) (c : BitVec 32) (x : List (BitVec 8)) (h : x.length < 64) :
    (chacha20Encrypt key c nonce x).length = x.length := by
  unfold chacha20Encrypt
  rcases Nat.eq_zero_or_pos x.length with h0 | h0
  · rw [h0]; simp
  · rw [show (x.length + 63) / 64 = 1 by omega]
    simp [xorBytes_length, block_length]; omega

theorem enc_length (key nonce : List (BitVec 8)) (c : BitVec 32) (x : List (BitVec 8)) :
    (chacha20Encrypt key c nonce x).length = x.length := by
  rw [enc_split key nonce c x (x.length / 64) (by omega), List.length_append,
    enc_prefix_length key nonce c x _ (by omega), enc_short _ _ _ _ (by simp; omega)]
  simp; omega

/-- A 32-bit store of zero over four owned bytes (as `ChachaPolyXGlue.Sep.sat_write32_zero`). -/
theorem sat_write32_zero {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs.length = 4) :
    m.canWrite a 4 = true ∧ (m.write32 a 0#32 ⊨ (a ↦ₛ zeros 4) ∗ F) := by
  refine ⟨canWrite_of fun i hi => (sat_bytes_read hs i (by omega)).2.1, ?_⟩
  have s0 := sat_bytes_write hs 0 (by omega) 0#8
  have s1 := sat_bytes_write s0 1 (by simp; omega) 0#8
  have s2 := sat_bytes_write s1 2 (by simp; omega) 0#8
  have s3 := sat_bytes_write s2 3 (by simp; omega) 0#8
  have hz : (((bs.set 0 0#8).set 1 0#8).set 2 0#8).set 3 0#8 = zeros 4 := by
    match bs, hl with
    | [_, _, _, _], _ => rfl
  rw [hz] at s3
  have em : m.write32 a 0#32 =
      (((m.write8 (a + 0#64) 0#8).write8 (a + 1#64) 0#8).write8 (a + 2#64) 0#8).write8
        (a + 3#64) 0#8 := rfl
  rw [em]; exact s3

theorem leN4_zero : leN 4 (0#32 : BitVec 32).toNat = zeros 4 := by decide

theorem sub_split (sp : BitVec 64) (F : Nat) (hF : F ≤ 288) :
    sp - BitVec.ofNat 64 288 + BitVec.ofNat 64 (288 - F) = sp - BitVec.ofNat 64 F := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_add]
  omega

/-- The state of the buffers after `t` bytes: the first `t` output bytes hold the ciphertext of the
first `t` input bytes, and the rest is untouched. -/
def IoAt (io : IoBuf) (key nonce : List (BitVec 8)) (ctr : BitVec 32) (t : Nat) : SepProp :=
  (ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗ (ioDrop io t).pre

/-- A call of a kernel (`name`, frame `F ≤ 288`) on `todo` bytes from offset `t`, the counter `c`
being that of block `t / 64`. -/
theorem chunk_call {name : String} {o F : Nat}
    (hI : AeadNoLeaksBoringssl.internalOkAll name (fun _ _ => (ctr32Spec F 1).keepsTrace))
    (hsym : lookup name bsslAeadText.symbols = some o) {off : Nat} (hc : blChk off name = true)
    (hw : bsslAeadText.wordAt off = 0x94000000#32) (hF : F ≤ 288)
    {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)} (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (io : IoBuf) (hio : IoGood io) (roK : Bool) (key nonce : List (BitVec 8)) (ctr c : BitVec 32)
    (hkl : key.length = 32) (hnl : nonce.length = 12) (t todo : Nat) (ht : t + todo ≤ io.x.length)
    (hpos : 0 < todo) (ht64 : t % 64 = 0) (hcb : c = ctr + BitVec.ofNat 32 (t / 64))
    (hc32 : c.toNat + (todo + 63) / 64 ≤ 2 ^ 32)
    (Kp Cp : BitVec 64) (h0 : r 0#5 = io.out + BitVec.ofNat 64 t)
    (h1 : r 1#5 = io.inp + BitVec.ofNat 64 t) (h2 : (r 2#5).toNat = todo)
    (h3 : r 3#5 = Kp) (h4 : r 4#5 = Cp) (W : SepProp) (kin : Bool)
    (hki : kin = true → ∀ s : State, s.mem = m → ReadInside s Kp key
      [(io.inp + BitVec.ofNat 64 t, todo), (io.out + BitVec.ofNat 64 t, todo)])
    (hm : m ⊨ IoAt io key nonce ctr t ∗ kRes kin roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗
      memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W)
    (hcont : ∀ sf : State, Ret (P env.pl ex) (upd r 30#5 (env.pl.base + BitVec.ofNat 64 off + 4#64)) sp v sf → sf.trace = sb.trace →
      (sf.mem ⊨ IoAt io key nonce ctr (t + todo) ∗ kRes kin roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hdg := ioDrop_good io hio t
  have hlt : todo ≤ (ioDrop io t).x.length := by simp [ioDrop]; omega
  -- the chunk's buffers
  have hb := ioTake_good (ioDrop io t) hdg todo
  have hbx : (ioTake (ioDrop io t) todo).x.length = todo := by simp [ioTake, ioDrop]; omega
  unfold IoAt at hm
  have hm1 := sat_sep_mono (Satisfies.of_eq hm (Q := (ioDrop io t).pre ∗
    ((ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗ kRes kin roK Kp key ∗
      (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗ memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W))
    (by ac_rfl)) (io_pre_split (ioDrop io t) hdg todo hlt)
  have hfs := memRegion_split (sp - BitVec.ofNat 64 288) (288 - F) F (by omega)
  rw [show 288 - F + F = 288 by omega, sub_split sp F hF] at hfs
  have hm2 := sat_sep_mono (Satisfies.of_eq hm1 (Q := memRegion (sp - BitVec.ofNat 64 288) 288 ∗
    ((ioTake (ioDrop io t) todo).pre ∗ (ioDrop (ioDrop io t) todo).pre ∗
      (ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗ kRes kin roK Kp key ∗
      (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗ Lent env.pl ∗ W)) (by ac_rfl)) hfs
  have bf : bytesIn false Cp (leN 4 c.toNat ++ nonce) = (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) := rfl
  refine ctr_call hI hsym hc hw hE hrun hal hCL (ioTake (ioDrop io t) todo) hb (by omega) roK false key nonce c
    hkl hnl (by rw [hbx]; exact hc32) Kp Cp (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2, hbx]) h3 h4
    (memRegion (sp - BitVec.ofNat 64 288) (288 - F) ∗ (ioDrop (ioDrop io t) todo).pre ∗
      (ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗ W) kin
    (fun hk s hs => by
      have hol' : (ioTake (ioDrop io t) todo).o.length = todo := by
        simp only [ioTake, ioDrop, List.length_take, List.length_drop]; have := hio.2; omega
      rw [hbx, hol']; exact hki hk s hs)
    (Satisfies.of_eq hm2 (by rw [bf]; ac_rfl)) fun sf hR htt hs => ?_
  refine hcont sf hR htt ?_
  -- merge the chunk's output into the prefix
  have hx : (ioTake (ioDrop io t) todo).x = (io.x.drop t).take todo := rfl
  have hE1 : (chacha20Encrypt key ctr nonce (io.x.take t)).length = t := by
    rw [enc_length]; simp; omega
  have hmerge := io_post_merge (ioTake io (t + todo)) (ioTake_good io hio _) t (by simp [ioTake]; omega)
    _ (chacha20Encrypt key c nonce ((io.x.drop t).take todo)) hE1
  rw [ioTake_ioTake io t (t + todo) (by omega), ioDrop_ioTake] at hmerge
  have henc : chacha20Encrypt key ctr nonce (io.x.take t) ++ chacha20Encrypt key c nonce ((io.x.drop t).take todo) =
      chacha20Encrypt key ctr nonce (io.x.take (t + todo)) := by
    rw [enc_split key nonce ctr (io.x.take (t + todo)) (t / 64) (by simp; omega),
      show 64 * (t / 64) = t by omega, List.take_take, Nat.min_eq_left (by omega), ← hcb, List.drop_take,
      Nat.add_sub_cancel_left]
  rw [henc] at hmerge
  have hs2 := sat_sep_mono (Satisfies.of_eq hs (Q := ((ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗
      (ioTake (ioDrop io t) todo).post (chacha20Encrypt key c nonce ((io.x.drop t).take todo))) ∗
      ((ioDrop (ioDrop io t) todo).pre ∗ kRes kin roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗
        (memRegion (sp - BitVec.ofNat 64 288) (288 - F) ∗ memRegion (sp - BitVec.ofNat 64 F) F) ∗
        Lent env.pl ∗ W))
    (by rw [hx, bf]; ac_rfl)) hmerge
  have hm3 := sat_sep_mono (Satisfies.of_eq hs2 (Q := (memRegion (sp - BitVec.ofNat 64 288) (288 - F) ∗
      memRegion (sp - BitVec.ofNat 64 F) F) ∗ ((ioTake io (t + todo)).post
        (chacha20Encrypt key ctr nonce (io.x.take (t + todo))) ∗ (ioDrop (ioDrop io t) todo).pre ∗
        kRes kin roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗ Lent env.pl ∗ W)) (by ac_rfl))
    (memRegion_merge (sp - BitVec.ofNat 64 288) (sp - BitVec.ofNat 64 F) (288 - F) F
      (sub_split sp F hF).symm (by omega) (by omega))
  rw [show 288 - F + F = 288 by omega, ioDrop_ioDrop] at hm3
  unfold IoAt
  exact Satisfies.of_eq hm3 (by ac_rfl)

/-- `chunk_call` with the key on its own (the chunk loop). -/
theorem chunk_call_own {name : String} {o F : Nat}
    (hI : AeadNoLeaksBoringssl.internalOkAll name (fun _ _ => (ctr32Spec F 1).keepsTrace))
    (hsym : lookup name bsslAeadText.symbols = some o) {off : Nat} (hc : blChk off name = true)
    (hw : bsslAeadText.wordAt off = 0x94000000#32) (hF : F ≤ 288)
    {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)} (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (io : IoBuf) (hio : IoGood io) (roK : Bool) (key nonce : List (BitVec 8)) (ctr c : BitVec 32)
    (hkl : key.length = 32) (hnl : nonce.length = 12) (t todo : Nat) (ht : t + todo ≤ io.x.length)
    (hpos : 0 < todo) (ht64 : t % 64 = 0) (hcb : c = ctr + BitVec.ofNat 32 (t / 64))
    (hc32 : c.toNat + (todo + 63) / 64 ≤ 2 ^ 32)
    (Kp Cp : BitVec 64) (h0 : r 0#5 = io.out + BitVec.ofNat 64 t)
    (h1 : r 1#5 = io.inp + BitVec.ofNat 64 t) (h2 : (r 2#5).toNat = todo)
    (h3 : r 3#5 = Kp) (h4 : r 4#5 = Cp) (W : SepProp)
    (hm : m ⊨ IoAt io key nonce ctr t ∗ bytesIn roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗
      memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W)
    (hcont : ∀ sf : State, Ret (P env.pl ex) (upd r 30#5 (env.pl.base + BitVec.ofNat 64 off + 4#64)) sp v sf → sf.trace = sb.trace →
      (sf.mem ⊨ IoAt io key nonce ctr (t + todo) ∗ bytesIn roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 off) r sp ps m v) Q :=
  chunk_call hI hsym hc hw hF hE hrun hal hCL io hio roK key nonce ctr c hkl hnl t todo ht hpos ht64 hcb hc32
    Kp Cp h0 h1 h2 h3 h4 W false (fun h => absurd h (by decide)) (by rw [kRes_false]; exact hm)
    (fun sf hR htt hs => hcont sf hR htt (by rw [kRes_false] at hs; exact hs))

end ChachaPoly2Chacha

end
end

section
section
/-! # The instructions of `CRYPTO_chacha_20` that the other kernels do not use -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_subs_reg (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub, hd, hn, hk]

theorem ex_sub_lsl (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (s : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL s)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - shift64 (r k) .LSL s)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_sub, hd, hn, hk]

theorem ex_movz64_32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 32) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64) <<< 32)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_ands_imm_xzr (n : BitVec 5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ANDS .xzr (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp { n := (r n &&& mask).msb, z := (r n &&& mask) == 0#64, c := false, v := false } m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hn]

theorem ex_ldr32_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (w32 (m.read32 (r n + off)))) sp ps m v := by
  have e : ∀ x : BitVec 32, ((x.zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64 = w32 x := by
    intro x; rw [show (x.zeroExtend 64 : BitVec 64).truncate 32 = lo32 (w32 x) from rfl, lo32_w32]
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg, MemWidth.bytes, e]

theorem ex_ldr64_un (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.UnscaledOffset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_str32_un (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.UnscaledOffset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) (lo32 (r t))) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg, MemWidth.bytes]

theorem ex_str32_un_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.UnscaledOffset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg, MemWidth.bytes]

theorem ex_str64_un (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr t) (.UnscaledOffset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_str32_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (sp + off) (lo32 (r t))) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ht,
    Memory.writeSized, AddrMode.baseReg, MemWidth.bytes]

theorem ex_str64_un_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr t) (.UnscaledOffset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ht,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stpw_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 4 = true)
    (hw2 : m.canWrite (sp + off + 4#64) 4 = true) :
    execInstWithSvc svc (.stp .W32 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write32 (sp + off) (lo32 (r a))).write32 (sp + off + 4#64) (lo32 (r b))) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg, MemWidth.bytes]
end exec

/-! ## Flags -/

theorem cc_reg (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, c_eq]
  by_cases h : x.toNat < y.toNat <;> simp [h] <;> omega

theorem eq_reg (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, res_eq]

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: the chunk loop (text offsets 4700–4768)

From the loop head at 4724 with `rem > 0` bytes left after `t`, the counter of block `t / 64` being
`0`: one call on `min(rem, 2^38)` bytes, then either the epilogue (at 4768) or the loop head again. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem fp16 (A : BitVec 64) : A + 0xfffffffffffffff0#64 = A - 16#64 := by
  rw [BitVec.sub_eq_add_neg, show -(16#64 : BitVec 64) = 0xfffffffffffffff0#64 from by decide]

theorem imm16 : (0x010#12 : BitVec 12).zeroExtend 64 = 16#64 := by decide

theorem cap_eq : ((0x0040#16 : BitVec 16).zeroExtend 64) <<< 32 = BitVec.ofNat 64 (2 ^ 38) := by decide

theorem sub_ofNat64 (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  rw [show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ofNat64_inj (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem ofNat32_wrap (a : Nat) : BitVec.ofNat 32 (a + 2 ^ 32) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.add_mod_right]

/-- The counter word set to zero (`str wzr, [x29, #-16]`). -/
theorem cell_zero {m : Memory} {Cp : BitVec 64} {c : BitVec 32} {nonce : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗ F) :
    m.canWrite Cp 4 = true ∧ m.write32 Cp 0#32 ⊨ (Cp ↦ₛ (leN 4 (0#32 : BitVec 32).toNat ++ nonce)) ∗ F := by
  have hl : (leN 4 c.toNat).length = 4 := by simp [leN]
  rw [pointsToBytes_append, hl, sepConj_assoc] at h
  obtain ⟨hw, h2⟩ := sat_write32_zero h hl
  refine ⟨hw, ?_⟩
  rw [pointsToBytes_append, leN4_zero, sepConj_assoc, show (zeros 4).length = 4 from rfl]
  exact h2

theorem sel_cap (rem : Nat) (hr : rem < 2 ^ 64) :
    (if ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 rem) (~~~(BitVec.ofNat 64 (2 ^ 38))) true).2 = true
      then BitVec.ofNat 64 rem else BitVec.ofNat 64 (2 ^ 38)) = BitVec.ofNat 64 (min rem (2 ^ 38)) := by
  rw [cc_reg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt (by norm_num : 2 ^ 38 < 2 ^ 64)]
  by_cases h : rem < 2 ^ 38
  · rw [decide_eq_true h, if_pos rfl, Nat.min_eq_left h.le]
  · rw [decide_eq_false h, if_neg (by simp), Nat.min_eq_right (by omega)]

section
variable {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)}

set_option maxHeartbeats 8000000 in
/-- The chunk loop, from the loop head at 4724. -/
theorem c20_loop {oN oV : Nat} {sT : State}
    (hN : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_nohw" (fun _ _ => (ctr32Spec 160 1).keepsTrace))
    (hsN : lookup "ChaCha20_ctr32_nohw" bsslAeadText.symbols = some oN)
    (hV : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_neon" (fun _ _ => (ctr32Spec 288 1).keepsTrace))
    (hsV : lookup "ChaCha20_ctr32_neon" bsslAeadText.symbols = some oV)
    (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex) (io : IoBuf) (hio : IoGood io) (hlen : io.x.length < 2 ^ 64)
    (roK : Bool) (key nonce : List (BitVec 8)) (ctr : BitVec 32) (hkl : key.length = 32)
    (hnl : nonce.length = 12) (Kp A sp : BitVec 64) (hal : sp &&& 0b1111#64 = 0#64)
    (g : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (W : SepProp) {Q : State → Prop}
    (K : ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
      (cb : List (BitVec 8)), sb.status = .Running → sb.trace = sT.trace → (P env.pl ex).CodeLoaded m → r 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64) →
      cb.length = 16 →
      (m ⊨ IoAt io key nonce ctr io.x.length ∗ bytesIn roK Kp key ∗ ((A - 16#64) ↦ₛ cb) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 4768) r sp ps m v) Q) :
    ∀ (rem t : Nat) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128),
      sb.status = .Running → sb.trace = sT.trace → (P env.pl ex).CodeLoaded m → t + rem = io.x.length → 0 < rem → t % 64 = 0 →
      ctr + BitVec.ofNat 32 (t / 64) = 0#32 →
      r 24#5 = BitVec.ofNat 64 rem → r 23#5 = BitVec.ofNat 64 (2 ^ 38) →
      r 20#5 = io.out + BitVec.ofNat 64 t → r 21#5 = io.inp + BitVec.ofNat 64 t → r 19#5 = Kp →
      r 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64) →
      (m ⊨ IoAt io key nonce ctr t ∗ bytesIn roK Kp key ∗
        ((A - 16#64) ↦ₛ (leN 4 (0#32 : BitVec 32).toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 4724) r sp ps m v) Q := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih => ?_
  intro t sb r ps m v hrun hTr hCL htr hpos ht64 hct h24 h23 h20 h21 h19 h29 hg hv hm
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  have hcpu : CpuHas cbits cpu := cpuHas_of hE.1
  have hr64 : rem < 2 ^ 64 := by omega
  have hrt : t < 2 ^ 64 := by omega
  -- the chunk length
  have htd : 0 < min rem (2 ^ 38) := by omega
  -- after the call (at 4704)
  have tail : ∀ (sb' : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128),
      sb'.status = .Running → sb'.trace = sT.trace → (P env.pl ex).CodeLoaded m' →
      r' 24#5 = BitVec.ofNat 64 rem → r' 22#5 = BitVec.ofNat 64 (min rem (2 ^ 38)) →
      r' 23#5 = BitVec.ofNat 64 (2 ^ 38) →
      r' 20#5 = io.out + BitVec.ofNat 64 t → r' 21#5 = io.inp + BitVec.ofNat 64 t → r' 19#5 = Kp →
      r' 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r' k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v' k).truncate 64 = (v0 k).truncate 64) →
      (m' ⊨ IoAt io key nonce ctr (t + min rem (2 ^ 38)) ∗ bytesIn roK Kp key ∗
        ((A - 16#64) ↦ₛ (leN 4 (0#32 : BitVec 32).toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb' (env.pl.base + BitVec.ofNat 64 4704) r' sp ps' m' v') Q := by
    intro sb' r' ps' m' v' hrun' hTr' hCL' a24 a22 a23 a20 a21 a19 a29 ag av hm'
    have fD := fetch_block hP sl_c20D d_c20D (by decide) (by decide) r_c20D hCL'
    -- 4704: subs x24, x24, x22
    refine Reach.mk hrun' (fetchAt fD 0 4704 rfl rfl) ?_
    rw [ex_subs_reg 24#5 24#5 22#5 (by decide) (by decide) (by decide), pc4]
    -- 4708: add x21, x21, x22; 4712: add x20, x20, x22
    refine Reach.mk hrun' (fetchAt fD 1 4708 rfl rfl) ?_
    rw [ex_add_shift0 21#5 21#5 22#5 (by decide) (by decide) (by decide), pc4]
    refine Reach.mk hrun' (fetchAt fD 2 4712 rfl rfl) ?_
    rw [ex_add_shift0 20#5 20#5 22#5 (by decide) (by decide) (by decide), pc4]
    simp (disch := decide) only [upd_ne, upd_same]
    rw [a24, a22, a21, a20]
    -- 4716: str wzr, [x29, #-16]
    obtain ⟨cw, hm3⟩ := cell_zero (Satisfies.of_eq hm' (Q := ((A - 16#64) ↦ₛ
      (leN 4 (0#32 : BitVec 32).toNat ++ nonce)) ∗ (IoAt io key nonce ctr (t + min rem (2 ^ 38)) ∗
        bytesIn roK Kp key ∗ memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W)) (by ac_rfl))
    refine Reach.mkC hrun' hCL' (fetchAt fD 3 4716 rfl rfl) fun hCL3 => ?_
    rw [ex_str32_un_xzr 29#5 (by decide) _
      (by simp (disch := decide) only [upd_ne]; rw [a29, fp16]; exact cw)] at hCL3 ⊢
    rw [pc4]
    simp (disch := decide) only [upd_ne, upd_same, mkS_mem] at hCL3 ⊢
    rw [a29, fp16] at hCL3 ⊢
    -- 4720: b.eq 4768
    have fD3 := fetch_block hP sl_c20D d_c20D (by decide) (by decide) r_c20D hCL3
    refine Reach.mk hrun' (fetchAt fD3 4 4720 rfl rfl) ?_
    rw [ex_bcond, eq_reg]
    by_cases heq : rem = min rem (2 ^ 38)
    · rw [if_pos (decide_eq_true (congrArg (BitVec.ofNat 64) heq)),
        show env.pl.base + BitVec.ofNat 64 4720 + 0x0000000000000030#64 = env.pl.base + BitVec.ofNat 64 4768 by
          rw [BitVec.add_assoc]; rfl]
      rw [show t + min rem (2 ^ 38) = io.x.length by omega] at hm3
      refine K sb' _ _ _ v' (leN 4 (0#32 : BitVec 32).toNat ++ nonce) hrun' hTr' hCL3 ?_ ?_ av (by simp [leN, hnl]) (Satisfies.of_eq hm3 (by ac_rfl))
      · simp (disch := decide) only [upd_ne]; exact a29
      · intro k h1 h2
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact ag k h1 h2
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact fun h => heq ((ofNat64_inj _ _ hr64 (by omega)).mp h)),
        pc4]
      have hcap : min rem (2 ^ 38) = 2 ^ 38 := by omega
      rw [hcap] at hm3 ⊢
      refine ih (rem - 2 ^ 38) (by omega) (t + 2 ^ 38) sb' _ _ _ v' hrun' hTr' hCL3 (by omega) (by omega)
        (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ av (Satisfies.of_eq hm3 (by ac_rfl))
      · rw [show (t + 2 ^ 38) / 64 = t / 64 + 2 ^ 32 by omega, ofNat32_wrap, hct]
      · simp (disch := decide) only [upd_ne, upd_same]
        exact sub_ofNat64 _ _ (by omega) hr64
      · simp (disch := decide) only [upd_ne]; exact a23
      · simp (disch := decide) only [upd_ne, upd_same]; rw [add_add_ofNat]
      · simp (disch := decide) only [upd_ne, upd_same]; rw [add_add_ofNat]
      · simp (disch := decide) only [upd_ne]; exact a19
      · simp (disch := decide) only [upd_ne]; exact a29
      · intro k h1 h2
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact ag k h1 h2
  -- the loop head
  have fD := fetch_block hP sl_c20D d_c20D (by decide) (by decide) r_c20D hCL
  -- 4724: cmp x24, x23; sub x4, x29, #16; mov x0, x20; csel x22, x24, x23, cc
  refine Reach.mk hrun (fetchAt fD 5 4724 rfl rfl) ?_
  rw [ex_cmp_reg 24#5 23#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 6 4728 rfl rfl) ?_
  rw [ex_sub_imm 4#5 29#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 7 4732 rfl rfl) ?_
  rw [ex_mov 0#5 20#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 8 4736 rfl rfl) ?_
  rw [ex_csel .CC 22#5 24#5 23#5 (by decide) (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h24, h23, sel_cap rem hr64]
  -- mov x1, x21; mov x3, x19; mov x2, x22; cmp x24, #192; b.cc 4700
  refine Reach.mk hrun (fetchAt fD 9 4740 rfl rfl) ?_
  rw [ex_mov 1#5 21#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 10 4744 rfl rfl) ?_
  rw [ex_mov 3#5 19#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 11 4748 rfl rfl) ?_
  rw [ex_mov 2#5 22#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 12 4752 rfl rfl) ?_
  rw [ex_cmp_imm 24#5 (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 13 4756 rfl rfl) ?_
  rw [ex_bcond]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h29, h20, h21, h19, imm16]
  have hct' : (0#32 : BitVec 32) = ctr + BitVec.ofNat 32 (t / 64) := hct.symm
  have hc32 : (0#32 : BitVec 32).toNat + (min rem (2 ^ 38) + 63) / 64 ≤ 2 ^ 32 := by
    simp only [BitVec.toNat_zero]; omega
  have hrem2 : (BitVec.ofNat 64 (min rem (2 ^ 38))).toNat = min rem (2 ^ 38) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split
  · -- 4700: bl ChaCha20_ctr32_nohw
    rw [show env.pl.base + BitVec.ofNat 64 4756 + 0xffffffffffffffc8#64 = env.pl.base + BitVec.ofNat 64 4700 by
      rw [BitVec.add_assoc]; rfl]
    refine chunk_call_own hN hsN (off := 4700) (by decide +kernel) (by decide +kernel) (by norm_num) hE hrun hal hCL
      io hio roK key nonce ctr 0#32 hkl hnl t (min rem (2 ^ 38)) (by omega) htd ht64 hct' hc32 Kp (A - 16#64)
      ?_ ?_ ?_ ?_ ?_ W hm fun sf hR htt hs => ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · exact hrem2
    · refine Reach.congr (mkS_self sf) ?_
      rw [hR.pc, upd_same, pc4, hR.sp]
      have k24 := hR.kept 24#5 (by decide) (by decide)
      have k22 := hR.kept 22#5 (by decide) (by decide)
      have k23 := hR.kept 23#5 (by decide) (by decide)
      have k20 := hR.kept 20#5 (by decide) (by decide)
      have k21 := hR.kept 21#5 (by decide) (by decide)
      have k19 := hR.kept 19#5 (by decide) (by decide)
      have k29 := hR.kept 29#5 (by decide) (by decide)
      simp (disch := decide) only [upd_ne, upd_same] at k24 k22 k23 k20 k21 k19 k29
      refine tail sf _ _ _ _ hR.running (htt.trans hTr) hR.code (by rw [k24, h24]) k22 (by rw [k23, h23]) (by rw [k20, h20])
        (by rw [k21, h21]) (by rw [k19, h19]) (by rw [k29, h29]) ?_ ?_ hs
      · intro k h1 h2
        rw [hR.kept k (by omega) (by omega)]
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact hg k h1 h2
      · intro k h1 h2
        rw [hR.vkept k h1 h2]; exact hv k h1 h2
  · -- 4760: bl ChaCha20_ctr32_neon
    rw [pc4]
    refine chunk_call_own hV hsV (off := 4760) (by decide +kernel) (by decide +kernel) (by norm_num) hE hrun hal hCL
      io hio roK key nonce ctr 0#32 hkl hnl t (min rem (2 ^ 38)) (by omega) htd ht64 hct' hc32 Kp (A - 16#64)
      ?_ ?_ ?_ ?_ ?_ W hm fun sf hR htt hs => ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · exact hrem2
    · refine Reach.congr (mkS_self sf) ?_
      rw [hR.pc, upd_same, pc4, hR.sp]
      -- 4764: b 4704
      have fE := fetch_block hP sl_c20E d_c20E (by decide) (by decide) r_c20E hR.code
      refine Reach.mk hR.running (fetchAt fE 0 4764 rfl rfl) ?_
      rw [ex_b, show env.pl.base + BitVec.ofNat 64 4764 + 0xffffffffffffffc4#64 = env.pl.base + BitVec.ofNat 64 4704 by
        rw [BitVec.add_assoc]; rfl]
      have k24 := hR.kept 24#5 (by decide) (by decide)
      have k22 := hR.kept 22#5 (by decide) (by decide)
      have k23 := hR.kept 23#5 (by decide) (by decide)
      have k20 := hR.kept 20#5 (by decide) (by decide)
      have k21 := hR.kept 21#5 (by decide) (by decide)
      have k19 := hR.kept 19#5 (by decide) (by decide)
      have k29 := hR.kept 29#5 (by decide) (by decide)
      simp (disch := decide) only [upd_ne, upd_same] at k24 k22 k23 k20 k21 k19 k29
      refine tail sf _ _ _ _ hR.running (htt.trans hTr) hR.code (by rw [k24, h24]) k22 (by rw [k23, h23]) (by rw [k20, h20])
        (by rw [k21, h21]) (by rw [k19, h19]) (by rw [k29, h29]) ?_ ?_ hs
      · intro k h1 h2
        rw [hR.kept k (by omega) (by omega)]
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact hg k h1 h2
      · intro k h1 h2
        rw [hR.vkept k h1 h2]; exact hv k h1 h2

end

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: an empty input, and the first chunk (text offsets 4608–4696)

The first call encrypts `min(n, 64 · (2^32 − ctr))` bytes, up to the end of the 32-bit counter;
the counter word is then zero and the loop at 4724 takes the rest. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem w32_toNat (c : BitVec 32) : (w32 c).toNat = c.toNat := by
  have := c.isLt; simp [w32]; omega

theorem cap_sub (c : BitVec 32) :
    BitVec.ofNat 64 (2 ^ 38) - shift64 (w32 c) .LSL 6 = BitVec.ofNat 64 (2 ^ 38 - 64 * c.toNat) := by
  have hc := c.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [shift64, BitVec.toNat_shiftLeft, w32_toNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  norm_num
  omega

theorem sel_min (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = true
      then BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (min a b) := by
  rw [cc_reg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · rw [decide_eq_true h, if_pos rfl, Nat.min_eq_left h.le]
  · rw [decide_eq_false h, if_neg (by simp), Nat.min_eq_right (by omega)]

theorem ctr_wrap (c : BitVec 32) : c + BitVec.ofNat 32 ((2 ^ 38 - 64 * c.toNat) / 64) = 0#32 := by
  have hc := c.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2 ^ 38 - 64 * c.toNat) / 64 = 2 ^ 32 - c.toNat by omega]
  simp only [BitVec.toNat_zero]
  by_cases h0 : c.toNat = 0
  · rw [h0]; norm_num
  · rw [Nat.mod_eq_of_lt (show 2 ^ 32 - c.toNat < 2 ^ 32 by omega), show c.toNat + (2 ^ 32 - c.toNat) = 2 ^ 32 by omega]
    norm_num

section
variable {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)}

set_option maxHeartbeats 8000000 in
/-- From the `cbz` at 4608 to the epilogue at 4768. -/
theorem c20_first {oN oV : Nat} {sT : State}
    (hN : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_nohw" (fun _ _ => (ctr32Spec 160 1).keepsTrace))
    (hsN : lookup "ChaCha20_ctr32_nohw" bsslAeadText.symbols = some oN)
    (hV : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_neon" (fun _ _ => (ctr32Spec 288 1).keepsTrace))
    (hsV : lookup "ChaCha20_ctr32_neon" bsslAeadText.symbols = some oV)
    (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex) (io : IoBuf) (hio : IoGood io) (hlen : io.x.length < 2 ^ 64)
    (roK kin : Bool) (key nonce : List (BitVec 8)) (ctr : BitVec 32) (hkl : key.length = 32)
    (hnl : nonce.length = 12) (Kp A sp : BitVec 64) (hal : sp &&& 0b1111#64 = 0#64)
    (g : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (W : SepProp) {Q : State → Prop}
    (K : ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
      (cb : List (BitVec 8)), sb.status = .Running → sb.trace = sT.trace → (P env.pl ex).CodeLoaded m → r 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64) →
      cb.length = 16 →
      (m ⊨ IoAt io key nonce ctr io.x.length ∗ kRes kin roK Kp key ∗ ((A - 16#64) ↦ₛ cb) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 4768) r sp ps m v) Q)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hrun : sb.status = .Running) (hTr : sb.trace = sT.trace) (hCL : (P env.pl ex).CodeLoaded m)
    (h22 : r 22#5 = BitVec.ofNat 64 io.x.length) (h5 : lo32 (r 5#5) = ctr)
    (h20 : r 20#5 = io.out) (h21 : r 21#5 = io.inp) (h19 : r 19#5 = Kp) (h29 : r 29#5 = A)
    (hg : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = g k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64)
    (hkw : kin = true → io.x.length ≤ 2 ^ 38 - 64 * ctr.toNat)
    (hki : kin = true → ∀ s : State, s.mem = m → ReadInside s Kp key [(io.inp, io.x.length), (io.out, io.x.length)])
    (hm : m ⊨ IoAt io key nonce ctr 0 ∗ kRes kin roK Kp key ∗ ((A - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 4608) r sp ps m v) Q := by
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  have hcpu : CpuHas cbits cpu := cpuHas_of hE.1
  have hc := ctr.isLt
  have hcl : (leN 4 ctr.toNat ++ nonce).length = 16 := by simp [leN, hnl]
  have fA := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL
  -- 4608: cbz x22, 4768
  refine Reach.mk hrun (fetchAt fA 28 4608 rfl rfl) ?_
  rw [ex_cbz 22#5 (by decide), h22]
  by_cases hz : io.x.length = 0
  · rw [if_pos (by rw [hz]), show env.pl.base + BitVec.ofNat 64 4608 + 0x00000000000000a0#64 =
      env.pl.base + BitVec.ofNat 64 4768 by rw [BitVec.add_assoc]; rfl]
    rw [show (0 : Nat) = io.x.length by omega] at hm
    exact K sb r ps m v _ hrun hTr hCL h29 hg hv hcl hm
  rw [if_neg (fun h => hz ((ofNat64_inj _ _ hlen (by norm_num)).mp h)), pc4]
  -- the first chunk's length
  have hcapc : 2 ^ 38 - 64 * ctr.toNat < 2 ^ 64 := by omega
  have htd : 0 < min io.x.length (2 ^ 38 - 64 * ctr.toNat) := by omega
  -- 4612: mov w8, w5; movz x9, #0x40, lsl 32; sub x4, x29, #16; sub x8, x9, x8, lsl 6
  refine Reach.mk hrun (fetchAt fA 29 4612 rfl rfl) ?_
  rw [ex_movw 8#5 5#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 30 4616 rfl rfl) ?_
  rw [ex_movz64_32 9#5 (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 31 4620 rfl rfl) ?_
  rw [ex_sub_imm 4#5 29#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 32 4624 rfl rfl) ?_
  rw [ex_sub_lsl 8#5 9#5 8#5 (by decide) (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h5, cap_eq, cap_sub]
  -- mov x0, x20; mov x1, x21; mov x3, x19; cmp x8, x22; csel x23, x8, x22, cc; mov x2, x23
  refine Reach.mk hrun (fetchAt fA 33 4628 rfl rfl) ?_
  rw [ex_mov 0#5 20#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 34 4632 rfl rfl) ?_
  rw [ex_mov 1#5 21#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 35 4636 rfl rfl) ?_
  rw [ex_mov 3#5 19#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 36 4640 rfl rfl) ?_
  rw [ex_cmp_reg 8#5 22#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 37 4644 rfl rfl) ?_
  rw [ex_csel .CC 23#5 8#5 22#5 (by decide) (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h22, sel_min _ _ hcapc hlen, Nat.min_comm]
  refine Reach.mk hrun (fetchAt fA 38 4648 rfl rfl) ?_
  rw [ex_mov 2#5 23#5 (by decide) (by decide), pc4]
  -- cmp x23, #192; b.cs 4668
  refine Reach.mk hrun (fetchAt fA 39 4652 rfl rfl) ?_
  rw [ex_cmp_imm 23#5 (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 40 4656 rfl rfl) ?_
  rw [ex_bcond]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h29, h20, h21, h19, imm16]
  generalize htd' : min io.x.length (2 ^ 38 - 64 * ctr.toNat) = todo at htd ⊢
  have hcb : ctr = ctr + BitVec.ofNat 32 (0 / 64) := by simp
  have hc32 : ctr.toNat + (todo + 63) / 64 ≤ 2 ^ 32 := by omega
  have hrem2 : (BitVec.ofNat 64 todo).toNat = todo := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- after the call, at 4672
  have tail : ∀ (sb' : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128),
      sb'.status = .Running → sb'.trace = sT.trace → (P env.pl ex).CodeLoaded m' →
      r' 22#5 = BitVec.ofNat 64 io.x.length → r' 23#5 = BitVec.ofNat 64 todo →
      r' 20#5 = io.out → r' 21#5 = io.inp → r' 19#5 = Kp → r' 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r' k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v' k).truncate 64 = (v0 k).truncate 64) →
      (m' ⊨ IoAt io key nonce ctr (0 + todo) ∗ kRes kin roK Kp key ∗
        ((A - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb' (env.pl.base + BitVec.ofNat 64 4672) r' sp ps' m' v') Q := by
    intro sb' r' ps' m' v' hrun' hTr' hCL' a22 a23 a20 a21 a19 a29 ag av hm'
    have fC := fetch_block hP sl_c20C d_c20C (by decide) (by decide) r_c20C hCL'
    -- 4672: subs x24, x22, x23
    refine Reach.mk hrun' (fetchAt fC 0 4672 rfl rfl) ?_
    rw [ex_subs_reg 24#5 22#5 23#5 (by decide) (by decide) (by decide), pc4]
    rw [a22, a23]
    -- 4676: str wzr, [x29, #-16]
    obtain ⟨cw, hm3⟩ := cell_zero (Satisfies.of_eq hm' (Q := ((A - 16#64) ↦ₛ
      (leN 4 ctr.toNat ++ nonce)) ∗ (IoAt io key nonce ctr (0 + todo) ∗
        kRes kin roK Kp key ∗ memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W)) (by ac_rfl))
    refine Reach.mkC hrun' hCL' (fetchAt fC 1 4676 rfl rfl) fun hCL3 => ?_
    rw [ex_str32_un_xzr 29#5 (by decide) _
      (by simp (disch := decide) only [upd_ne]; rw [a29, fp16]; exact cw)] at hCL3 ⊢
    rw [pc4]
    simp (disch := decide) only [upd_ne, mkS_mem] at hCL3 ⊢
    rw [a29, fp16] at hCL3 ⊢
    have fC3 := fetch_block hP sl_c20C d_c20C (by decide) (by decide) r_c20C hCL3
    -- 4680: b.eq 4768
    refine Reach.mk hrun' (fetchAt fC3 2 4680 rfl rfl) ?_
    rw [ex_bcond, eq_reg]
    rw [Nat.zero_add] at hm3
    by_cases heq : io.x.length = todo
    · rw [if_pos (decide_eq_true (congrArg (BitVec.ofNat 64) heq)),
        show env.pl.base + BitVec.ofNat 64 4680 + 0x0000000000000058#64 = env.pl.base + BitVec.ofNat 64 4768 by
          rw [BitVec.add_assoc]; rfl]
      rw [← heq] at hm3
      refine K sb' _ _ _ v' (leN 4 (0#32 : BitVec 32).toNat ++ nonce) hrun' hTr' hCL3 ?_ ?_ av (by simp [leN, hnl])
        (Satisfies.of_eq hm3 (by ac_rfl))
      · simp (disch := decide) only [upd_ne]; exact a29
      · intro k h1 h2
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact ag k h1 h2
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact fun h => heq ((ofNat64_inj _ _ hlen (by omega)).mp h)),
        pc4]
      have hcap : todo = 2 ^ 38 - 64 * ctr.toNat := by omega
      -- add x21, x21, x23; add x20, x20, x23; movz x23, #0x40, lsl 32; b 4724
      refine Reach.mk hrun' (fetchAt fC3 3 4684 rfl rfl) ?_
      rw [ex_add_shift0 21#5 21#5 23#5 (by decide) (by decide) (by decide), pc4]
      refine Reach.mk hrun' (fetchAt fC3 4 4688 rfl rfl) ?_
      rw [ex_add_shift0 20#5 20#5 23#5 (by decide) (by decide) (by decide), pc4]
      refine Reach.mk hrun' (fetchAt fC3 5 4692 rfl rfl) ?_
      rw [ex_movz64_32 23#5 (by decide), pc4]
      refine Reach.mk hrun' (fetchAt fC3 6 4696 rfl rfl) ?_
      rw [ex_b, show env.pl.base + BitVec.ofNat 64 4696 + 0x000000000000001c#64 = env.pl.base + BitVec.ofNat 64 4724 by
          rw [BitVec.add_assoc]; rfl]
      have hk0 : kin = false := by
        cases kin
        · rfl
        · exact absurd (hkw rfl) (by omega)
      subst hk0
      simp only [kRes_false] at K hm3
      refine c20_loop hN hsN hV hsV hE io hio hlen roK key nonce ctr hkl hnl Kp A sp hal g v0 W K
        (io.x.length - todo) todo sb' _ _ _ v' hrun' hTr' hCL3 (by omega) (by omega) (by rw [hcap]; omega)
        (by rw [hcap]; exact ctr_wrap ctr) ?_ ?_ ?_ ?_ ?_ ?_ ?_ av (Satisfies.of_eq hm3 (by ac_rfl))
      all_goals try simp (disch := decide) only [upd_ne, upd_same]
      · exact sub_ofNat64 _ _ (by omega) hlen
      · exact cap_eq
      · rw [a20, a23]
      · rw [a21, a23]
      · exact a19
      · exact a29
      · intro k h1 h2
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact ag k h1 h2
  split
  · -- 4668: bl ChaCha20_ctr32_neon
    rw [show env.pl.base + BitVec.ofNat 64 4656 + 0x000000000000000c#64 = env.pl.base + BitVec.ofNat 64 4668 by
      rw [BitVec.add_assoc]; rfl]
    refine chunk_call hV hsV (off := 4668) (by decide +kernel) (by decide +kernel) (by norm_num) hE hrun hal hCL
      io hio roK key nonce ctr ctr hkl hnl 0 todo (by omega) htd (by norm_num) hcb hc32 Kp (A - 16#64)
      ?_ ?_ ?_ ?_ ?_ W kin (fun hk s hs => by
        have e : todo = io.x.length := by have := hkw hk; omega
        rw [e]; simpa using hki hk s hs) hm fun sf hR htt hs => ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · simp
    · simp
    · exact hrem2
    · refine Reach.congr (mkS_self sf) ?_
      rw [hR.pc, upd_same, pc4, hR.sp]
      have k22 := hR.kept 22#5 (by decide) (by decide)
      have k23 := hR.kept 23#5 (by decide) (by decide)
      have k20 := hR.kept 20#5 (by decide) (by decide)
      have k21 := hR.kept 21#5 (by decide) (by decide)
      have k19 := hR.kept 19#5 (by decide) (by decide)
      have k29 := hR.kept 29#5 (by decide) (by decide)
      simp (disch := decide) only [upd_ne, upd_same] at k22 k23 k20 k21 k19 k29
      refine tail sf _ _ _ _ hR.running (htt.trans hTr) hR.code (by rw [k22, h22]) k23 (by rw [k20, h20])
        (by rw [k21, h21]) (by rw [k19, h19]) (by rw [k29, h29]) ?_ ?_ hs
      · intro k h1 h2
        rw [hR.kept k (by omega) (by omega)]
        repeat rw [upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact hg k h1 h2
      · intro k h1 h2
        rw [hR.vkept k h1 h2]; exact hv k h1 h2
  · -- 4660: bl ChaCha20_ctr32_nohw
    rw [pc4]
    refine chunk_call hN hsN (off := 4660) (by decide +kernel) (by decide +kernel) (by norm_num) hE hrun hal hCL
      io hio roK key nonce ctr ctr hkl hnl 0 todo (by omega) htd (by norm_num) hcb hc32 Kp (A - 16#64)
      ?_ ?_ ?_ ?_ ?_ W kin (fun hk s hs => by
        have e : todo = io.x.length := by have := hkw hk; omega
        rw [e]; simpa using hki hk s hs) hm fun sf hR htt hs => ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · simp
    · simp
    · exact hrem2
    · refine Reach.congr (mkS_self sf) ?_
      rw [hR.pc, upd_same, pc4, hR.sp]
      -- 4664: b 4672
      have fB := fetch_block hP sl_c20B d_c20B (by decide) (by decide) r_c20B hR.code
      refine Reach.mk hR.running (fetchAt fB 0 4664 rfl rfl) ?_
      rw [ex_b, show env.pl.base + BitVec.ofNat 64 4664 + 0x0000000000000008#64 = env.pl.base + BitVec.ofNat 64 4672 by
        rw [BitVec.add_assoc]; rfl]
      have k22 := hR.kept 22#5 (by decide) (by decide)
      have k23 := hR.kept 23#5 (by decide) (by decide)
      have k20 := hR.kept 20#5 (by decide) (by decide)
      have k21 := hR.kept 21#5 (by decide) (by decide)
      have k19 := hR.kept 19#5 (by decide) (by decide)
      have k29 := hR.kept 29#5 (by decide) (by decide)
      simp (disch := decide) only [upd_ne, upd_same] at k22 k23 k20 k21 k19 k29
      refine tail sf _ _ _ _ hR.running (htt.trans hTr) hR.code (by rw [k22, h22]) k23 (by rw [k20, h20])
        (by rw [k21, h21]) (by rw [k19, h19]) (by rw [k29, h29]) ?_ ?_ hs
      · intro k h1 h2
        rw [hR.kept k (by omega) (by omega)]
        repeat rw [upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact hg k h1 h2
      · intro k h1 h2
        rw [hR.vkept k h1 h2]; exact hv k h1 h2

end

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: stores into owned regions, the counter block, the buffers at both ends -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- A 32-bit store over four owned bytes. -/
theorem sat_write32 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs.length = 4) (w : BitVec 32) :
    m.canWrite a 4 = true ∧ (m.write32 a w ⊨ (a ↦ₛ leBytes 4 w) ∗ F) := by
  refine ⟨canWrite_of fun i hi => (sat_bytes_read hs i (by omega)).2.1, ?_⟩
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  have hz : (((bs.set 0 (w.extractLsb' 0 8)).set 1 (w.extractLsb' 8 8)).set 2 (w.extractLsb' 16 8)).set 3
      (w.extractLsb' 24 8) = leBytes 4 w := by
    match bs, hl with
    | [_, _, _, _], _ => simp [leBytes, List.range_succ]
  rw [hz] at s3
  exact s3

theorem reg_write32 {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 4 ∗ F) (w : BitVec 32) :
    m.canWrite a 4 = true ∧ (m.write32 a w ⊨ (a ↦ₛ leBytes 4 w) ∗ F) := by
  have h' := sat_sep_mono h (memRegion_entails_bytes a 4 (by decide))
  rw [sepExists_sepConj] at h'
  obtain ⟨bs, hb⟩ := sat_sepExists.mp h'
  rw [sepConj_assoc, sat_pure_sep] at hb
  exact sat_write32 hb.2 hb.1 w

theorem reg_write64 {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 8 ∗ F) (w : BitVec 64) :
    m.canWrite a 8 = true ∧ (m.write64 a w ⊨ (a ↦ₛ unpack64 w) ∗ F) := by
  obtain ⟨c, h2⟩ := cell_write h w
  rw [pointsTo64_eq_bytes] at h2
  exact ⟨c, h2⟩

theorem leBytes4_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (off : Nat)
    (hn : off + 4 ≤ bs.length) : leBytes 4 (m.read32 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 4 := by
  apply List.ext_getElem
  · simp [leBytes_length]; omega
  · intro j h1 h2
    rw [leBytes_getElem]
    rw [leBytes_length] at h1
    rw [read32_of h off hn j h1]
    simp

theorem leBytes4_leN (c : BitVec 32) : leBytes 4 c = leN 4 c.toNat := by
  simp only [leBytes, leN, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The counter block from the counter and the 12 nonce bytes (as loaded: 8 then 4). -/
theorem cb_bytes {m : Memory} {N : BitVec 64} {nonce : List (BitVec 8)} (h : Readable m N nonce)
    (hnl : nonce.length = 12) (c : BitVec 32) :
    leBytes 4 c ++ (unpack64 (m.read64 (N + 0#64)) ++ leBytes 4 (m.read32 (N + 8#64))) = leN 4 c.toNat ++ nonce := by
  have e1 := unpack64_read h 0 (by omega)
  have e2 := leBytes4_read h 8 (by omega)
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, e1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    e2, leBytes4_leN]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_append, List.length_take, List.length_drop] at h1
    rw [List.getElem_append]
    split
    · simp
    · simp; congr 1; simp at *; omega

/-! ## The buffers at both ends -/

theorem ioAt_zero (io : IoBuf) (hio : IoGood io) (key nonce : List (BitVec 8)) (ctr : BitVec 32) :
    io.pre ⊢ IoAt io key nonce ctr 0 := by
  intro hh hp
  have h1 := io_pre_split io hio 0 (by omega) hh hp
  have hx : (ioTake io 0).x = [] := by simp [ioTake]
  unfold IoAt
  have he : chacha20Encrypt key ctr nonce (io.x.take 0) = [] := by
    apply List.eq_nil_of_length_eq_zero; rw [enc_length]; simp
  rw [he]
  have h2 := io_pre_nil (ioTake io 0) (ioTake_good io hio 0) hx
  rw [ioTake_ioTake io 0 0 (le_refl 0)] at h2
  exact sepConj_mono h2 (Entails.refl _) hh h1

theorem ioAt_full (io : IoBuf) (hio : IoGood io) (key nonce : List (BitVec 8)) (ctr : BitVec 32) :
    IoAt io key nonce ctr io.x.length ⊢ io.post (chacha20Encrypt key ctr nonce io.x) := by
  obtain ⟨hna, hol⟩ := hio
  intro hh hp
  unfold IoAt at hp
  rw [ioTake_len io _ (le_refl _) hol, List.take_of_length_le (le_refl _)] at hp
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := io
  unfold IoBuf.NoAlias at hna
  simp only at hna hol hp ⊢
  have hd : ∀ y : List (BitVec 8), y = [] → ∀ ro a, bytesIn ro a y = emp := by
    rintro y rfl ro a; cases ro <;> rfl
  cases mode with
  | inPlace =>
    simp only [IoBuf.pre, IoBuf.post, ioDrop, List.drop_length, List.drop_of_length_le (show o.length ≤ x.length by omega),
      pointsToBytes_nil] at hp ⊢
    rw [sepConj_emp, sepConj_comm, pure_sepConj_holds] at hp
    exact hp.2
  | separate ro =>
    simp only [IoBuf.pre, IoBuf.post, ioDrop, List.drop_length,
      List.drop_of_length_le (show o.length ≤ x.length by omega), pointsToBytes_nil] at hp ⊢
    rw [hd [] rfl, sepConj_emp, sepConj_emp, sepConj_comm, pure_sepConj_holds] at hp
    exact hp.2
  | overlap => exact absurd rfl hna

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: the frame, the key copy (4564–4604) and the epilogue (4768–4788) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_str64_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ht,
    Memory.writeSized, AddrMode.baseReg]
end exec

/-! ## Cutting and joining regions -/

theorem region_cut (a : BitVec 64) (n k : Nat) (b : BitVec 64) (hb : a + BitVec.ofNat 64 n = b)
    (h : n + k < 2 ^ 64) : memRegion a (n + k) ⊢ memRegion a n ∗ memRegion b k := by
  rw [← hb]; exact memRegion_split a n k h

theorem region_join (a : BitVec 64) (n k : Nat) (b : BitVec 64) (hb : a + BitVec.ofNat 64 n = b)
    (h : n + k < 2 ^ 64) : memRegion a n ∗ memRegion b k ⊢ memRegion a (n + k) :=
  memRegion_merge a b n k hb.symm (by omega) (by omega)

/-- The 32-byte key buffer at `S`, as the copy fills it: 4, 4, 8, 4, 8, 4 bytes. -/
theorem key_cut (S : BitVec 64) : memRegion S 32 ⊢ memRegion S 4 ∗ memRegion (S + 4#64) 4 ∗
    memRegion (S + 8#64) 8 ∗ memRegion (S + 16#64) 4 ∗ memRegion (S + 20#64) 8 ∗ memRegion (S + 28#64) 4 := by
  intro h hh
  have e : ∀ x y : Nat, S + BitVec.ofNat 64 x + BitVec.ofNat 64 y = S + BitVec.ofNat 64 (x + y) :=
    add_add_ofNat S
  have h1 := region_cut S 4 28 (S + 4#64) rfl (by norm_num) h hh
  have h2 := sepConj_mono (Entails.refl _) (region_cut (S + 4#64) 4 24 (S + 8#64) (e 4 4) (by norm_num)) h h1
  have h3 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (region_cut (S + 8#64) 8 16 (S + 16#64) (e 8 8) (by norm_num))) h h2
  have h4 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (region_cut (S + 16#64) 4 12 (S + 20#64) (e 16 4) (by norm_num)))) h h3
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (region_cut (S + 20#64) 8 4 (S + 28#64) (e 20 8) (by norm_num))))) h h4

/-- The counter block at `C`, as the prologue fills it: 4, 8, 4 bytes. -/
theorem cb_cut (C : BitVec 64) : memRegion C 16 ⊢ memRegion C 4 ∗ memRegion (C + 4#64) 8 ∗
    memRegion (C + 12#64) 4 := by
  intro h hh
  have h1 := region_cut C 4 12 (C + 4#64) rfl (by norm_num) h hh
  exact sepConj_mono (Entails.refl _) (region_cut (C + 4#64) 8 4 (C + 12#64) (add_add_ofNat C 4 8)
    (by norm_num)) h h1

/-- The key cut as the copy reads it: 4, 4, 8, 4, 8, 4 bytes. -/
theorem key_pieces (key : List (BitVec 8)) (hkl : key.length = 32) :
    (key.drop 0).take 4 ++ (key.drop 4).take 4 ++ (key.drop 8).take 8 ++ (key.drop 16).take 4 ++
      (key.drop 20).take 8 ++ (key.drop 28).take 4 = key := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_append, List.length_take, List.length_drop] at h1
    simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop, List.getElem_take,
      List.getElem_drop]
    split_ifs <;> (congr 1; omega)

/-! ## The saved registers -/

/-- The eight saved registers at `S + 48` … `S + 104`: `x29`, `x30`, `x24`, `x23`, `x22`, `x21`, `x20`,
`x19`. -/
def c20Cells (S : BitVec 64) (s : BitVec 5 → BitVec 64) : SepProp :=
  ((S + 48#64) ↦₆₄ s 29#5) ∗ ((S + 56#64) ↦₆₄ s 30#5) ∗ ((S + 64#64) ↦₆₄ s 24#5) ∗
    ((S + 72#64) ↦₆₄ s 23#5) ∗ ((S + 80#64) ↦₆₄ s 22#5) ∗ ((S + 88#64) ↦₆₄ s 21#5) ∗
    ((S + 96#64) ↦₆₄ s 20#5) ∗ ((S + 104#64) ↦₆₄ s 19#5)

theorem cells_cut (S : BitVec 64) : memRegion (S + 48#64) 64 ⊢
    memRegion (S + 48#64) 8 ∗ memRegion (S + 56#64) 8 ∗ memRegion (S + 64#64) 8 ∗ memRegion (S + 72#64) 8 ∗
      memRegion (S + 80#64) 8 ∗ memRegion (S + 88#64) 8 ∗ memRegion (S + 96#64) 8 ∗
      memRegion (S + 104#64) 8 := by
  have e : ∀ x y : Nat, S + BitVec.ofNat 64 x + BitVec.ofNat 64 y = S + BitVec.ofNat 64 (x + y) :=
    add_add_ofNat S
  have h1 := memRegion_split (S + 48#64) 32 32 (by norm_num)
  have h2 := open48 (S + 48#64)
  intro h hh
  have g1 := region_cut (S + 48#64) 8 56 (S + 56#64) (e 48 8) (by norm_num) h hh
  have g2 := sepConj_mono (Entails.refl _) (region_cut (S + 56#64) 8 48 (S + 64#64) (e 56 8) (by norm_num)) h g1
  have g3 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (region_cut (S + 64#64) 8 40 (S + 72#64) (e 64 8) (by norm_num))) h g2
  have g4 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (region_cut (S + 72#64) 8 32 (S + 80#64) (e 72 8) (by norm_num)))) h g3
  have g5 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (region_cut (S + 80#64) 8 24 (S + 88#64) (e 80 8) (by norm_num))))) h g4
  have g6 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (region_cut (S + 88#64) 8 16 (S + 96#64) (e 88 8) (by norm_num)))))) h g5
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (region_cut (S + 96#64) 8 8 (S + 104#64) (e 96 8) (by norm_num))))))) h g6

theorem cells_close (S : BitVec 64) (s : BitVec 5 → BitVec 64) : c20Cells S s ⊢ memRegion (S + 48#64) 64 := by
  have e : c20Cells S s = ((S + 48#64) ↦ₛ (unpack64 (s 29#5) ++ unpack64 (s 30#5) ++ unpack64 (s 24#5) ++
      unpack64 (s 23#5) ++ unpack64 (s 22#5) ++ unpack64 (s 21#5) ++ unpack64 (s 20#5) ++
      unpack64 (s 19#5))) := by
    simp only [c20Cells, List.append_assoc, pointsToBytes_append, unpack64_length,
      pointsTo64_eq_bytes, BitVec.add_assoc, BitVec.reduceAdd]
  rw [e]
  have h := bytes_entails_memRegion (S + 48#64) (unpack64 (s 29#5) ++ unpack64 (s 30#5) ++ unpack64 (s 24#5) ++
      unpack64 (s 23#5) ++ unpack64 (s 22#5) ++ unpack64 (s 21#5) ++ unpack64 (s 20#5) ++
      unpack64 (s 19#5))
  simpa using h

theorem frame_cut (S : BitVec 64) : memRegion (S - 288#64) 400 ⊢
    memRegion (S - 288#64) 288 ∗ memRegion S 32 ∗ memRegion (S + 32#64) 16 ∗ memRegion (S + 48#64) 64 := by
  intro h hh
  have h1 := region_cut (S - 288#64) 288 112 S (BitVec.sub_add_cancel _ _) (by norm_num) h hh
  have h2 := sepConj_mono (Entails.refl _) (region_cut S 32 80 (S + 32#64) rfl (by norm_num)) h h1
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (region_cut (S + 32#64) 16 64 (S + 48#64) (add_add_ofNat S 32 16) (by norm_num))) h h2

theorem frame_join (S : BitVec 64) (s : BitVec 5 → BitVec 64) :
    memRegion (S - 288#64) 288 ∗ memRegion S 32 ∗ memRegion (S + 32#64) 16 ∗ c20Cells S s ⊢
      memRegion (S - 288#64) 400 := by
  intro h hh
  have h1 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (cells_close S s))) h hh
  have h2 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (region_join (S + 32#64) 16 64 (S + 48#64) (add_add_ofNat S 32 16) (by norm_num))) h h1
  have h3 := sepConj_mono (Entails.refl _) (region_join S 32 80 (S + 32#64) rfl (by norm_num)) h h2
  exact region_join (S - 288#64) 288 112 S (BitVec.sub_add_cancel _ _) (by norm_num) h h3

/-! ## The epilogue -/

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 4000000 in
theorem c20_epi (hP : bsslAeadLib.Placeable pl) {α : Type} {spec : Spec α} {x : α} {R : SepProp}
    (s0 sb : State) (hrun : sb.status = .Running) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hCL : (P pl ex).CodeLoaded m) (S : BitVec 64) (hS : s0.sp - 112#64 = S)
    (hal : S &&& 0b1111#64 = 0#64)
    (hg : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (F : SepProp) (hm : m ⊨ c20Cells S s0.regs.regs ∗ F)
    (hpost : ∀ sf : State, sf.trace = sb.trace → m ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 4768) r S ps m v)
      (Done pl spec x R s0) := by
  have fE := fetch_block hP sl_c20E d_c20E (by decide) (by decide) r_c20E hCL
  unfold c20Cells at hm
  have p1 := pair_read (Satisfies.of_eq hm (Q := ((S + 96#64) ↦₆₄ s0.regs.regs 20#5) ∗
    ((S + 104#64) ↦₆₄ s0.regs.regs 19#5) ∗ (((S + 48#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((S + 56#64) ↦₆₄ s0.regs.regs 30#5) ∗ ((S + 64#64) ↦₆₄ s0.regs.regs 24#5) ∗
      ((S + 72#64) ↦₆₄ s0.regs.regs 23#5) ∗ ((S + 80#64) ↦₆₄ s0.regs.regs 22#5) ∗
      ((S + 88#64) ↦₆₄ s0.regs.regs 21#5) ∗ F)) (by ac_rfl))
  have p2 := pair_read (Satisfies.of_eq hm (Q := ((S + 80#64) ↦₆₄ s0.regs.regs 22#5) ∗
    ((S + 88#64) ↦₆₄ s0.regs.regs 21#5) ∗ (((S + 48#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((S + 56#64) ↦₆₄ s0.regs.regs 30#5) ∗ ((S + 64#64) ↦₆₄ s0.regs.regs 24#5) ∗
      ((S + 72#64) ↦₆₄ s0.regs.regs 23#5) ∗ ((S + 96#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((S + 104#64) ↦₆₄ s0.regs.regs 19#5) ∗ F)) (by ac_rfl))
  have p3 := pair_read (Satisfies.of_eq hm (Q := ((S + 64#64) ↦₆₄ s0.regs.regs 24#5) ∗
    ((S + 72#64) ↦₆₄ s0.regs.regs 23#5) ∗ (((S + 48#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((S + 56#64) ↦₆₄ s0.regs.regs 30#5) ∗ ((S + 80#64) ↦₆₄ s0.regs.regs 22#5) ∗
      ((S + 88#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((S + 96#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((S + 104#64) ↦₆₄ s0.regs.regs 19#5) ∗ F)) (by ac_rfl))
  have p4 := pair_read (Satisfies.of_eq hm (Q := ((S + 48#64) ↦₆₄ s0.regs.regs 29#5) ∗
    ((S + 56#64) ↦₆₄ s0.regs.regs 30#5) ∗ (((S + 64#64) ↦₆₄ s0.regs.regs 24#5) ∗
      ((S + 72#64) ↦₆₄ s0.regs.regs 23#5) ∗ ((S + 80#64) ↦₆₄ s0.regs.regs 22#5) ∗
      ((S + 88#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((S + 96#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((S + 104#64) ↦₆₄ s0.regs.regs 19#5) ∗ F)) (by ac_rfl))
  have a1 : S + 0x60#64 + 8#64 = S + 104#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : S + 0x50#64 + 8#64 = S + 88#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : S + 0x40#64 + 8#64 = S + 72#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : S + 0x30#64 + 8#64 = S + 56#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mk hrun (fetchAt fE 1 4768 rfl rfl) ?_
  rw [ex_ldp64_sp 20#5 19#5 (by decide) (by decide) _ hal p1.2.1 (by rw [a1]; exact p1.2.2.2), a1, p1.1, p1.2.2.1,
    pc4]
  refine Reach.mk hrun (fetchAt fE 2 4772 rfl rfl) ?_
  rw [ex_ldp64_sp 22#5 21#5 (by decide) (by decide) _ hal p2.2.1 (by rw [a2]; exact p2.2.2.2), a2, p2.1, p2.2.2.1,
    pc4]
  refine Reach.mk hrun (fetchAt fE 3 4776 rfl rfl) ?_
  rw [ex_ldp64_sp 24#5 23#5 (by decide) (by decide) _ hal p3.2.1 (by rw [a3]; exact p3.2.2.2), a3, p3.1, p3.2.2.1,
    pc4]
  refine Reach.mk hrun (fetchAt fE 4 4780 rfl rfl) ?_
  rw [ex_ldp64_sp 29#5 30#5 (by decide) (by decide) _ hal p4.2.1 (by rw [a4]; exact p4.2.2.2), a4, p4.1, p4.2.2.1,
    pc4]
  refine Reach.mk hrun (fetchAt fE 5 4784 rfl rfl) ?_
  rw [ex_addsp, pc4]
  refine Reach.mk hrun (fetchAt fE 6 4788 rfl rfl) ?_
  rw [ex_ret]
  refine Reach.done (done_of_mkS hrun (by simp (disch := decide) only [upd_same])
    (by rw [← hS, show (0x070#12 : BitVec 12).zeroExtend 64 = 112#64 from rfl, BitVec.sub_add_cancel]) ?_ hv
    (hpost _ rfl))
  intro k h1 h2
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 32 ∧ k = BitVec.ofNat 5 n := ⟨k.toNat, k.isLt, by simp⟩
  rw [toNat_ofNat5' n hn] at h1 h2
  interval_cases n <;> simp (disch := decide) only [upd_ne, upd_same] <;>
    first | rfl | exact hg _ (by decide) (by decide)
end

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: the copy of an unaligned key to the stack (text offsets 4564–4604) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-! ## Stores into a run of regions: `D` is what is written so far, `Rem` what is left -/

theorem w32_step {m : Memory} {D Rem G : SepProp} {a : BitVec 64} (h : m ⊨ D ∗ (memRegion a 4 ∗ Rem) ∗ G)
    (w : BitVec 32) : m.canWrite a 4 = true ∧ (m.write32 a w ⊨ (D ∗ (a ↦ₛ leBytes 4 w)) ∗ Rem ∗ G) := by
  obtain ⟨c, h2⟩ := reg_write32 (Satisfies.of_eq h (Q := memRegion a 4 ∗ (D ∗ Rem ∗ G)) (by ac_rfl)) w
  exact ⟨c, Satisfies.of_eq h2 (by ac_rfl)⟩

theorem w64_step {m : Memory} {D Rem G : SepProp} {a : BitVec 64} (h : m ⊨ D ∗ (memRegion a 8 ∗ Rem) ∗ G)
    (w : BitVec 64) : m.canWrite a 8 = true ∧ (m.write64 a w ⊨ (D ∗ (a ↦ₛ unpack64 w)) ∗ Rem ∗ G) := by
  obtain ⟨c, h2⟩ := reg_write64 (Satisfies.of_eq h (Q := memRegion a 8 ∗ (D ∗ Rem ∗ G)) (by ac_rfl)) w
  exact ⟨c, Satisfies.of_eq h2 (by ac_rfl)⟩

theorem w32_last {m : Memory} {D G : SepProp} {a : BitVec 64} (h : m ⊨ D ∗ memRegion a 4 ∗ G)
    (w : BitVec 32) : m.canWrite a 4 = true ∧ (m.write32 a w ⊨ (D ∗ (a ↦ₛ leBytes 4 w)) ∗ G) := by
  obtain ⟨c, h2⟩ := reg_write32 (Satisfies.of_eq h (Q := memRegion a 4 ∗ (D ∗ G)) (by ac_rfl)) w
  exact ⟨c, Satisfies.of_eq h2 (by ac_rfl)⟩

theorem cw_second {m : Memory} {D X Rem G : SepProp} {a : BitVec 64} (h : m ⊨ D ∗ (X ∗ memRegion a 4 ∗ Rem) ∗ G) :
    m.canWrite a 4 = true :=
  (reg_write32 (Satisfies.of_eq h (Q := memRegion a 4 ∗ (D ∗ X ∗ Rem ∗ G)) (by ac_rfl)) 0#32).1

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 8000000 in
/-- The copy: the key at `x19` to the 32 bytes at `sp`, then `x19 = sp`. -/
theorem c20_keycopy (hP : bsslAeadLib.Placeable pl) {sb : State} (hrun : sb.status = .Running)
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hCL : (P pl ex).CodeLoaded m) (S : BitVec 64) (hal : S &&& 0b1111#64 = 0#64) (KR : SepProp)
    (key : List (BitVec 8)) (K : BitVec 64) (hkl : key.length = 32) (h19 : r 19#5 = K) (F : SepProp)
    (hRd : ∀ (m' : Memory) (D : SepProp), (m' ⊨ D ∗ (KR ∗ F)) → Readable m' K key)
    (hm : m ⊨ memRegion S 32 ∗ KR ∗ F) {Q : State → Prop}
    (cont : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory), r' 19#5 = S →
      (∀ k : BitVec 5, k ≠ 8#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 19#5 → r' k = r k) →
      (P pl ex).CodeLoaded m' → (m' ⊨ (S ↦ₛ key) ∗ KR ∗ F) →
      Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 4608) r' S ps m' v) Q) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 4564) r S ps m v) Q := by
  have hm0 : m ⊨ emp ∗ (memRegion S 4 ∗ memRegion (S + 4#64) 4 ∗ memRegion (S + 8#64) 8 ∗
      memRegion (S + 16#64) 4 ∗ memRegion (S + 20#64) 8 ∗ memRegion (S + 28#64) 4) ∗ (KR ∗ F) := by
    rw [emp_sepConj]; exact sat_sep_mono hm (key_cut S)
  have rdK : ∀ {m' : Memory} {D Rem : SepProp}, (m' ⊨ D ∗ Rem ∗ (KR ∗ F)) → Readable m' K key :=
    fun h => hRd _ _ (by rw [← sepConj_assoc] at h; exact h)
  have hK := rdK hm0
  have cK := canRead_slice hK
  have fA := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL
  -- 4564: ldp w8, w9, [x19]; 4568: ldr x10, [x19, #8]
  refine Reach.mk hrun (fetchAt fA 17 4564 rfl rfl) ?_
  rw [ex_ldpw_gpr 8#5 9#5 19#5 (by decide) (by decide) (by decide) _ (by rw [h19]; exact cK 0 4 (by omega))
    (by rw [h19, BitVec.add_zero]; exact cK 4 4 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fA 18 4568 rfl rfl) ?_
  rw [ex_ldr64_gpr 10#5 19#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [h19]; exact cK 8 8 (by omega)), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h19, BitVec.add_zero]
  -- 4572: stp w8, w9, [sp]
  have cw2 := cw_second hm0
  obtain ⟨cw1, hm1⟩ := w32_step hm0 (m.read32 K)
  obtain ⟨-, hm2⟩ := w32_step hm1 (m.read32 (K + 4#64))
  refine Reach.mkC hrun hCL (fetchAt fA 19 4572 rfl rfl) fun hCL2 => ?_
  rw [ex_stpw_sp 8#5 9#5 (by decide) (by decide) _ hal (by rw [BitVec.add_zero]; exact cw1)
    (by rw [BitVec.add_zero]; exact cw2)] at hCL2 ⊢
  simp (disch := decide) only [upd_ne, upd_same, lo32_w32, BitVec.add_zero, mkS_mem] at hCL2 ⊢
  rw [pc4]
  generalize hM2 : (m.write32 S (m.read32 K)).write32 (S + 4#64) (m.read32 (K + 4#64)) = m2 at hm2 hCL2 ⊢
  have fA2 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL2
  have cK2 := canRead_slice (rdK hm2)
  -- 4576: ldr w8, [x19, #16]; 4580: ldur x9, [x19, #20]
  refine Reach.mk hrun (fetchAt fA2 20 4576 rfl rfl) ?_
  rw [ex_ldr32_gpr 8#5 19#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [h19]; exact cK2 16 4 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fA2 21 4580 rfl rfl) ?_
  rw [ex_ldr64_un 9#5 19#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [h19]; exact cK2 20 8 (by omega)), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h19]
  -- 4584: str x10, [sp, #8]
  obtain ⟨cw3, hm3⟩ := w64_step hm2 (m.read64 (K + 8#64))
  refine Reach.mkC hrun hCL2 (fetchAt fA2 22 4584 rfl rfl) fun hCL3 => ?_
  rw [ex_str64_sp 10#5 (by decide) _ hal cw3] at hCL3 ⊢
  simp (disch := decide) only [upd_ne, upd_same, mkS_mem] at hCL3 ⊢
  rw [pc4]
  generalize hM3 : m2.write64 (S + 8#64) (m.read64 (K + 8#64)) = m3 at hm3 hCL3 ⊢
  have fA3 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL3
  -- 4588: str w8, [sp, #16]
  obtain ⟨cw4, hm4⟩ := w32_step hm3 (m2.read32 (K + 16#64))
  refine Reach.mkC hrun hCL3 (fetchAt fA3 23 4588 rfl rfl) fun hCL4 => ?_
  rw [ex_str32_sp 8#5 (by decide) _ hal cw4] at hCL4 ⊢
  simp (disch := decide) only [upd_ne, upd_same, lo32_w32, mkS_mem] at hCL4 ⊢
  rw [pc4]
  generalize hM4 : m3.write32 (S + 16#64) (m2.read32 (K + 16#64)) = m4 at hm4 hCL4 ⊢
  have fA4 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL4
  have cK4 := canRead_slice (rdK hm4)
  -- 4592: ldr w8, [x19, #28]; 4596: add x19, sp, #0
  refine Reach.mk hrun (fetchAt fA4 24 4592 rfl rfl) ?_
  rw [ex_ldr32_gpr 8#5 19#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [h19]; exact cK4 28 4 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fA4 25 4596 rfl rfl) ?_
  rw [ex_add_gpr_sp 19#5 (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h19]
  -- 4600: stur x9, [sp, #20]
  obtain ⟨cw5, hm5⟩ := w64_step hm4 (m2.read64 (K + 20#64))
  refine Reach.mkC hrun hCL4 (fetchAt fA4 26 4600 rfl rfl) fun hCL5 => ?_
  rw [ex_str64_un_sp 9#5 (by decide) _ hal cw5] at hCL5 ⊢
  simp (disch := decide) only [upd_ne, upd_same, mkS_mem] at hCL5 ⊢
  rw [pc4]
  generalize hM5 : m4.write64 (S + 20#64) (m2.read64 (K + 20#64)) = m5 at hm5 hCL5 ⊢
  have fA5 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL5
  -- 4604: str w8, [sp, #28]
  obtain ⟨cw6, hm6⟩ := w32_last hm5 (m4.read32 (K + 28#64))
  refine Reach.mkC hrun hCL5 (fetchAt fA5 27 4604 rfl rfl) fun hCL6 => ?_
  rw [ex_str32_sp 8#5 (by decide) _ hal cw6] at hCL6 ⊢
  simp (disch := decide) only [upd_ne, upd_same, lo32_w32, mkS_mem] at hCL6 ⊢
  rw [pc4]
  refine cont _ _ (by simp (disch := decide) only [upd_same, upd_ne]; exact BitVec.add_zero S) ?_ hCL6 ?_
  · intro k h8 h9 h10 h19'
    simp (disch := assumption) only [upd_ne]
  · -- the copied bytes are the key
    have e1 := leBytes4_read hK 0 (by omega)
    have e2 := leBytes4_read hK 4 (by omega)
    have e3 := unpack64_read hK 8 (by omega)
    have e4 := leBytes4_read (rdK hm2) 16 (by omega)
    have e5 := unpack64_read (rdK hm2) 20 (by omega)
    have e6 := leBytes4_read (rdK hm4) 28 (by omega)
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at e1
    have hj : (emp ∗ (S ↦ₛ leBytes 4 (m.read32 K))) ∗ ((S + 4#64) ↦ₛ leBytes 4 (m.read32 (K + 4#64))) ∗
        ((S + 8#64) ↦ₛ unpack64 (m.read64 (K + 8#64))) ∗ ((S + 16#64) ↦ₛ leBytes 4 (m2.read32 (K + 16#64))) ∗
        ((S + 20#64) ↦ₛ unpack64 (m2.read64 (K + 20#64))) ∗ ((S + 28#64) ↦ₛ leBytes 4 (m4.read32 (K + 28#64))) =
        (S ↦ₛ key) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl,
        show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, e1, e2, e3, e4, e5, e6, emp_sepConj]
      conv_rhs => rw [← key_pieces key hkl]
      simp only [List.append_assoc, pointsToBytes_append, List.length_take, List.length_drop, hkl,
        add_add_ofNat, sepConj_assoc]
      norm_num
    exact Satisfies.of_eq hm6 (by rw [← hj]; ac_rfl)
end

end ChachaPoly2Chacha

end
end

section
section
/-! # The ctr32 contract with a lent region gives the one without (an empty lent region) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem pure_mono_v3 {p q : Prop} (h : p → q) : (⌜p⌝ : SepProp) ⊢ ⌜q⌝ := by
  intro x hx
  exact ⟨hx.1, h hx.2⟩

theorem readInside_mono_v3 {s : State} {a : BitVec 64} {bs : List (BitVec 8)}
    {rs rs' : List (BitVec 64 × Nat)} (hsub : ∀ r ∈ rs, r ∈ rs') (h : ReadInside s a bs rs) :
    ReadInside s a bs rs' :=
  ⟨h.1, fun i hi => by obtain ⟨r, hr, hin⟩ := h.2 i hi; exact ⟨r, hsub r hr, hin⟩⟩

theorem argPre_mono_v3 (at_ : ArgAt) (s0 : State) {rs rs' : List (BitVec 64 × Nat)}
    (hsub : ∀ r ∈ rs, r ∈ rs') (a : BitVec 64) (bs : List (BitVec 8)) :
    argPre at_ s0 rs a bs ⊢ argPre at_ s0 rs' a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside => exact pure_mono_v3 (readInside_mono_v3 hsub)

/-- `subroutine_ok` for a stronger precondition, the outcomes unchanged. -/
theorem sub_pre_mono_v3 {α : Type} {E : V2.Ext} {cpu : V2.Cpu} {prog : Program} {pc : BitVec 64}
    {S1 S2 : Spec α} (h : V2.subroutine_ok E cpu prog pc S1)
    (hpre : ∀ x s0 R (m : Memory), (m ⊨ S2.pre x s0 ∗ R) → m ⊨ S1.pre x s0 ∗ R) (hpo : S1.post = S2.post)
    (hpa : S1.onPanic = S2.onPanic) (hex : S1.onExit = S2.onExit) (hoo : S1.onOom = S2.onOom) :
    V2.subroutine_ok E cpu prog pc S2 := by
  obtain ⟨p1, q1, a1, b1, c1⟩ := S1
  obtain ⟨p2, q2, a2, b2, c2⟩ := S2
  simp only at hpo hpa hex hoo
  subst hpo hpa hex hoo
  intro x R s0 hpc hrun hp hal
  exact h x R s0 hpc hrun (hpre _ _ _ _ hp) hal

/-- The lent ghost with an empty lent region. -/
def noLent (g : ChachaG) : ChachaLentG := ⟨g, 0#64, [], false⟩

theorem ctr32_of_lent {name : String} {F : Nat}
    (h : AeadNoLeaksBoringssl.internalOkAll name (fun _ _ => (ctr32LentSpec F 1).keepsTrace)) :
    AeadNoLeaksBoringssl.internalOkAll name (fun _ _ => (ctr32Spec F 1).keepsTrace) := by
  refine ⟨h.1, fun cpu env ex hE => ?_⟩
  have h2 := h.2 cpu env ex hE
  have h3 : V2.subroutine_ok V2.isa cpu (lib.program env.pl ex) (lib.fnAddr env.pl name)
      ({ pre := fun g s0 => (withData env.pl (ctr32LentSpec F 1).keepsTrace).pre (noLent g) s0,
         post := fun g s0 sf => (withData env.pl (ctr32LentSpec F 1).keepsTrace).post (noLent g) s0 sf } : Spec ChachaG) := by
    intro x R s0 hpc hrun hp hal
    exact h2 (noLent x) R s0 hpc hrun hp hal
  refine sub_pre_mono_v3 h3 ?_ ?_ rfl rfl rfl
  · intro g s0 R m hm
    simp only [withData, Spec.keepsTrace, ctr32Spec] at hm
    simp only [withData, Spec.keepsTrace, ctr32LentSpec, noLent]
    have e : bytesIn false 0#64 [] = SepProp.emp := rfl
    rw [e]
    refine Satisfies.mono (sepConj_mono (sepConj_mono (sepConj_mono (Entails.refl _) (sepConj_mono
      (Entails.refl _) ?_)) (Entails.refl _)) (Entails.refl _)) hm
    rw [emp_sepConj]
    refine sepConj_mono ?_ (Entails.refl _)
    unfold ChachaG.keyPre
    exact argPre_mono_v3 _ _ (fun r hr => by simp [ChachaLentG.keyRegions, hr]) _ _
  · funext g s0 sf
    simp only [withData, Spec.keepsTrace, ctr32Spec, ctr32LentSpec, noLent]
    have e : bytesIn false 0#64 [] = SepProp.emp := rfl
    rw [e, emp_sepConj]

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: a kernel call through the lent-region contract (`ctr32LentSpec`)

With the key read in place inside a separate input, a chunk call lends the part of the input outside
the chunk (before it or after it) in which the rest of the key lies. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem readable_append_v3 {m : Memory} {a : BitVec 64} {xs ys : List (BitVec 8)} (h1 : Readable m a xs)
    (h2 : Readable m (a + BitVec.ofNat 64 xs.length) ys) : Readable m a (xs ++ ys) := by
  intro j hj
  by_cases hjx : j < xs.length
  · rw [List.getElem_append_left hjx]; exact h1 j hjx
  · simp only [List.length_append] at hj
    have h := h2 (j - xs.length) (by omega)
    rw [add_add_ofNat, show xs.length + (j - xs.length) = j by omega] at h
    rw [List.getElem_append_right (by omega)]
    exact h

theorem pre_sep {b : IoBuf} {ro : Bool} (h : b.mode = .separate ro) :
    b.pre = ⌜True⌝ ∗ bytesIn ro b.inp b.x ∗ (b.out ↦ₛ b.o) := by
  simp only [IoBuf.pre, IoBuf.Ok, h]

theorem post_sep {b : IoBuf} {ro : Bool} (h : b.mode = .separate ro) (y : List (BitVec 8)) :
    b.post y = bytesIn ro b.inp b.x ∗ (b.out ↦ₛ y) := by
  simp only [IoBuf.post, h]

/-- In a separate input, the input bytes are readable whatever has been written to the output. -/
theorem ioAt_readable {io : IoBuf} {ro : Bool} (hsep : io.mode = .separate ro) {key nonce : List (BitVec 8)}
    {ctr : BitVec 32} {t : Nat} (ht : t ≤ io.x.length) {m : Memory} {F : SepProp}
    (hm : m ⊨ IoAt io key nonce ctr t ∗ F) : Readable m io.inp io.x := by
  unfold IoAt at hm
  rw [post_sep (b := ioTake io t) hsep, pre_sep (b := ioDrop io t) hsep] at hm
  have h1 : Readable m io.inp (io.x.take t) := readable_of_bytesIn (Satisfies.of_eq hm
    (Q := bytesIn ro io.inp (io.x.take t) ∗ (((ioTake io t).out ↦ₛ chacha20Encrypt key ctr nonce (io.x.take t)) ∗
      (⌜True⌝ ∗ bytesIn ro (ioDrop io t).inp (ioDrop io t).x ∗ ((ioDrop io t).out ↦ₛ (ioDrop io t).o)) ∗ F))
    (by simp only [ioTake]; ac_rfl))
  have h2 : Readable m (io.inp + BitVec.ofNat 64 t) (io.x.drop t) := readable_of_bytesIn (Satisfies.of_eq hm
    (Q := bytesIn ro (io.inp + BitVec.ofNat 64 t) (io.x.drop t) ∗ ((bytesIn ro (ioTake io t).inp (ioTake io t).x ∗
      ((ioTake io t).out ↦ₛ chacha20Encrypt key ctr nonce (io.x.take t))) ∗
      (⌜True⌝ ∗ ((ioDrop io t).out ↦ₛ (ioDrop io t).o)) ∗ F)) (by simp only [ioDrop]; ac_rfl))
  have h := readable_append_v3 h1 (by rw [List.length_take_of_le ht]; exact h2)
  rwa [List.take_append_drop] at h

/-- At a `bl` of a ChaCha20 kernel `name` (offset `o`, frame `F`), through its lent-region contract: the
key read in place (`keyIn`) inside the call's buffers or the lent bytes `lent` at `La`. -/
theorem ctr_call_lent {name : String} {o F : Nat}
    (hI : AeadNoLeaksBoringssl.internalOkAll name (fun _ _ => (ctr32LentSpec F 1).keepsTrace))
    (hsym : lookup name bsslAeadText.symbols = some o) {off : Nat} (hc : blChk off name = true)
    (hw : bsslAeadText.wordAt off = 0x94000000#32)
    {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)} (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (b : IoBuf) (hb : IoGood b) (hpos : 0 < b.x.length) (roK roC : Bool)
    (key nonce : List (BitVec 8)) (c : BitVec 32) (hkl : key.length = 32) (hnl : nonce.length = 12)
    (hc32 : c.toNat + (b.x.length + 63) / 64 ≤ 2 ^ 32)
    (Kp Cp : BitVec 64) (h0 : r 0#5 = b.out) (h1 : r 1#5 = b.inp) (h2 : (r 2#5).toNat = b.x.length)
    (h3 : r 3#5 = Kp) (h4 : r 4#5 = Cp) (W : SepProp) (La : BitVec 64) (lent : List (BitVec 8)) (roL : Bool)
    (hki : ∀ s : State, s.mem = m →
      ReadInside s Kp key [(b.inp, b.x.length), (b.out, b.o.length), (La, lent.length)])
    (hm : m ⊨ b.pre ∗ bytesIn roL La lent ∗ bytesIn roC Cp (leN 4 c.toNat ++ nonce) ∗
      memRegion (sp - BitVec.ofNat 64 F) F ∗ Lent env.pl ∗ W)
    (hcont : ∀ sf : State, Ret (P env.pl ex) (upd r 30#5 (env.pl.base + BitVec.ofNat 64 off + 4#64)) sp v sf → sf.trace = sb.trace →
      (sf.mem ⊨ b.post (chacha20Encrypt key c nonce b.x) ∗ bytesIn roL La lent ∗
        bytesIn roC Cp (leN 4 c.toNat ++ nonce) ∗ memRegion (sp - BitVec.ofNat 64 F) F ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  refine bl_fn hP hc hsym hw hrun hCL ?_
  have n0 : (0#5 : BitVec 5) ≠ 31#5 := by decide
  have n1 : (1#5 : BitVec 5) ≠ 31#5 := by decide
  have n2 : (2#5 : BitVec 5) ≠ 31#5 := by decide
  have n3 : (3#5 : BitVec 5) ≠ 31#5 := by decide
  have n4 : (4#5 : BitVec 5) ≠ 31#5 := by decide
  refine call_codeOkAllT (spec := fun _ _ => (ctr32LentSpec F 1).keepsTrace)
    (⟨⟨b, roK, roC, key, c, nonce, true, false⟩, La, lent, roL⟩ : ChachaLentG) hI.2 hE
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fnAddr_of hsym).symm W hrun hal hCL
    (fun sf hs => Frozen.steps_cl hs _ hCL) ?_ ?_
  · simp only [Spec.keepsTrace, ctr32LentSpec, frame_eq, mkS_sp, mkS_readGpr, n0, n1, n2, n3, n4, if_false, if_true]
    simp (disch := decide) only [upd_ne]
    rw [h0, h1, h3, h4, sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨hb.1, hkl, hnl, hb.2, h2, hpos, hpos, hc32, rfl, rfl⟩, ?_⟩
    have hri : ReadInside (mkS sb (env.pl.base + BitVec.ofNat 64 o)
        (upd r 30#5 (env.pl.base + BitVec.ofNat 64 off + 4#64)) sp ps m v) Kp key
        (ChachaLentG.keyRegions ⟨⟨b, roK, roC, key, c, nonce, true, false⟩, La, lent, roL⟩) := by
      simp only [ChachaLentG.keyRegions]
      rw [keyRegions_eq _ hc32]
      exact hki _ rfl
    have hk : m ⊨ argPre .inside (mkS sb (env.pl.base + BitVec.ofNat 64 o)
        (upd r 30#5 (env.pl.base + BitVec.ofNat 64 off + 4#64)) sp ps m v)
        (ChachaLentG.keyRegions ⟨⟨b, roK, roC, key, c, nonce, true, false⟩, La, lent, roL⟩) Kp key ∗
        (b.pre ∗ bytesIn roL La lent ∗ bytesIn roC Cp (leN 4 c.toNat ++ nonce) ∗
          memRegion (sp - BitVec.ofNat 64 F) F ∗ Lent env.pl ∗ W) := by
      simp only [argPre]
      exact sat_pure_sep.mpr ⟨hri, hm⟩
    exact Satisfies.of_eq hk (by ac_rfl)
  · intro sf hR hs
    simp only [Spec.keepsTrace, ctr32LentSpec, frame_eq, mkS_sp, mkS_readGpr, n3, n4, if_false] at hs
    rw [sepConj_assoc, sat_pure_sep] at hs
    obtain ⟨htt, hs⟩ := hs
    refine hcont sf hR htt ?_
    simp (disch := decide) only [upd_ne] at hs
    rw [h3, h4, keyPost_eq] at hs
    simp only [kRes, if_true, emp_sepConj] at hs
    exact Satisfies.of_eq hs (by ac_rfl)

/-! ## The chunk `[t, t + todo)`: framing before and after the call -/

theorem chunk_before (io : IoBuf) (hio : IoGood io) (key nonce : List (BitVec 8)) (ctr : BitVec 32)
    (t todo : Nat) (ht : t + todo ≤ io.x.length) (F : Nat) (hF : F ≤ 288) (sp : BitVec 64) (X : SepProp)
    {m : Memory} (hm : m ⊨ IoAt io key nonce ctr t ∗ memRegion (sp - BitVec.ofNat 64 288) 288 ∗ X) :
    m ⊨ (ioTake (ioDrop io t) todo).pre ∗ memRegion (sp - BitVec.ofNat 64 F) F ∗
      (memRegion (sp - BitVec.ofNat 64 288) (288 - F) ∗ (ioDrop (ioDrop io t) todo).pre ∗
        (ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗ X) := by
  have hdg := ioDrop_good io hio t
  have hlt : todo ≤ (ioDrop io t).x.length := by simp [ioDrop]; omega
  unfold IoAt at hm
  have hm1 := sat_sep_mono (Satisfies.of_eq hm (Q := (ioDrop io t).pre ∗
    ((ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗
      memRegion (sp - BitVec.ofNat 64 288) 288 ∗ X)) (by ac_rfl)) (io_pre_split (ioDrop io t) hdg todo hlt)
  have hfs := memRegion_split (sp - BitVec.ofNat 64 288) (288 - F) F (by omega)
  rw [show 288 - F + F = 288 by omega, sub_split sp F hF] at hfs
  have hm2 := sat_sep_mono (Satisfies.of_eq hm1 (Q := memRegion (sp - BitVec.ofNat 64 288) 288 ∗
    ((ioTake (ioDrop io t) todo).pre ∗ (ioDrop (ioDrop io t) todo).pre ∗
      (ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗ X)) (by ac_rfl)) hfs
  exact Satisfies.of_eq hm2 (by ac_rfl)

theorem chunk_after (io : IoBuf) (hio : IoGood io) (key nonce : List (BitVec 8)) (ctr c : BitVec 32)
    (t todo : Nat) (ht : t + todo ≤ io.x.length) (ht64 : t % 64 = 0) (hcb : c = ctr + BitVec.ofNat 32 (t / 64))
    (F : Nat) (hF : F ≤ 288) (sp : BitVec 64) (X : SepProp) {m : Memory}
    (hs : m ⊨ (ioTake (ioDrop io t) todo).post (chacha20Encrypt key c nonce (ioTake (ioDrop io t) todo).x) ∗
      memRegion (sp - BitVec.ofNat 64 F) F ∗
      (memRegion (sp - BitVec.ofNat 64 288) (288 - F) ∗ (ioDrop (ioDrop io t) todo).pre ∗
        (ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗ X)) :
    m ⊨ IoAt io key nonce ctr (t + todo) ∗ memRegion (sp - BitVec.ofNat 64 288) 288 ∗ X := by
  have hx : (ioTake (ioDrop io t) todo).x = (io.x.drop t).take todo := rfl
  have hE1 : (chacha20Encrypt key ctr nonce (io.x.take t)).length = t := by
    rw [enc_length]; simp; omega
  have hmerge := io_post_merge (ioTake io (t + todo)) (ioTake_good io hio _) t (by simp [ioTake]; omega)
    _ (chacha20Encrypt key c nonce ((io.x.drop t).take todo)) hE1
  rw [ioTake_ioTake io t (t + todo) (by omega), ioDrop_ioTake] at hmerge
  have henc : chacha20Encrypt key ctr nonce (io.x.take t) ++ chacha20Encrypt key c nonce ((io.x.drop t).take todo) =
      chacha20Encrypt key ctr nonce (io.x.take (t + todo)) := by
    rw [enc_split key nonce ctr (io.x.take (t + todo)) (t / 64) (by simp; omega),
      show 64 * (t / 64) = t by omega, List.take_take, Nat.min_eq_left (by omega), ← hcb, List.drop_take,
      Nat.add_sub_cancel_left]
  rw [henc] at hmerge
  rw [hx] at hs
  have hs2 := sat_sep_mono (Satisfies.of_eq hs (Q := ((ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗
      (ioTake (ioDrop io t) todo).post (chacha20Encrypt key c nonce ((io.x.drop t).take todo))) ∗
      ((ioDrop (ioDrop io t) todo).pre ∗
        (memRegion (sp - BitVec.ofNat 64 288) (288 - F) ∗ memRegion (sp - BitVec.ofNat 64 F) F) ∗ X))
    (by ac_rfl)) hmerge
  have hm3 := sat_sep_mono (Satisfies.of_eq hs2 (Q := (memRegion (sp - BitVec.ofNat 64 288) (288 - F) ∗
      memRegion (sp - BitVec.ofNat 64 F) F) ∗ ((ioTake io (t + todo)).post
        (chacha20Encrypt key ctr nonce (io.x.take (t + todo))) ∗ (ioDrop (ioDrop io t) todo).pre ∗ X)) (by ac_rfl))
    (memRegion_merge (sp - BitVec.ofNat 64 288) (sp - BitVec.ofNat 64 F) (288 - F) F
      (sub_split sp F hF).symm (by omega) (by omega))
  rw [show 288 - F + F = 288 by omega, ioDrop_ioDrop] at hm3
  unfold IoAt
  exact Satisfies.of_eq hm3 (by ac_rfl)

theorem off_toNat (a : BitVec 64) (x y : Nat) (hy : y ≤ x) (hx : x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x - (a + BitVec.ofNat 64 y)).toNat = x - y := by
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem off_toNat0 (a : BitVec 64) (x : Nat) (hx : x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x - a).toNat = x := by
  have h := off_toNat a x 0 (by omega) hx
  simpa using h

/-- The key read in place: 32 bytes of a separate input at offset `ko`. -/
def KSlice (io : IoBuf) (Kp : BitVec 64) (key : List (BitVec 8)) (ko : Nat) : Prop :=
  ko + 32 ≤ io.x.length ∧ Kp = io.inp + BitVec.ofNat 64 ko ∧ key = (io.x.drop ko).take 32

/-- A call of a kernel on the chunk `[t, t + todo)` of a separate input in which the key lies (at offset
`ko`): the call lends the input before the chunk (`ko < t`) or after it. -/
theorem chunk_call_in {name : String} {o F : Nat}
    (hI : AeadNoLeaksBoringssl.internalOkAll name (fun _ _ => (ctr32LentSpec F 1).keepsTrace))
    (hsym : lookup name bsslAeadText.symbols = some o) {off : Nat} (hc : blChk off name = true)
    (hw : bsslAeadText.wordAt off = 0x94000000#32) (hF : F ≤ 288)
    {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)} (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (io : IoBuf) (hio : IoGood io) (hlen : io.x.length < 2 ^ 64) (ro : Bool) (hsep : io.mode = .separate ro)
    (roK : Bool) (key nonce : List (BitVec 8)) (ctr c : BitVec 32)
    (hkl : key.length = 32) (hnl : nonce.length = 12) (t todo : Nat) (ht : t + todo ≤ io.x.length)
    (hpos : 0 < todo) (ht64 : t % 64 = 0) (hcb : c = ctr + BitVec.ofNat 32 (t / 64))
    (hc32 : c.toNat + (todo + 63) / 64 ≤ 2 ^ 32) (hlong : 32 ≤ todo ∨ t + todo = io.x.length)
    (Kp Cp : BitVec 64) (ko : Nat) (hks : KSlice io Kp key ko) (h0 : r 0#5 = io.out + BitVec.ofNat 64 t)
    (h1 : r 1#5 = io.inp + BitVec.ofNat 64 t) (h2 : (r 2#5).toNat = todo)
    (h3 : r 3#5 = Kp) (h4 : r 4#5 = Cp) (W : SepProp)
    (hm : m ⊨ IoAt io key nonce ctr t ∗ kRes true roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗
      memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W)
    (hcont : ∀ sf : State, Ret (P env.pl ex) (upd r 30#5 (env.pl.base + BitVec.ofNat 64 off + 4#64)) sp v sf → sf.trace = sb.trace →
      (sf.mem ⊨ IoAt io key nonce ctr (t + todo) ∗ kRes true roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  obtain ⟨hko, hKp, hkey⟩ := hks
  have bf : bytesIn false Cp (leN 4 c.toNat ++ nonce) = (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) := rfl
  -- the key reads as the input's bytes at offset `ko`
  have hR : Readable m io.inp io.x := ioAt_readable hsep (by omega) (Satisfies.of_eq hm (Q := IoAt io key nonce ctr t ∗
    (kRes true roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗ memRegion (sp - BitVec.ofNat 64 288) 288 ∗
      Lent env.pl ∗ W)) (by ac_rfl))
  have hRK : Readable m Kp key := by rw [hKp, hkey]; exact readable_take_drop hR ko 32
  have hkoff : ∀ i, i < 32 → Kp + BitVec.ofNat 64 i = io.inp + BitVec.ofNat 64 (ko + i) := by
    intro i _; rw [hKp, add_add_ofNat]
  -- the chunk
  have hb := ioTake_good (ioDrop io t) (ioDrop_good io hio t) todo
  have hbx : (ioTake (ioDrop io t) todo).x.length = todo := by simp [ioTake, ioDrop]; omega
  have hbo : (ioTake (ioDrop io t) todo).o.length = todo := by
    simp only [ioTake, ioDrop, List.length_take, List.length_drop]; have := hio.2; omega
  have hbi : (ioTake (ioDrop io t) todo).inp = io.inp + BitVec.ofNat 64 t := rfl
  have hm2 := chunk_before io hio key nonce ctr t todo ht F hF sp
    (kRes true roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗ Lent env.pl ∗ W)
    (Satisfies.of_eq hm (by ac_rfl))
  have hsepS : (ioDrop (ioDrop io t) todo).mode = .separate ro := hsep
  have hsepP : (ioTake io t).mode = .separate ro := hsep
  by_cases hkt : ko < t
  · -- lend the input before the chunk
    rw [post_sep hsepP] at hm2
    refine ctr_call_lent hI hsym hc hw hE hrun hal hCL (ioTake (ioDrop io t) todo) hb (by omega) roK false key
      nonce c hkl hnl (by rw [hbx]; exact hc32) Kp Cp (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2, hbx]) h3 h4
      (memRegion (sp - BitVec.ofNat 64 288) (288 - F) ∗ (ioDrop (ioDrop io t) todo).pre ∗
        ((ioTake io t).out ↦ₛ chacha20Encrypt key ctr nonce (io.x.take t)) ∗ kRes true roK Kp key ∗ W)
      io.inp (io.x.take t) ro (fun s hs => ?_) (Satisfies.of_eq hm2 (by simp only [ioTake]; rw [bf]; ac_rfl))
      fun sf hR' htt hs => ?_
    · rw [hbx, hbo]
      refine readInside_of_readable (by rw [hs]; exact hRK) fun i hi => ?_
      rw [hkl] at hi
      rw [hkoff i hi]
      by_cases hit : ko + i < t
      · refine ⟨(io.inp, (io.x.take t).length), by simp, ?_⟩
        show (io.inp + BitVec.ofNat 64 (ko + i) - io.inp).toNat < (io.x.take t).length
        rw [off_toNat0 _ _ (by omega), List.length_take_of_le (by omega)]; exact hit
      · refine ⟨(io.inp + BitVec.ofNat 64 t, todo), by simp only [List.mem_cons]; exact Or.inl rfl, ?_⟩
        show (io.inp + BitVec.ofNat 64 (ko + i) - (io.inp + BitVec.ofNat 64 t)).toNat < todo
        rw [off_toNat _ _ _ (by omega) (by omega)]; omega
    · refine hcont sf hR' htt ?_
      have h' := chunk_after io hio key nonce ctr c t todo ht ht64 hcb F hF sp
        (kRes true roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗ Lent env.pl ∗ W)
        (m := sf.mem) (by rw [post_sep hsepP]; simp only [ioTake] at hs ⊢; rw [bf] at hs; exact Satisfies.of_eq hs (by ac_rfl))
      exact Satisfies.of_eq h' (by ac_rfl)
  · -- lend the input after the chunk
    rw [pre_sep hsepS] at hm2
    have hSx : (ioDrop (ioDrop io t) todo).x.length = io.x.length - t - todo := by simp [ioDrop]; omega
    have hSi : (ioDrop (ioDrop io t) todo).inp = io.inp + BitVec.ofNat 64 (t + todo) := by
      simp only [ioDrop, add_add_ofNat]
    refine ctr_call_lent hI hsym hc hw hE hrun hal hCL (ioTake (ioDrop io t) todo) hb (by omega) roK false key
      nonce c hkl hnl (by rw [hbx]; exact hc32) Kp Cp (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2, hbx]) h3 h4
      (memRegion (sp - BitVec.ofNat 64 288) (288 - F) ∗
        (⌜True⌝ ∗ ((ioDrop (ioDrop io t) todo).out ↦ₛ (ioDrop (ioDrop io t) todo).o)) ∗
        (ioTake io t).post (chacha20Encrypt key ctr nonce (io.x.take t)) ∗ kRes true roK Kp key ∗ W)
      (ioDrop (ioDrop io t) todo).inp (ioDrop (ioDrop io t) todo).x ro (fun s hs => ?_)
      (Satisfies.of_eq hm2 (by rw [bf]; ac_rfl)) fun sf hR' htt hs => ?_
    · rw [hbx, hbo, hSx, hSi]
      refine readInside_of_readable (by rw [hs]; exact hRK) fun i hi => ?_
      rw [hkl] at hi
      rw [hkoff i hi]
      by_cases hit : ko + i < t + todo
      · refine ⟨(io.inp + BitVec.ofNat 64 t, todo), by simp only [List.mem_cons]; exact Or.inl rfl, ?_⟩
        show (io.inp + BitVec.ofNat 64 (ko + i) - (io.inp + BitVec.ofNat 64 t)).toNat < todo
        rw [off_toNat _ _ _ (by omega) (by omega)]; omega
      · refine ⟨(io.inp + BitVec.ofNat 64 (t + todo), io.x.length - t - todo), by simp, ?_⟩
        show (io.inp + BitVec.ofNat 64 (ko + i) - (io.inp + BitVec.ofNat 64 (t + todo))).toNat <
          io.x.length - t - todo
        rw [off_toNat _ _ _ (by omega) (by omega)]; omega
    · refine hcont sf hR' htt ?_
      have h' := chunk_after io hio key nonce ctr c t todo ht ht64 hcb F hF sp
        (kRes true roK Kp key ∗ (Cp ↦ₛ (leN 4 c.toNat ++ nonce)) ∗ Lent env.pl ∗ W)
        (m := sf.mem) (by rw [pre_sep hsepS]; rw [bf] at hs; exact Satisfies.of_eq hs (by ac_rfl))
      exact Satisfies.of_eq h' (by ac_rfl)

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: the chunk loop with the key read in place inside a separate input

`C20Loop.c20_loop` with the key at offset `ko` of a separate input (`KSlice`), each call through the
lent-region contract (`chunk_call_in`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)}

/-- The chunk loop, from the loop head at 4724. -/
theorem c20_loop_in {oN oV : Nat} {sT : State}
    (hN : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_nohw" (fun _ _ => (ctr32LentSpec 160 1).keepsTrace))
    (hsN : lookup "ChaCha20_ctr32_nohw" bsslAeadText.symbols = some oN)
    (hV : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_neon" (fun _ _ => (ctr32LentSpec 288 1).keepsTrace))
    (hsV : lookup "ChaCha20_ctr32_neon" bsslAeadText.symbols = some oV)
    (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex) (io : IoBuf) (hio : IoGood io) (hlen : io.x.length < 2 ^ 64)
    (roK : Bool) (key nonce : List (BitVec 8)) (ctr : BitVec 32) (hkl : key.length = 32)
    (hnl : nonce.length = 12) (Kp A sp : BitVec 64) (hal : sp &&& 0b1111#64 = 0#64) (ro : Bool) (hsep : io.mode = .separate ro) (ko : Nat)
    (hks : KSlice io Kp key ko)
    (g : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (W : SepProp) {Q : State → Prop}
    (K : ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
      (cb : List (BitVec 8)), sb.status = .Running → sb.trace = sT.trace → (P env.pl ex).CodeLoaded m → r 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64) →
      cb.length = 16 →
      (m ⊨ IoAt io key nonce ctr io.x.length ∗ kRes true roK Kp key ∗ ((A - 16#64) ↦ₛ cb) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 4768) r sp ps m v) Q) :
    ∀ (rem t : Nat) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128),
      sb.status = .Running → sb.trace = sT.trace → (P env.pl ex).CodeLoaded m → t + rem = io.x.length → 0 < rem → t % 64 = 0 →
      ctr + BitVec.ofNat 32 (t / 64) = 0#32 →
      r 24#5 = BitVec.ofNat 64 rem → r 23#5 = BitVec.ofNat 64 (2 ^ 38) →
      r 20#5 = io.out + BitVec.ofNat 64 t → r 21#5 = io.inp + BitVec.ofNat 64 t → r 19#5 = Kp →
      r 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64) →
      (m ⊨ IoAt io key nonce ctr t ∗ kRes true roK Kp key ∗
        ((A - 16#64) ↦ₛ (leN 4 (0#32 : BitVec 32).toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 4724) r sp ps m v) Q := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih => ?_
  intro t sb r ps m v hrun hTr hCL htr hpos ht64 hct h24 h23 h20 h21 h19 h29 hg hv hm
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  have hcpu : CpuHas cbits cpu := cpuHas_of hE.1
  have hr64 : rem < 2 ^ 64 := by omega
  have hrt : t < 2 ^ 64 := by omega
  -- the chunk length
  have htd : 0 < min rem (2 ^ 38) := by omega
  -- after the call (at 4704)
  have tail : ∀ (sb' : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128),
      sb'.status = .Running → sb'.trace = sT.trace → (P env.pl ex).CodeLoaded m' →
      r' 24#5 = BitVec.ofNat 64 rem → r' 22#5 = BitVec.ofNat 64 (min rem (2 ^ 38)) →
      r' 23#5 = BitVec.ofNat 64 (2 ^ 38) →
      r' 20#5 = io.out + BitVec.ofNat 64 t → r' 21#5 = io.inp + BitVec.ofNat 64 t → r' 19#5 = Kp →
      r' 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r' k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v' k).truncate 64 = (v0 k).truncate 64) →
      (m' ⊨ IoAt io key nonce ctr (t + min rem (2 ^ 38)) ∗ kRes true roK Kp key ∗
        ((A - 16#64) ↦ₛ (leN 4 (0#32 : BitVec 32).toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb' (env.pl.base + BitVec.ofNat 64 4704) r' sp ps' m' v') Q := by
    intro sb' r' ps' m' v' hrun' hTr' hCL' a24 a22 a23 a20 a21 a19 a29 ag av hm'
    have fD := fetch_block hP sl_c20D d_c20D (by decide) (by decide) r_c20D hCL'
    -- 4704: subs x24, x24, x22
    refine Reach.mk hrun' (fetchAt fD 0 4704 rfl rfl) ?_
    rw [ex_subs_reg 24#5 24#5 22#5 (by decide) (by decide) (by decide), pc4]
    -- 4708: add x21, x21, x22; 4712: add x20, x20, x22
    refine Reach.mk hrun' (fetchAt fD 1 4708 rfl rfl) ?_
    rw [ex_add_shift0 21#5 21#5 22#5 (by decide) (by decide) (by decide), pc4]
    refine Reach.mk hrun' (fetchAt fD 2 4712 rfl rfl) ?_
    rw [ex_add_shift0 20#5 20#5 22#5 (by decide) (by decide) (by decide), pc4]
    simp (disch := decide) only [upd_ne, upd_same]
    rw [a24, a22, a21, a20]
    -- 4716: str wzr, [x29, #-16]
    obtain ⟨cw, hm3⟩ := cell_zero (Satisfies.of_eq hm' (Q := ((A - 16#64) ↦ₛ
      (leN 4 (0#32 : BitVec 32).toNat ++ nonce)) ∗ (IoAt io key nonce ctr (t + min rem (2 ^ 38)) ∗
        kRes true roK Kp key ∗ memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W)) (by ac_rfl))
    refine Reach.mkC hrun' hCL' (fetchAt fD 3 4716 rfl rfl) fun hCL3 => ?_
    rw [ex_str32_un_xzr 29#5 (by decide) _
      (by simp (disch := decide) only [upd_ne]; rw [a29, fp16]; exact cw)] at hCL3 ⊢
    rw [pc4]
    simp (disch := decide) only [upd_ne, upd_same, mkS_mem] at hCL3 ⊢
    rw [a29, fp16] at hCL3 ⊢
    -- 4720: b.eq 4768
    have fD3 := fetch_block hP sl_c20D d_c20D (by decide) (by decide) r_c20D hCL3
    refine Reach.mk hrun' (fetchAt fD3 4 4720 rfl rfl) ?_
    rw [ex_bcond, eq_reg]
    by_cases heq : rem = min rem (2 ^ 38)
    · rw [if_pos (decide_eq_true (congrArg (BitVec.ofNat 64) heq)),
        show env.pl.base + BitVec.ofNat 64 4720 + 0x0000000000000030#64 = env.pl.base + BitVec.ofNat 64 4768 by
          rw [BitVec.add_assoc]; rfl]
      rw [show t + min rem (2 ^ 38) = io.x.length by omega] at hm3
      refine K sb' _ _ _ v' (leN 4 (0#32 : BitVec 32).toNat ++ nonce) hrun' hTr' hCL3 ?_ ?_ av (by simp [leN, hnl]) (Satisfies.of_eq hm3 (by ac_rfl))
      · simp (disch := decide) only [upd_ne]; exact a29
      · intro k h1 h2
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact ag k h1 h2
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact fun h => heq ((ofNat64_inj _ _ hr64 (by omega)).mp h)),
        pc4]
      have hcap : min rem (2 ^ 38) = 2 ^ 38 := by omega
      rw [hcap] at hm3 ⊢
      refine ih (rem - 2 ^ 38) (by omega) (t + 2 ^ 38) sb' _ _ _ v' hrun' hTr' hCL3 (by omega) (by omega)
        (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ av (Satisfies.of_eq hm3 (by ac_rfl))
      · rw [show (t + 2 ^ 38) / 64 = t / 64 + 2 ^ 32 by omega, ofNat32_wrap, hct]
      · simp (disch := decide) only [upd_ne, upd_same]
        exact sub_ofNat64 _ _ (by omega) hr64
      · simp (disch := decide) only [upd_ne]; exact a23
      · simp (disch := decide) only [upd_ne, upd_same]; rw [add_add_ofNat]
      · simp (disch := decide) only [upd_ne, upd_same]; rw [add_add_ofNat]
      · simp (disch := decide) only [upd_ne]; exact a19
      · simp (disch := decide) only [upd_ne]; exact a29
      · intro k h1 h2
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact ag k h1 h2
  -- the loop head
  have fD := fetch_block hP sl_c20D d_c20D (by decide) (by decide) r_c20D hCL
  -- 4724: cmp x24, x23; sub x4, x29, #16; mov x0, x20; csel x22, x24, x23, cc
  refine Reach.mk hrun (fetchAt fD 5 4724 rfl rfl) ?_
  rw [ex_cmp_reg 24#5 23#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 6 4728 rfl rfl) ?_
  rw [ex_sub_imm 4#5 29#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 7 4732 rfl rfl) ?_
  rw [ex_mov 0#5 20#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 8 4736 rfl rfl) ?_
  rw [ex_csel .CC 22#5 24#5 23#5 (by decide) (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h24, h23, sel_cap rem hr64]
  -- mov x1, x21; mov x3, x19; mov x2, x22; cmp x24, #192; b.cc 4700
  refine Reach.mk hrun (fetchAt fD 9 4740 rfl rfl) ?_
  rw [ex_mov 1#5 21#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 10 4744 rfl rfl) ?_
  rw [ex_mov 3#5 19#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 11 4748 rfl rfl) ?_
  rw [ex_mov 2#5 22#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 12 4752 rfl rfl) ?_
  rw [ex_cmp_imm 24#5 (by decide), pc4]
  refine Reach.mk hrun (fetchAt fD 13 4756 rfl rfl) ?_
  rw [ex_bcond]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h29, h20, h21, h19, imm16]
  have hct' : (0#32 : BitVec 32) = ctr + BitVec.ofNat 32 (t / 64) := hct.symm
  have hc32 : (0#32 : BitVec 32).toNat + (min rem (2 ^ 38) + 63) / 64 ≤ 2 ^ 32 := by
    simp only [BitVec.toNat_zero]; omega
  have hrem2 : (BitVec.ofNat 64 (min rem (2 ^ 38))).toNat = min rem (2 ^ 38) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split
  · -- 4700: bl ChaCha20_ctr32_nohw
    rw [show env.pl.base + BitVec.ofNat 64 4756 + 0xffffffffffffffc8#64 = env.pl.base + BitVec.ofNat 64 4700 by
      rw [BitVec.add_assoc]; rfl]
    refine chunk_call_in hN hsN (off := 4700) (by decide +kernel) (by decide +kernel) (by norm_num) hE hrun hal hCL
      io hio hlen ro hsep roK key nonce ctr 0#32 hkl hnl t (min rem (2 ^ 38)) (by omega) htd ht64 hct' hc32 (by omega)
      Kp (A - 16#64) ko hks ?_ ?_ ?_ ?_ ?_ W hm fun sf hR htt hs => ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · exact hrem2
    · refine Reach.congr (mkS_self sf) ?_
      rw [hR.pc, upd_same, pc4, hR.sp]
      have k24 := hR.kept 24#5 (by decide) (by decide)
      have k22 := hR.kept 22#5 (by decide) (by decide)
      have k23 := hR.kept 23#5 (by decide) (by decide)
      have k20 := hR.kept 20#5 (by decide) (by decide)
      have k21 := hR.kept 21#5 (by decide) (by decide)
      have k19 := hR.kept 19#5 (by decide) (by decide)
      have k29 := hR.kept 29#5 (by decide) (by decide)
      simp (disch := decide) only [upd_ne, upd_same] at k24 k22 k23 k20 k21 k19 k29
      refine tail sf _ _ _ _ hR.running (htt.trans hTr) hR.code (by rw [k24, h24]) k22 (by rw [k23, h23]) (by rw [k20, h20])
        (by rw [k21, h21]) (by rw [k19, h19]) (by rw [k29, h29]) ?_ ?_ hs
      · intro k h1 h2
        rw [hR.kept k (by omega) (by omega)]
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact hg k h1 h2
      · intro k h1 h2
        rw [hR.vkept k h1 h2]; exact hv k h1 h2
  · -- 4760: bl ChaCha20_ctr32_neon
    rw [pc4]
    refine chunk_call_in hV hsV (off := 4760) (by decide +kernel) (by decide +kernel) (by norm_num) hE hrun hal hCL
      io hio hlen ro hsep roK key nonce ctr 0#32 hkl hnl t (min rem (2 ^ 38)) (by omega) htd ht64 hct' hc32 (by omega)
      Kp (A - 16#64) ko hks ?_ ?_ ?_ ?_ ?_ W hm fun sf hR htt hs => ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · exact hrem2
    · refine Reach.congr (mkS_self sf) ?_
      rw [hR.pc, upd_same, pc4, hR.sp]
      -- 4764: b 4704
      have fE := fetch_block hP sl_c20E d_c20E (by decide) (by decide) r_c20E hR.code
      refine Reach.mk hR.running (fetchAt fE 0 4764 rfl rfl) ?_
      rw [ex_b, show env.pl.base + BitVec.ofNat 64 4764 + 0xffffffffffffffc4#64 = env.pl.base + BitVec.ofNat 64 4704 by
        rw [BitVec.add_assoc]; rfl]
      have k24 := hR.kept 24#5 (by decide) (by decide)
      have k22 := hR.kept 22#5 (by decide) (by decide)
      have k23 := hR.kept 23#5 (by decide) (by decide)
      have k20 := hR.kept 20#5 (by decide) (by decide)
      have k21 := hR.kept 21#5 (by decide) (by decide)
      have k19 := hR.kept 19#5 (by decide) (by decide)
      have k29 := hR.kept 29#5 (by decide) (by decide)
      simp (disch := decide) only [upd_ne, upd_same] at k24 k22 k23 k20 k21 k19 k29
      refine tail sf _ _ _ _ hR.running (htt.trans hTr) hR.code (by rw [k24, h24]) k22 (by rw [k23, h23]) (by rw [k20, h20])
        (by rw [k21, h21]) (by rw [k19, h19]) (by rw [k29, h29]) ?_ ?_ hs
      · intro k h1 h2
        rw [hR.kept k (by omega) (by omega)]
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact hg k h1 h2
      · intro k h1 h2
        rw [hR.vkept k h1 h2]; exact hv k h1 h2

end

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20`: an aligned key read in place inside a separate input, with a counter wrap

The kernel is called on more than one chunk. Each call lends the part of the input outside its chunk in
which the rest of the key lies (the kernels' lent-region contract `ctr32LentSpec`): the input before the
chunk when the key starts before it, the input after it otherwise. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)}

/-- From the `cbz` at 4608 to the epilogue, the key read in place inside a separate input, with a
counter wrap. -/
theorem c20_first_wrap_keyin {oN oV : Nat} {sT : State}
    (hN : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_nohw" (fun _ _ => (ctr32LentSpec 160 1).keepsTrace))
    (hsN : lookup "ChaCha20_ctr32_nohw" bsslAeadText.symbols = some oN)
    (hV : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_neon" (fun _ _ => (ctr32LentSpec 288 1).keepsTrace))
    (hsV : lookup "ChaCha20_ctr32_neon" bsslAeadText.symbols = some oV)
    (hE : AeadNoLeaksBoringssl.EnvOk cpu env ex) (io : IoBuf) (hio : IoGood io) (hlen : io.x.length < 2 ^ 64)
    (roK : Bool) (key nonce : List (BitVec 8)) (ctr : BitVec 32) (hkl : key.length = 32)
    (hnl : nonce.length = 12) (Kp A sp : BitVec 64) (hal : sp &&& 0b1111#64 = 0#64)
    (g : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (W : SepProp) {Q : State → Prop}
    (K : ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
      (cb : List (BitVec 8)), sb.status = .Running → sb.trace = sT.trace → (P env.pl ex).CodeLoaded m → r 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64) →
      cb.length = 16 →
      (m ⊨ IoAt io key nonce ctr io.x.length ∗ kRes true roK Kp key ∗ ((A - 16#64) ↦ₛ cb) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 4768) r sp ps m v) Q)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hrun : sb.status = .Running) (hTr : sb.trace = sT.trace) (hCL : (P env.pl ex).CodeLoaded m)
    (h22 : r 22#5 = BitVec.ofNat 64 io.x.length) (h5 : lo32 (r 5#5) = ctr)
    (h20 : r 20#5 = io.out) (h21 : r 21#5 = io.inp) (h19 : r 19#5 = Kp) (h29 : r 29#5 = A)
    (hg : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = g k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64)
    (hwrap : 2 ^ 38 - 64 * ctr.toNat < io.x.length) (ro : Bool) (hsep : io.mode = .separate ro)
    (hki : ∀ s : State, s.mem = m → ReadInside s Kp key [(io.inp, io.x.length)])
    (hm : m ⊨ IoAt io key nonce ctr 0 ∗ kRes true roK Kp key ∗ ((A - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 4608) r sp ps m v) Q := by
  -- the key is the input's 32 bytes at offset `ko`
  have hc0 := ctr.isLt
  have hR0 : Readable m io.inp io.x := ioAt_readable hsep (Nat.zero_le _) (Satisfies.of_eq hm
    (Q := IoAt io key nonce ctr 0 ∗ (kRes true roK Kp key ∗ ((A - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗
      memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W)) (by ac_rfl))
  have hri := hki (mkS sb 0#64 r sp ps m v) rfl
  generalize hko : (Kp - io.inp).toNat = ko
  have hoff : ∀ i, i < 32 → (Kp + BitVec.ofNat 64 i - io.inp).toNat = (ko + i) % 2 ^ 64 := by
    intro i hi
    rw [← hko]
    have := Kp.isLt; have := io.inp.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hin : ∀ i, i < 32 → (ko + i) % 2 ^ 64 < io.x.length := by
    intro i hi
    obtain ⟨rr, hrr, hrin⟩ := hri.2 i (by rw [hkl]; exact hi)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hrr
    subst hrr
    have := hrin
    unfold InRegion at this
    rw [hoff i hi] at this
    exact this
  have hko32 : ko + 32 ≤ io.x.length := by
    have hk0 := hko ▸ (Kp - io.inp).isLt
    by_cases hw : ko + 31 < 2 ^ 64
    · have := hin 31 (by norm_num); rw [Nat.mod_eq_of_lt hw] at this; omega
    · have := hin (2 ^ 64 - 1 - ko) (by omega)
      rw [show ko + (2 ^ 64 - 1 - ko) = 2 ^ 64 - 1 by omega, Nat.mod_eq_of_lt (by norm_num)] at this
      omega
  have hKp : Kp = io.inp + BitVec.ofNat 64 ko := by
    rw [← hko]
    apply BitVec.eq_of_toNat_eq
    have := Kp.isLt; have := io.inp.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hkey : key = (io.x.drop ko).take 32 := by
    have e1 := hri.1
    simp only [mkS_mem] at e1
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    have h3 := kreadBytes_getElem m key.length Kp i h1
    have h4 : key[i] = (m.readBytes Kp key.length)[i]'(by rw [kreadBytes_length]; exact h1) :=
      List.getElem_of_eq e1.symm h1
    rw [h4, h3, hKp, add_add_ofNat, (hR0 (ko + i) (by omega)).1]
    simp
  have hks : KSlice io Kp key ko := ⟨hko32, hKp, hkey⟩
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  have hcpu : CpuHas cbits cpu := cpuHas_of hE.1
  have hc := ctr.isLt
  have hcl : (leN 4 ctr.toNat ++ nonce).length = 16 := by simp [leN, hnl]
  have fA := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL
  -- 4608: cbz x22, 4768
  refine Reach.mk hrun (fetchAt fA 28 4608 rfl rfl) ?_
  rw [ex_cbz 22#5 (by decide), h22]
  by_cases hz : io.x.length = 0
  · rw [if_pos (by rw [hz]), show env.pl.base + BitVec.ofNat 64 4608 + 0x00000000000000a0#64 =
      env.pl.base + BitVec.ofNat 64 4768 by rw [BitVec.add_assoc]; rfl]
    rw [show (0 : Nat) = io.x.length by omega] at hm
    exact K sb r ps m v _ hrun hTr hCL h29 hg hv hcl hm
  rw [if_neg (fun h => hz ((ofNat64_inj _ _ hlen (by norm_num)).mp h)), pc4]
  -- the first chunk's length
  have hcapc : 2 ^ 38 - 64 * ctr.toNat < 2 ^ 64 := by omega
  have htd : 0 < min io.x.length (2 ^ 38 - 64 * ctr.toNat) := by omega
  -- 4612: mov w8, w5; movz x9, #0x40, lsl 32; sub x4, x29, #16; sub x8, x9, x8, lsl 6
  refine Reach.mk hrun (fetchAt fA 29 4612 rfl rfl) ?_
  rw [ex_movw 8#5 5#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 30 4616 rfl rfl) ?_
  rw [ex_movz64_32 9#5 (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 31 4620 rfl rfl) ?_
  rw [ex_sub_imm 4#5 29#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 32 4624 rfl rfl) ?_
  rw [ex_sub_lsl 8#5 9#5 8#5 (by decide) (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h5, cap_eq, cap_sub]
  -- mov x0, x20; mov x1, x21; mov x3, x19; cmp x8, x22; csel x23, x8, x22, cc; mov x2, x23
  refine Reach.mk hrun (fetchAt fA 33 4628 rfl rfl) ?_
  rw [ex_mov 0#5 20#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 34 4632 rfl rfl) ?_
  rw [ex_mov 1#5 21#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 35 4636 rfl rfl) ?_
  rw [ex_mov 3#5 19#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 36 4640 rfl rfl) ?_
  rw [ex_cmp_reg 8#5 22#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 37 4644 rfl rfl) ?_
  rw [ex_csel .CC 23#5 8#5 22#5 (by decide) (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h22, sel_min _ _ hcapc hlen, Nat.min_comm]
  refine Reach.mk hrun (fetchAt fA 38 4648 rfl rfl) ?_
  rw [ex_mov 2#5 23#5 (by decide) (by decide), pc4]
  -- cmp x23, #192; b.cs 4668
  refine Reach.mk hrun (fetchAt fA 39 4652 rfl rfl) ?_
  rw [ex_cmp_imm 23#5 (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA 40 4656 rfl rfl) ?_
  rw [ex_bcond]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [h29, h20, h21, h19, imm16]
  generalize htd' : min io.x.length (2 ^ 38 - 64 * ctr.toNat) = todo at htd ⊢
  have hcb : ctr = ctr + BitVec.ofNat 32 (0 / 64) := by simp
  have hc32 : ctr.toNat + (todo + 63) / 64 ≤ 2 ^ 32 := by omega
  have hrem2 : (BitVec.ofNat 64 todo).toNat = todo := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- after the call, at 4672
  have tail : ∀ (sb' : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128),
      sb'.status = .Running → sb'.trace = sT.trace → (P env.pl ex).CodeLoaded m' →
      r' 22#5 = BitVec.ofNat 64 io.x.length → r' 23#5 = BitVec.ofNat 64 todo →
      r' 20#5 = io.out → r' 21#5 = io.inp → r' 19#5 = Kp → r' 29#5 = A →
      (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r' k = g k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v' k).truncate 64 = (v0 k).truncate 64) →
      (m' ⊨ IoAt io key nonce ctr (0 + todo) ∗ kRes true roK Kp key ∗
        ((A - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗
        memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
      Reach cpu (P env.pl ex) (mkS sb' (env.pl.base + BitVec.ofNat 64 4672) r' sp ps' m' v') Q := by
    intro sb' r' ps' m' v' hrun' hTr' hCL' a22 a23 a20 a21 a19 a29 ag av hm'
    have fC := fetch_block hP sl_c20C d_c20C (by decide) (by decide) r_c20C hCL'
    -- 4672: subs x24, x22, x23
    refine Reach.mk hrun' (fetchAt fC 0 4672 rfl rfl) ?_
    rw [ex_subs_reg 24#5 22#5 23#5 (by decide) (by decide) (by decide), pc4]
    rw [a22, a23]
    -- 4676: str wzr, [x29, #-16]
    obtain ⟨cw, hm3⟩ := cell_zero (Satisfies.of_eq hm' (Q := ((A - 16#64) ↦ₛ
      (leN 4 ctr.toNat ++ nonce)) ∗ (IoAt io key nonce ctr (0 + todo) ∗
        kRes true roK Kp key ∗ memRegion (sp - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W)) (by ac_rfl))
    refine Reach.mkC hrun' hCL' (fetchAt fC 1 4676 rfl rfl) fun hCL3 => ?_
    rw [ex_str32_un_xzr 29#5 (by decide) _
      (by simp (disch := decide) only [upd_ne]; rw [a29, fp16]; exact cw)] at hCL3 ⊢
    rw [pc4]
    simp (disch := decide) only [upd_ne, mkS_mem] at hCL3 ⊢
    rw [a29, fp16] at hCL3 ⊢
    have fC3 := fetch_block hP sl_c20C d_c20C (by decide) (by decide) r_c20C hCL3
    -- 4680: b.eq 4768
    refine Reach.mk hrun' (fetchAt fC3 2 4680 rfl rfl) ?_
    rw [ex_bcond, eq_reg]
    rw [Nat.zero_add] at hm3
    by_cases heq : io.x.length = todo
    · rw [if_pos (decide_eq_true (congrArg (BitVec.ofNat 64) heq)),
        show env.pl.base + BitVec.ofNat 64 4680 + 0x0000000000000058#64 = env.pl.base + BitVec.ofNat 64 4768 by
          rw [BitVec.add_assoc]; rfl]
      rw [← heq] at hm3
      refine K sb' _ _ _ v' (leN 4 (0#32 : BitVec 32).toNat ++ nonce) hrun' hTr' hCL3 ?_ ?_ av (by simp [leN, hnl])
        (Satisfies.of_eq hm3 (by ac_rfl))
      · simp (disch := decide) only [upd_ne]; exact a29
      · intro k h1 h2
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact ag k h1 h2
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact fun h => heq ((ofNat64_inj _ _ hlen (by omega)).mp h)),
        pc4]
      have hcap : todo = 2 ^ 38 - 64 * ctr.toNat := by omega
      -- add x21, x21, x23; add x20, x20, x23; movz x23, #0x40, lsl 32; b 4724
      refine Reach.mk hrun' (fetchAt fC3 3 4684 rfl rfl) ?_
      rw [ex_add_shift0 21#5 21#5 23#5 (by decide) (by decide) (by decide), pc4]
      refine Reach.mk hrun' (fetchAt fC3 4 4688 rfl rfl) ?_
      rw [ex_add_shift0 20#5 20#5 23#5 (by decide) (by decide) (by decide), pc4]
      refine Reach.mk hrun' (fetchAt fC3 5 4692 rfl rfl) ?_
      rw [ex_movz64_32 23#5 (by decide), pc4]
      refine Reach.mk hrun' (fetchAt fC3 6 4696 rfl rfl) ?_
      rw [ex_b, show env.pl.base + BitVec.ofNat 64 4696 + 0x000000000000001c#64 = env.pl.base + BitVec.ofNat 64 4724 by
          rw [BitVec.add_assoc]; rfl]
      refine c20_loop_in hN hsN hV hsV hE io hio hlen roK key nonce ctr hkl hnl Kp A sp hal ro hsep ko hks g v0 W K
        (io.x.length - todo) todo sb' _ _ _ v' hrun' hTr' hCL3 (by omega) (by omega) (by rw [hcap]; omega)
        (by rw [hcap]; exact ctr_wrap ctr) ?_ ?_ ?_ ?_ ?_ ?_ ?_ av (Satisfies.of_eq hm3 (by ac_rfl))
      all_goals try simp (disch := decide) only [upd_ne, upd_same]
      · exact sub_ofNat64 _ _ (by omega) hlen
      · exact cap_eq
      · rw [a20, a23]
      · rw [a21, a23]
      · exact a19
      · exact a29
      · intro k h1 h2
        rw [upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2),
          upd_ne _ _ (by rintro rfl; simp at h1 h2), upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact ag k h1 h2
  split
  · -- 4668: bl ChaCha20_ctr32_neon
    rw [show env.pl.base + BitVec.ofNat 64 4656 + 0x000000000000000c#64 = env.pl.base + BitVec.ofNat 64 4668 by
      rw [BitVec.add_assoc]; rfl]
    refine chunk_call_in hV hsV (off := 4668) (by decide +kernel) (by decide +kernel) (by norm_num) hE hrun hal hCL
      io hio hlen ro hsep roK key nonce ctr ctr hkl hnl 0 todo (by omega) htd (by norm_num) hcb hc32 (by omega)
      Kp (A - 16#64) ko hks ?_ ?_ ?_ ?_ ?_ W hm fun sf hR htt hs => ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · simp
    · simp
    · exact hrem2
    · refine Reach.congr (mkS_self sf) ?_
      rw [hR.pc, upd_same, pc4, hR.sp]
      have k22 := hR.kept 22#5 (by decide) (by decide)
      have k23 := hR.kept 23#5 (by decide) (by decide)
      have k20 := hR.kept 20#5 (by decide) (by decide)
      have k21 := hR.kept 21#5 (by decide) (by decide)
      have k19 := hR.kept 19#5 (by decide) (by decide)
      have k29 := hR.kept 29#5 (by decide) (by decide)
      simp (disch := decide) only [upd_ne, upd_same] at k22 k23 k20 k21 k19 k29
      refine tail sf _ _ _ _ hR.running (htt.trans hTr) hR.code (by rw [k22, h22]) k23 (by rw [k20, h20])
        (by rw [k21, h21]) (by rw [k19, h19]) (by rw [k29, h29]) ?_ ?_ hs
      · intro k h1 h2
        rw [hR.kept k (by omega) (by omega)]
        repeat rw [upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact hg k h1 h2
      · intro k h1 h2
        rw [hR.vkept k h1 h2]; exact hv k h1 h2
  · -- 4660: bl ChaCha20_ctr32_nohw
    rw [pc4]
    refine chunk_call_in hN hsN (off := 4660) (by decide +kernel) (by decide +kernel) (by norm_num) hE hrun hal hCL
      io hio hlen ro hsep roK key nonce ctr ctr hkl hnl 0 todo (by omega) htd (by norm_num) hcb hc32 (by omega)
      Kp (A - 16#64) ko hks ?_ ?_ ?_ ?_ ?_ W hm fun sf hR htt hs => ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · simp
    · simp
    · exact hrem2
    · refine Reach.congr (mkS_self sf) ?_
      rw [hR.pc, upd_same, pc4, hR.sp]
      -- 4664: b 4672
      have fB := fetch_block hP sl_c20B d_c20B (by decide) (by decide) r_c20B hR.code
      refine Reach.mk hR.running (fetchAt fB 0 4664 rfl rfl) ?_
      rw [ex_b, show env.pl.base + BitVec.ofNat 64 4664 + 0x0000000000000008#64 = env.pl.base + BitVec.ofNat 64 4672 by
        rw [BitVec.add_assoc]; rfl]
      have k22 := hR.kept 22#5 (by decide) (by decide)
      have k23 := hR.kept 23#5 (by decide) (by decide)
      have k20 := hR.kept 20#5 (by decide) (by decide)
      have k21 := hR.kept 21#5 (by decide) (by decide)
      have k19 := hR.kept 19#5 (by decide) (by decide)
      have k29 := hR.kept 29#5 (by decide) (by decide)
      simp (disch := decide) only [upd_ne, upd_same] at k22 k23 k20 k21 k19 k29
      refine tail sf _ _ _ _ hR.running (htt.trans hTr) hR.code (by rw [k22, h22]) k23 (by rw [k20, h20])
        (by rw [k21, h21]) (by rw [k19, h19]) (by rw [k29, h29]) ?_ ?_ hs
      · intro k h1 h2
        rw [hR.kept k (by omega) (by omega)]
        repeat rw [upd_ne _ _ (by rintro rfl; simp at h1 h2)]
        exact hg k h1 h2
      · intro k h1 h2
        rw [hR.vkept k h1 h2]; exact hv k h1 h2


end

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_chacha_20` (text offset 4496): entry, prologue, the two key paths -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem pair_step {m : Memory} {D Rem G : SepProp} {a b : BitVec 64}
    (h : m ⊨ D ∗ (memRegion a 8 ∗ memRegion b 8 ∗ Rem) ∗ G) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      ((m.write64 a x).write64 b y ⊨ (D ∗ ((a ↦₆₄ x) ∗ (b ↦₆₄ y))) ∗ Rem ∗ G) := by
  obtain ⟨c1, c2, h2⟩ := pair_write (Satisfies.of_eq h (Q := memRegion a 8 ∗ memRegion b 8 ∗ (D ∗ Rem ∗ G))
    (by ac_rfl)) x y
  exact ⟨c1, c2, Satisfies.of_eq h2 (by ac_rfl)⟩

theorem lo32_reg (s : State) (k : BitVec 5) (hk : k ≠ 31#5) :
    s.readReg32 (.gpr k) = lo32 (s.regs.regs k) := by
  simp [State.readReg32, State.readReg64, RegFile.read, hk]

section
variable {cpu : V2.Cpu} {env : AeadNoLeaksBoringssl.LibEnv} {ex : String → Option (State → State)}

set_option maxHeartbeats 16000000 in
theorem c20_ok
    (hN : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_nohw" (fun _ _ => (ctr32LentSpec (fr "ChaCha20_ctr32_nohw") 1).keepsTrace))
    (hV : AeadNoLeaksBoringssl.internalOkAll "ChaCha20_ctr32_neon" (fun _ _ => (ctr32LentSpec (fr "ChaCha20_ctr32_neon") 1).keepsTrace)) :
    AeadNoLeaksBoringssl.internalOkAll "CRYPTO_chacha_20" (fun _ _ => (chacha20Spec (AeadNoLeaksBoringssl.fr "CRYPTO_chacha_20")).keepsTrace) := by
  have hN2 := ctr32_of_lent hN
  have hV2 := ctr32_of_lent hV
  have hsN : lookup "ChaCha20_ctr32_nohw" bsslAeadText.symbols = some 21856 := by decide +kernel
  have hsV : lookup "ChaCha20_ctr32_neon" bsslAeadText.symbols = some 22752 := by decide +kernel
  refine internalOkAll_ofT 4496 (by decide +kernel) (by decide +kernel)
    (codeOkAll_ofT fun cpu env ex g R s0 he => ?_)
  obtain ⟨hE, hpc, hrun, hpre, hal, hCL⟩ := he
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  have hcpu : CpuHas cbits cpu := cpuHas_of hE.1
  obtain ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ := g
  simp only [Spec.keepsTrace, chacha20Spec, show AeadNoLeaksBoringssl.fr "CRYPTO_chacha_20" = 400 from rfl] at hpre
  simp only [show AeadNoLeaksBoringssl.fr "CRYPTO_chacha_20" = 400 from rfl]
  generalize hX0 : s0.readReg64 .x0 = X0 at hpre ⊢
  generalize hX1 : s0.readReg64 .x1 = X1 at hpre ⊢
  generalize hX2 : s0.readReg64 .x2 = X2 at hpre ⊢
  generalize hX3 : s0.readReg64 .x3 = X3 at hpre ⊢
  generalize hX4 : s0.readReg64 .x4 = X4 at hpre ⊢
  have e0 : s0.regs.regs 0#5 = X0 := by rw [← hX0]; exact (readGpr_eq s0 0#5 (by decide)).symm
  have e1 : s0.regs.regs 1#5 = X1 := by rw [← hX1]; exact (readGpr_eq s0 1#5 (by decide)).symm
  have e2 : s0.regs.regs 2#5 = X2 := by rw [← hX2]; exact (readGpr_eq s0 2#5 (by decide)).symm
  have e3 : s0.regs.regs 3#5 = X3 := by rw [← hX3]; exact (readGpr_eq s0 3#5 (by decide)).symm
  have e4 : s0.regs.regs 4#5 = X4 := by rw [← hX4]; exact (readGpr_eq s0 4#5 (by decide)).symm
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hna, hkl, hnl, hol, hx2, h5, hinp, hout⟩, hpre⟩ := hpre
  have hio : IoGood io := ⟨hna, hol⟩
  -- the key and the nonce clauses: facts read inside the buffers, and the resources given back
  obtain ⟨hRI, hpre⟩ := keyPre_split (Satisfies.of_eq hpre
    (Q := ChachaG.keyPre ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ s0 X3 ∗
      (argPre (if nonceIn then .inside else .own roC) s0
        (ChachaG.bufRegions ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩) X4 nonce ∗
        (io.pre ∗ frame s0 400 ∗ Lent env.pl ∗ R))) (by ac_rfl))
  rw [keyPost_eq] at hpre
  have hpre' := Satisfies.of_eq hpre (Q := argPre (if nonceIn then .inside else .own roC) s0
        (ChachaG.bufRegions ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩) X4 nonce ∗
        (kRes keyIn roK X3 key ∗ io.pre ∗ frame s0 400 ∗ Lent env.pl ∗ R)) (by ac_rfl)
  obtain ⟨hNI, hpre⟩ := argPre_split hpre'
  clear hpre'
  generalize hKP : kRes keyIn roK X3 key = KP at hpre
  generalize hNP : argPost (if nonceIn then .inside else .own roC) X4 nonce = NP at hpre
  have hpio : s0.mem ⊨ io.pre ∗ (NP ∗ KP ∗ frame s0 400 ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hpre (by ac_rfl)
  have hlen : io.x.length < 2 ^ 64 := by rw [← hx2]; exact X2.isLt
  have hxl : X2 = BitVec.ofNat 64 io.x.length := by
    apply BitVec.eq_of_toNat_eq; rw [hx2]; simp; omega
  have hc5 : lo32 (s0.regs.regs 5#5) = ctr := by rw [← h5, lo32_reg s0 5#5 (by decide)]
  -- the frame
  have hal1 := al16_sub s0.sp 112 (by decide) (by decide) hal
  generalize hS : s0.sp - BitVec.ofNat 64 112 = S at hal1
  have hS' : s0.sp - 112#64 = S := hS
  have hfr : frame s0 400 = memRegion (S - 288#64) 400 := by
    rw [frame_eq, ← hS]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  rw [hfr] at hpre
  have hm0 := sat_sep_mono (Satisfies.of_eq hpre (Q := memRegion (S - 288#64) 400 ∗ (io.pre ∗
    KP ∗ NP ∗ Lent env.pl ∗ R)) (by ac_rfl)) (frame_cut S)
  have hm1 := sat_sep_mono (Satisfies.of_eq hm0 (Q := memRegion (S + 48#64) 64 ∗ (memRegion (S + 32#64) 16 ∗
    memRegion (S - 288#64) 288 ∗ memRegion S 32 ∗ io.pre ∗ KP ∗ NP ∗
    Lent env.pl ∗ R)) (by ac_rfl)) (cells_cut S)
  have hm2 := sat_sep_mono (Satisfies.of_eq hm1 (Q := memRegion (S + 32#64) 16 ∗
    ((memRegion (S + 48#64) 8 ∗ memRegion (S + 56#64) 8 ∗ memRegion (S + 64#64) 8 ∗ memRegion (S + 72#64) 8 ∗
      memRegion (S + 80#64) 8 ∗ memRegion (S + 88#64) 8 ∗ memRegion (S + 96#64) 8 ∗ memRegion (S + 104#64) 8) ∗
    memRegion (S - 288#64) 288 ∗ memRegion S 32 ∗ io.pre ∗ KP ∗ NP ∗
    Lent env.pl ∗ R)) (by ac_rfl)) (cb_cut (S + 32#64))
  generalize hG : memRegion (S - 288#64) 288 ∗ memRegion S 32 ∗ io.pre ∗ KP ∗
    NP ∗ Lent env.pl ∗ R = G at hm2
  have hm3 : s0.mem ⊨ emp ∗ (memRegion (S + 48#64) 8 ∗ memRegion (S + 56#64) 8 ∗ memRegion (S + 80#64) 8 ∗
      memRegion (S + 88#64) 8 ∗ memRegion (S + 96#64) 8 ∗ memRegion (S + 104#64) 8 ∗ memRegion (S + 64#64) 8 ∗
      memRegion (S + 72#64) 8 ∗ memRegion (S + 32#64) 4 ∗ memRegion (S + 32#64 + 4#64) 8 ∗
      memRegion (S + 32#64 + 12#64) 4) ∗ G := by
    rw [emp_sepConj]; exact Satisfies.of_eq hm2 (by ac_rfl)
  -- the nonce
  have hN0 : Readable s0.mem X4 nonce := by
    cases nonceIn
    · have e : NP = bytesIn roC X4 nonce := by rw [← hNP]; rfl
      subst e
      exact readable_of_bytesIn (Satisfies.of_eq hpre
        (Q := bytesIn roC X4 nonce ∗ (io.pre ∗ KP ∗ memRegion (S - 288#64) 400 ∗ Lent env.pl ∗ R)) (by ac_rfl))
    · exact arg_readable hna hol (hNI rfl) hpio hpio
  have cN := canRead_slice hN0
  have hs : s0 = mkS s0 (env.pl.base + BitVec.ofNat 64 4496) s0.regs.regs s0.sp s0.pstate s0.mem
      s0.vregs.regs := by rw [← hpc]; exact (mkS_self s0).symm
  refine Reach.congr hs.symm ?_
  have fA := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL
  -- 4496: sub sp, sp, #112; ldr x8, [x4]; ldr w9, [x4, #8]; ands xzr, x3, #3
  refine Reach.mk hrun (fetchAt fA 0 4496 rfl rfl) ?_
  rw [ex_subsp, pc4, show (0x070#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 112 from rfl, hS]
  refine Reach.mk hrun (fetchAt fA 1 4500 rfl rfl) ?_
  rw [ex_ldr64_gpr 8#5 4#5 (by decide) (by decide) _ (by rw [e4]; exact cN 0 8 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fA 2 4504 rfl rfl) ?_
  rw [ex_ldr32_gpr 9#5 4#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [e4]; exact cN 8 4 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fA 3 4508 rfl rfl) ?_
  rw [ex_ands_imm_xzr 3#5 (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  rw [e4]
  -- 4512: stp x29, x30, [sp, #48]; add x29, sp, #48
  obtain ⟨c1, c2, hm4⟩ := pair_step hm3 (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  refine Reach.mkC hrun hCL (fetchAt fA 4 4512 rfl rfl) fun hCL4 => ?_
  rw [ex_stp64_sp 29#5 30#5 (by decide) (by decide) _ hal1 c1
    (by rw [show S + 48#64 + 8#64 = S + 56#64 by rw [BitVec.add_assoc]; rfl]; exact c2),
    show S + 48#64 + 8#64 = S + 56#64 by rw [BitVec.add_assoc]; rfl] at hCL4 ⊢
  simp (disch := decide) only [upd_ne, mkS_mem] at hCL4 ⊢
  rw [pc4]
  generalize hM4 : (s0.mem.write64 (S + 48#64) (s0.regs.regs 29#5)).write64 (S + 56#64) (s0.regs.regs 30#5) = m4
    at hm4 hCL4 ⊢
  have fA4 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL4
  refine Reach.mk hrun (fetchAt fA4 5 4516 rfl rfl) ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pc4, show (0x030#12 : BitVec 12).zeroExtend 64 = 48#64 from rfl]
  -- 4520: stp x22, x21, [sp, #80]; mov x22, x2; mov x21, x1
  obtain ⟨c3, c4, hm5⟩ := pair_step hm4 (s0.regs.regs 22#5) (s0.regs.regs 21#5)
  refine Reach.mkC hrun hCL4 (fetchAt fA4 6 4520 rfl rfl) fun hCL5 => ?_
  rw [ex_stp64_sp 22#5 21#5 (by decide) (by decide) _ hal1 c3
    (by rw [show S + 80#64 + 8#64 = S + 88#64 by rw [BitVec.add_assoc]; rfl]; exact c4),
    show S + 80#64 + 8#64 = S + 88#64 by rw [BitVec.add_assoc]; rfl] at hCL5 ⊢
  simp (disch := decide) only [upd_ne, mkS_mem] at hCL5 ⊢
  rw [pc4]
  generalize hM5 : (m4.write64 (S + 80#64) (s0.regs.regs 22#5)).write64 (S + 88#64) (s0.regs.regs 21#5) = m5
    at hm5 hCL5 ⊢
  have fA5 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL5
  refine Reach.mk hrun (fetchAt fA5 7 4524 rfl rfl) ?_
  rw [ex_mov 22#5 2#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA5 8 4528 rfl rfl) ?_
  rw [ex_mov 21#5 1#5 (by decide) (by decide), pc4]
  -- 4532: stp x20, x19, [sp, #96]; mov x19, x3; mov x20, x0
  obtain ⟨c5, c6, hm6⟩ := pair_step hm5 (s0.regs.regs 20#5) (s0.regs.regs 19#5)
  refine Reach.mkC hrun hCL5 (fetchAt fA5 9 4532 rfl rfl) fun hCL6 => ?_
  rw [ex_stp64_sp 20#5 19#5 (by decide) (by decide) _ hal1 c5
    (by rw [show S + 96#64 + 8#64 = S + 104#64 by rw [BitVec.add_assoc]; rfl]; exact c6),
    show S + 96#64 + 8#64 = S + 104#64 by rw [BitVec.add_assoc]; rfl] at hCL6 ⊢
  simp (disch := decide) only [upd_ne, mkS_mem] at hCL6 ⊢
  rw [pc4]
  generalize hM6 : (m5.write64 (S + 96#64) (s0.regs.regs 20#5)).write64 (S + 104#64) (s0.regs.regs 19#5) = m6
    at hm6 hCL6 ⊢
  have fA6 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL6
  refine Reach.mk hrun (fetchAt fA6 10 4536 rfl rfl) ?_
  rw [ex_mov 19#5 3#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetchAt fA6 11 4540 rfl rfl) ?_
  rw [ex_mov 20#5 0#5 (by decide) (by decide), pc4]
  -- 4544: stp x24, x23, [sp, #64]
  obtain ⟨c7, c8, hm7⟩ := pair_step hm6 (s0.regs.regs 24#5) (s0.regs.regs 23#5)
  refine Reach.mkC hrun hCL6 (fetchAt fA6 12 4544 rfl rfl) fun hCL7 => ?_
  rw [ex_stp64_sp 24#5 23#5 (by decide) (by decide) _ hal1 c7
    (by rw [show S + 64#64 + 8#64 = S + 72#64 by rw [BitVec.add_assoc]; rfl]; exact c8),
    show S + 64#64 + 8#64 = S + 72#64 by rw [BitVec.add_assoc]; rfl] at hCL7 ⊢
  simp (disch := decide) only [upd_ne, mkS_mem] at hCL7 ⊢
  rw [pc4]
  generalize hM7 : (m6.write64 (S + 64#64) (s0.regs.regs 24#5)).write64 (S + 72#64) (s0.regs.regs 23#5) = m7
    at hm7 hCL7 ⊢
  have fA7 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL7
  -- 4548: str w5, [x29, #-16]; str x8, [x29, #-12]; str w9, [x29, #-4]
  have q1 : S + 48#64 + 0xfffffffffffffff0#64 = S + 32#64 := by rw [BitVec.add_assoc]; rfl
  have q2 : S + 48#64 + 0xfffffffffffffff4#64 = S + 32#64 + 4#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have q3 : S + 48#64 + 0xfffffffffffffffc#64 = S + 32#64 + 12#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨c9, hm8⟩ := w32_step hm7 (lo32 (s0.regs.regs 5#5))
  refine Reach.mkC hrun hCL7 (fetchAt fA7 13 4548 rfl rfl) fun hCL8 => ?_
  rw [ex_str32_un 5#5 29#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne, upd_same]; rw [q1]; exact c9)] at hCL8 ⊢
  simp (disch := decide) only [upd_ne, upd_same, mkS_mem] at hCL8 ⊢
  rw [q1] at hCL8 ⊢
  rw [pc4]
  generalize hM8 : m7.write32 (S + 32#64) (lo32 (s0.regs.regs 5#5)) = m8 at hm8 hCL8 ⊢
  have fA8 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL8
  obtain ⟨c10, hm9⟩ := w64_step hm8 (s0.mem.read64 (X4 + 0#64))
  refine Reach.mkC hrun hCL8 (fetchAt fA8 14 4552 rfl rfl) fun hCL9 => ?_
  rw [ex_str64_un 8#5 29#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne, upd_same]; rw [q2]; exact c10)] at hCL9 ⊢
  simp (disch := decide) only [upd_ne, upd_same, mkS_mem] at hCL9 ⊢
  rw [q2] at hCL9 ⊢
  rw [pc4]
  generalize hM9 : m8.write64 (S + 32#64 + 4#64) (s0.mem.read64 (X4 + 0#64)) = m9 at hm9 hCL9 ⊢
  have fA9 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL9
  obtain ⟨c11, hm10⟩ := w32_last hm9 (s0.mem.read32 (X4 + 8#64))
  refine Reach.mkC hrun hCL9 (fetchAt fA9 15 4556 rfl rfl) fun hCL10 => ?_
  rw [ex_str32_un 9#5 29#5 (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne, upd_same]; rw [q3]; exact c11)] at hCL10 ⊢
  simp (disch := decide) only [upd_ne, upd_same, lo32_w32, mkS_mem] at hCL10 ⊢
  rw [q3] at hCL10 ⊢
  rw [pc4]
  generalize hM10 : m9.write32 (S + 32#64 + 12#64) (s0.mem.read32 (X4 + 8#64)) = m10 at hm10 hCL10 ⊢
  have fA10 := fetch_block hP sl_c20A d_c20A (by decide) (by decide) r_c20A hCL10
  -- the counter block and the saved registers
  have hcb : ((S + 32#64) ↦ₛ leBytes 4 (lo32 (s0.regs.regs 5#5))) ∗
      ((S + 32#64 + 4#64) ↦ₛ unpack64 (s0.mem.read64 (X4 + 0#64))) ∗
      ((S + 32#64 + 12#64) ↦ₛ leBytes 4 (s0.mem.read32 (X4 + 8#64))) =
      ((S + 48#64 - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) := by
    rw [show S + 48#64 - 16#64 = S + 32#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
      ← cb_bytes hN0 hnl, hc5, pointsToBytes_append, pointsToBytes_append, leBytes_length, unpack64_length,
      add_add_ofNat (S + 32#64) 4 8]
  have hm11 : m10 ⊨ c20Cells S s0.regs.regs ∗ ((S + 48#64 - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗ G := by
    rw [← hcb]; unfold c20Cells; exact Satisfies.of_eq hm10 (by rw [emp_sepConj]; ac_rfl)
  rw [← hG] at hm11
  -- the epilogue, for either key
  have Kgen : ∀ (kin rk : Bool) (Kp : BitVec 64) (W : SepProp),
      (kRes kin rk Kp key ∗ W ⊢ memRegion S 32 ∗ KP ∗ c20Cells S s0.regs.regs ∗
        NP ∗ R) →
      ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
        (cb : List (BitVec 8)), sb.status = .Running → sb.trace = s0.trace → (P env.pl ex).CodeLoaded m → r 29#5 = S + 48#64 →
        (∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = s0.regs.regs k) →
        (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (s0.vregs.regs k).truncate 64) →
        cb.length = 16 →
        (m ⊨ IoAt io key nonce ctr io.x.length ∗ kRes kin rk Kp key ∗ ((S + 48#64 - 16#64) ↦ₛ cb) ∗
          memRegion (S - BitVec.ofNat 64 288) 288 ∗ Lent env.pl ∗ W) →
        Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 4768) r S ps m v)
          (Done env.pl (chacha20Spec 400).keepsTrace (⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ : ChachaG) R s0) := by
    intro kin rk Kp W hW sb r ps m v cb hrun' hTr' hCL' _ hg hv hcbl hm
    have k1 := sat_sep_mono (Satisfies.of_eq hm (Q := (kRes kin rk Kp key ∗ W) ∗ (IoAt io key nonce ctr io.x.length ∗
      ((S + 48#64 - 16#64) ↦ₛ cb) ∗ memRegion (S - BitVec.ofNat 64 288) 288 ∗ Lent env.pl)) (by ac_rfl)) hW
    have k2 := sat_sep_mono (Satisfies.of_eq k1 (Q := IoAt io key nonce ctr io.x.length ∗
      ((memRegion S 32 ∗ KP ∗ c20Cells S s0.regs.regs ∗ NP ∗ R) ∗
      ((S + 48#64 - 16#64) ↦ₛ cb) ∗ memRegion (S - BitVec.ofNat 64 288) 288 ∗ Lent env.pl)) (by ac_rfl))
      (ioAt_full io hio key nonce ctr)
    have hcr : ((S + 48#64 - 16#64) ↦ₛ cb) ⊢ memRegion (S + 32#64) 16 := by
      rw [show S + 48#64 - 16#64 = S + 32#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, ← hcbl]
      exact bytes_entails_memRegion _ _
    have k3 := sat_sep_mono (Satisfies.of_eq k2 (Q := ((S + 48#64 - 16#64) ↦ₛ cb) ∗
      (io.post (chacha20Encrypt key ctr nonce io.x) ∗ memRegion S 32 ∗ KP ∗
        c20Cells S s0.regs.regs ∗ NP ∗ R ∗ memRegion (S - BitVec.ofNat 64 288) 288 ∗
        Lent env.pl)) (by ac_rfl)) hcr
    refine c20_epi hP s0 sb hrun' r ps m v hCL' S hS' hal1 hg hv (memRegion (S + 32#64) 16 ∗
      io.post (chacha20Encrypt key ctr nonce io.x) ∗ memRegion S 32 ∗ KP ∗ NP ∗
      R ∗ memRegion (S - 288#64) 288 ∗ Lent env.pl) (Satisfies.of_eq k3 (by ac_rfl)) fun sf hsf => ?_
    have k4 := sat_sep_mono (Satisfies.of_eq k3 (Q := (memRegion (S - 288#64) 288 ∗ memRegion S 32 ∗
      memRegion (S + 32#64) 16 ∗ c20Cells S s0.regs.regs) ∗ (io.post (chacha20Encrypt key ctr nonce io.x) ∗
        KP ∗ NP ∗ Lent env.pl ∗ R)) (by ac_rfl)) (frame_join S s0.regs.regs)
    simp only [Spec.keepsTrace]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨hsf.trans hTr', ?_⟩
    show m ⊨ (io.post (chacha20Encrypt key ctr nonce io.x) ∗
      ChachaG.keyPost ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ (s0.readReg64 .x3) ∗
      argPost (if nonceIn then .inside else .own roC) (s0.readReg64 .x4) nonce ∗ frame s0 400) ∗ Lent env.pl ∗ R
    rw [hX3, hX4, keyPost_eq, hKP, hNP, hfr]
    exact Satisfies.of_eq k4 (by ac_rfl)
  -- registers at the branch
  have hgk : ∀ (r : BitVec 5 → BitVec 64), r = s0.regs.regs →
      ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat ≤ 28 → r k = s0.regs.regs k := fun r h _ _ _ => by rw [h]
  -- 4560: b.eq 4608
  refine Reach.mk hrun (fetchAt fA10 16 4560 rfl rfl) ?_
  rw [ex_bcond]
  split
  · -- an aligned key, used in place
    rw [show env.pl.base + BitVec.ofNat 64 4560 + 0x0000000000000030#64 = env.pl.base + BitVec.ofNat 64 4608 by
      rw [BitVec.add_assoc]; rfl]
    have hmF := sat_sep_mono (Satisfies.of_eq hm11 (Q := io.pre ∗ (KP ∗
      ((S + 48#64 - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗ memRegion (S - 288#64) 288 ∗ Lent env.pl ∗
      (memRegion S 32 ∗ NP ∗ c20Cells S s0.regs.regs ∗ R))) (by ac_rfl))
      (ioAt_zero io hio key nonce ctr)
    rw [← hKP] at hmF
    have hKg := Kgen keyIn roK X3 (memRegion S 32 ∗ NP ∗ c20Cells S s0.regs.regs ∗ R) (fun h hh => by
        rw [hKP] at hh
        exact (by ac_rfl : KP ∗ memRegion S 32 ∗ NP ∗ c20Cells S s0.regs.regs ∗ R =
          memRegion S 32 ∗ KP ∗ c20Cells S s0.regs.regs ∗ NP ∗ R) ▸ hh)
    -- the key read again after the prologue, when it lies inside the buffers
    have hrdK : keyIn = true → Readable m10 X3 key := fun hk => by
      subst hk
      exact key_readable (g := ⟨io, roK, roC, key, ctr, nonce, true, nonceIn⟩) hna hol (hRI rfl) hpio
        (Satisfies.of_eq hm11 (Q := io.pre ∗ (c20Cells S s0.regs.regs ∗ ((S + 48#64 - 16#64) ↦ₛ
          (leN 4 ctr.toNat ++ nonce)) ∗ memRegion (S - 288#64) 288 ∗ memRegion S 32 ∗ KP ∗ NP ∗ Lent env.pl ∗ R))
          (by ac_rfl))
    by_cases hw : keyIn = true ∧ 2 ^ 38 - 64 * ctr.toNat < io.x.length
    · obtain ⟨hk, hwr⟩ := hw
      subst hk
      have hR := hRI rfl
      have hkr : ChachaG.keyRegions ⟨io, roK, roC, key, ctr, nonce, true, nonceIn⟩ =
          (match io.mode with
            | .separate _ => [(io.inp, io.x.length)]
            | _ => []) := by
        unfold ChachaG.keyRegions
        rw [if_neg (by dsimp only; omega)]
        rfl
      rw [hkr] at hR
      rcases hmode : io.mode with _ | ro | _
      · rw [hmode] at hR
        obtain ⟨_, hr, _⟩ := hR.2 0 (by show 0 < key.length; omega)
        simp at hr
      · rw [hmode] at hR
        refine c20_first_wrap_keyin hN hsN hV hsV hE io hio hlen roK key nonce ctr hkl hnl X3 (S + 48#64) S hal1
          s0.regs.regs s0.vregs.regs (memRegion S 32 ∗ NP ∗ c20Cells S s0.regs.regs ∗ R) hKg
          s0 _ _ m10 s0.vregs.regs hrun rfl hCL10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) hwr ro hmode
          (fun s hs => readInside_of_readable (by rw [hs]; exact hrdK rfl) hR.2) hmF
        all_goals try simp (disch := decide) only [upd_ne, upd_same]
        · rw [e2, hxl]
        · exact hc5
        · rw [e0, hout]
        · rw [e1, hinp]
        · exact e3
        · intro k h1 h2
          repeat rw [upd_ne _ _ (by rintro rfl; simp at h1 h2)]
      · exact absurd hmode hna
    · have hkw : keyIn = true → io.x.length ≤ 2 ^ 38 - 64 * ctr.toNat := fun hk => by
        by_contra hc; exact hw ⟨hk, by omega⟩
      have hki : keyIn = true → ∀ s : State, s.mem = m10 →
          ReadInside s X3 key [(io.inp, io.x.length), (io.out, io.x.length)] := fun hk s hs => by
        have hnw : ctr.toNat + (io.x.length + 63) / 64 ≤ 2 ^ 32 := by have := hkw hk; omega
        have hR := hRI hk
        rw [keyRegions_eq _ hnw] at hR
        refine readInside_of_readable (by rw [hs]; exact hrdK hk) fun i hi => ?_
        obtain ⟨r, hr, hin⟩ := hR.2 i hi
        refine ⟨r, ?_, hin⟩
        simpa only [ChachaG.bufRegions, hol] using hr
      refine c20_first hN2 hsN hV2 hsV hE io hio hlen roK keyIn key nonce ctr hkl hnl X3 (S + 48#64) S hal1
        s0.regs.regs s0.vregs.regs (memRegion S 32 ∗ NP ∗ c20Cells S s0.regs.regs ∗ R) hKg
        s0 _ _ m10 s0.vregs.regs hrun rfl hCL10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) hkw hki hmF
      all_goals try simp (disch := decide) only [upd_ne, upd_same]
      · rw [e2, hxl]
      · exact hc5
      · rw [e0, hout]
      · rw [e1, hinp]
      · exact e3
      · intro k h1 h2
        repeat rw [upd_ne _ _ (by rintro rfl; simp at h1 h2)]
  · -- an unaligned key, copied to the stack
    rw [pc4]
    have hmF : m10 ⊨ memRegion S 32 ∗ KP ∗ (io.pre ∗
        ((S + 48#64 - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗ memRegion (S - 288#64) 288 ∗ Lent env.pl ∗
        (NP ∗ c20Cells S s0.regs.regs ∗ R)) := Satisfies.of_eq hm11 (by ac_rfl)
    have hRd : ∀ (m' : Memory) (D : SepProp), (m' ⊨ D ∗ (KP ∗ (io.pre ∗
        ((S + 48#64 - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗ memRegion (S - 288#64) 288 ∗ Lent env.pl ∗
        (NP ∗ c20Cells S s0.regs.regs ∗ R)))) → Readable m' X3 key := by
      intro m' D h
      cases keyIn
      · rw [← hKP, kRes_false] at h
        exact readable_of_bytesIn (Satisfies.of_eq h (Q := bytesIn roK X3 key ∗ (D ∗ (io.pre ∗
          ((S + 48#64 - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗ memRegion (S - 288#64) 288 ∗ Lent env.pl ∗
          (NP ∗ c20Cells S s0.regs.regs ∗ R)))) (by ac_rfl))
      · exact key_readable (g := ⟨io, roK, roC, key, ctr, nonce, true, nonceIn⟩) hna hol (hRI rfl) hpio
          (Satisfies.of_eq h (Q := io.pre ∗ (D ∗ KP ∗ ((S + 48#64 - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗
            memRegion (S - 288#64) 288 ∗ Lent env.pl ∗ NP ∗ c20Cells S s0.regs.regs ∗ R)) (by ac_rfl))
    refine c20_keycopy hP hrun _ _ m10 s0.vregs.regs hCL10 S hal1 KP key X3 hkl
      (by simp (disch := decide) only [upd_ne, upd_same]; exact e3) _ hRd hmF fun r' m' h19' hr' hCL' hm' => ?_
    have hmG := sat_sep_mono (Satisfies.of_eq hm' (Q := io.pre ∗ ((S ↦ₛ key) ∗
      ((S + 48#64 - 16#64) ↦ₛ (leN 4 ctr.toNat ++ nonce)) ∗ memRegion (S - 288#64) 288 ∗ Lent env.pl ∗
      (KP ∗ NP ∗ c20Cells S s0.regs.regs ∗ R))) (by ac_rfl))
      (ioAt_zero io hio key nonce ctr)
    have hSk : (S ↦ₛ key) ⊢ memRegion S 32 := by
      have := bytes_entails_memRegion S key; rwa [hkl] at this
    refine c20_first hN2 hsN hV2 hsV hE io hio hlen false false key nonce ctr hkl hnl S (S + 48#64) S hal1
      s0.regs.regs s0.vregs.regs (KP ∗ NP ∗ c20Cells S s0.regs.regs ∗ R)
      (Kgen false false S _ (fun h hh => by
        rw [kRes_false] at hh
        have hh' := sepConj_mono hSk (Entails.refl _) h hh
        exact (by ac_rfl : memRegion S 32 ∗ KP ∗ NP ∗ c20Cells S s0.regs.regs ∗ R =
          memRegion S 32 ∗ KP ∗ c20Cells S s0.regs.regs ∗ NP ∗ R) ▸ hh'))
      s0 r' _ m' s0.vregs.regs hrun rfl hCL' ?_ ?_ ?_ ?_ h19' ?_ ?_ (fun _ _ _ => rfl)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (by rw [kRes_false]; exact hmG)
    · rw [hr' 22#5 (by decide) (by decide) (by decide) (by decide)]
      simp (disch := decide) only [upd_ne, upd_same]; rw [e2, hxl]
    · rw [hr' 5#5 (by decide) (by decide) (by decide) (by decide)]
      simp (disch := decide) only [upd_ne, upd_same]; exact hc5
    · rw [hr' 20#5 (by decide) (by decide) (by decide) (by decide)]
      simp (disch := decide) only [upd_ne, upd_same]; rw [e0, hout]
    · rw [hr' 21#5 (by decide) (by decide) (by decide) (by decide)]
      simp (disch := decide) only [upd_ne, upd_same]; rw [e1, hinp]
    · rw [hr' 29#5 (by decide) (by decide) (by decide) (by decide)]
      simp (disch := decide) only [upd_ne, upd_same]
    · intro k h1 h2
      rw [hr' k (by rintro rfl; simp at h1 h2) (by rintro rfl; simp at h1 h2) (by rintro rfl; simp at h1 h2)
        (by rintro rfl; simp at h1 h2)]
      repeat rw [upd_ne _ _ (by rintro rfl; simp at h1 h2)]

end

end ChachaPoly2Chacha

end
end

section
open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (chacha20Spec)

theorem solution :
    internalOkAll "CRYPTO_chacha_20" (fun _ _ => (chacha20Spec (fr "CRYPTO_chacha_20")).keepsTrace) :=
  ChachaPoly2Chacha.c20_ok internalOkAll_ChaCha20_ctr32_nohw internalOkAll_ChaCha20_ctr32_neon

end
