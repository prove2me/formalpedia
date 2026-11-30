-- Prove2me | solution 1 for AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-11-28T23:59:16.441786+00:00
-- url     : https://prove2.me/submissions/0e0ff895-1a87-4f32-8710-262b144cf4c8

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Mathlib.Tactic.IntervalCases
import Definitions.hex_51.hex_35.Def_Musl_ExternHooks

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
theorem holds_pure_iff {φ : Prop} {h : Heap} : (⌜φ⌝ : SepProp).holds h ↔ h = Heap.empty ∧ φ :=
  Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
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

theorem GhostValid.of_phys {h : Heap}
    (ha : h.auth = fun _ _ => none := by rfl)
    (hf : h.frag = fun _ _ => none := by rfl) :
    h.GhostValid :=
  ⟨0, fun γ _ k => ⟨congrFun (congrFun ha γ) k, congrFun (congrFun hf γ) k⟩⟩

theorem GhostValid.union {h₁ h₂ : Heap}
    (hv1 : h₁.GhostValid) (hv2 : h₂.GhostValid) :
    (h₁.union h₂).GhostValid := by
  rcases hv1 with ⟨b1, hb1⟩
  rcases hv2 with ⟨b2, hb2⟩
  refine ⟨max b1 b2, fun γ hγ k => ?_⟩
  have ⟨ha1, hf1⟩ := hb1 γ (Nat.le_trans (Nat.le_max_left b1 b2) hγ) k
  have ⟨ha2, hf2⟩ := hb2 γ (Nat.le_trans (Nat.le_max_right b1 b2) hγ) k
  dsimp [Heap.union]
  rw [ha1, ha2, hf1, hf2]
  exact ⟨rfl, rfl⟩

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

theorem GhostValid.of_union_right {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₂.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h1 : h₁.auth γ k with
    | none => rw [h1] at hau; exact hau
    | some _ => rw [h1] at hau; contradiction
  · cases h1 : h₁.frag γ k with
    | none => rw [h1] at hfu; exact hfu
    | some _ => rw [h1] at hfu; contradiction

theorem Matches.of_phys {h : Heap} {m : Memory}
    (ha : h.auth = fun _ _ => none := by rfl)
    (hf : h.frag = fun _ _ => none := by rfl)
    (hp : ∀ a c, h.phys a = some c →
      match c with
      | .rw b => m.read8 a = b ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false
      | .ro b => m.read8 a = b ∧ (m.perm a).r = true ∧ m.isLazyFree a = false
      | .protNone b => m.read8 a = b ∧ m.perm a = some Perm.protNone ∧ m.isLazyFree a = false
      | .lazy => m.perm a = some Perm.rw
      | .protNoneLazy => m.perm a = some Perm.protNone)
    (hm : h.mapped = fun _ => false := by rfl) :
    h.Matches m :=
  ⟨hp, GhostValid.of_phys ha hf, fun a hmap => by rw [congrFun hm a] at hmap; contradiction⟩

theorem Matches.empty (m : Memory) : Heap.empty.Matches m :=
  Matches.of_phys rfl rfl (fun _ _ h => by contradiction)

theorem Matches.union {h₁ h₂ : Heap} {m : Memory}
    (hm1 : h₁.Matches m) (hm2 : h₂.Matches m) :
    (h₁.union h₂).Matches m := by
  refine ⟨fun a c h => ?_, GhostValid.union hm1.2.1 hm2.2.1, fun a h => ?_⟩
  · dsimp [Heap.union] at h
    cases h1 : h₁.phys a with
    | none =>
      rw [h1] at h
      exact hm2.1 a c h
    | some c' =>
      rw [h1] at h; cases h
      exact hm1.1 a c h1
  · dsimp [Heap.union] at h
    cases h1 : h₁.mapped a with
    | false =>
      rw [h1, Bool.false_or] at h
      exact hm2.2.2 a h
    | true =>
      exact hm1.2.2 a h1

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

theorem Matches.of_union_right {h₁ h₂ : Heap} {m : Memory}
    (hd : h₁.Disjoint h₂) (hm : (h₁.union h₂).Matches m) :
    h₂.Matches m := by
  refine ⟨fun a c h2 => ?_, GhostValid.of_union_right hm.2.1,
    fun a h2 => hm.2.2 a (by dsimp [Heap.union]; rw [h2, Bool.or_true])⟩
  apply hm.1 a c
  rw [union_comm_of_disjoint hd]
  dsimp [Heap.union]; rw [h2]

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

theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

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

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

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

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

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

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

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

end Arm64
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

/-- A store to writable memory keeps the code loaded. -/
theorem codeLoaded_of {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hc : ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a) : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hc _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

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

theorem text_externs : opensslDebianAesGcmText.externs =
    ["AES_set_encrypt_key", "CRYPTO_clear_free", "CRYPTO_malloc", "CRYPTO_memcmp", "memcpy",
      "memset"] := by unfold opensslDebianAesGcmText; rfl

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

theorem flatMap4_drop (f : BitVec 32 → List (BitVec 8)) (hf : ∀ w, (f w).length = 4) :
    ∀ (k : Nat) (W : List (BitVec 32)), (W.flatMap f).drop (4 * k) = (W.drop k).flatMap f
  | 0, W => by simp
  | k + 1, [] => by simp
  | k + 1, w :: W => by
    rw [List.flatMap_cons, show 4 * (k + 1) = (f w).length + 4 * k by rw [hf]; omega,
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show (f w).length + 4 * k - (f w).length = 4 * k by omega, List.drop_succ_cons]
    exact flatMap4_drop f hf k W

theorem flatMap4_take (f : BitVec 32 → List (BitVec 8)) (hf : ∀ w, (f w).length = 4) :
    ∀ (k : Nat) (W : List (BitVec 32)), (W.flatMap f).take (4 * k) = (W.take k).flatMap f
  | 0, W => by simp
  | k + 1, [] => by simp
  | k + 1, w :: W => by
    rw [List.flatMap_cons, show 4 * (k + 1) = (f w).length + 4 * k by rw [hf]; omega,
      List.take_append, List.take_of_length_le (by omega),
      show (f w).length + 4 * k - (f w).length = 4 * k by omega, List.take_succ_cons,
      List.flatMap_cons, flatMap4_take f hf k W]

/-- A part of a slice. -/
theorem slice_of {F n : Nat} {W V : List (BitVec 32)} (S : Slice F W) (k : Nat)
    (hn : n = F + 4 * k) (hk : k + V.length ≤ W.length) (h : (W.drop k).take V.length = V) :
    Slice n V := by
  unfold Slice at S ⊢
  have e : (opensslDebianAesGcmPlacedCode.drop n).take (4 * V.length) =
      (((opensslDebianAesGcmPlacedCode.drop F).take (4 * W.length)).drop (4 * k)).take
        (4 * V.length) := by
    rw [List.drop_take, List.drop_drop, List.take_take, hn, Nat.min_eq_left (by omega)]
  rw [e, S, flatMap4_drop _ length_bytesOfWordLE, flatMap4_take _ length_bytesOfWordLE, h]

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

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

end AesGcmFw
end

section
/-! # Stores to writable memory leave executable bytes alone

What the counterexample proof needs of "loaded code stays loaded": the code is mapped read-execute,
and every store of the blocks it runs is checked with `canWrite`. -/

set_option autoImplicit false

namespace AesGcmCe

open Arm64

/-- The cells of executable bytes of `m` are the same in `m'`. -/
def Keeps (m m' : Memory) : Prop := ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a

/-- `a` is none of the `n` bytes at `x`. -/
def Out (a x : BitVec 64) (n : Nat) : Prop := ∀ i, i < n → a ≠ x + BitVec.ofNat 64 i

theorem out_shift {a x : BitVec 64} {n k j : Nat} (h : Out a x n) (hk : k + j ≤ n) :
    Out a (x + BitVec.ofNat 64 k) j := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (k + i) (by omega)

theorem w8_cells (m : Memory) (x : BitVec 64) (v : BitVec 8) (a : BitVec 64) (h : a ≠ x) :
    (m.write8 x v).cells a = m.cells a := by
  simp [Memory.write8, h]

theorem w16_cells (m : Memory) (x : BitVec 64) (v : BitVec 16) (a : BitVec 64) (h : Out a x 2) :
    (m.write16 x v).cells a = m.cells a := by
  unfold Memory.write16
  dsimp only
  rw [w8_cells _ _ _ _ (h 1 (by omega)), w8_cells _ _ _ _ (h 0 (by omega))]

theorem w32_cells (m : Memory) (x : BitVec 64) (v : BitVec 32) (a : BitVec 64) (h : Out a x 4) :
    (m.write32 x v).cells a = m.cells a := by
  unfold Memory.write32
  dsimp only
  rw [w8_cells _ _ _ _ (h 3 (by omega)), w8_cells _ _ _ _ (h 2 (by omega)),
    w8_cells _ _ _ _ (h 1 (by omega)), w8_cells _ _ _ _ (h 0 (by omega))]

theorem w64_cells (m : Memory) (x : BitVec 64) (v : BitVec 64) (a : BitVec 64) (h : Out a x 8) :
    (m.write64 x v).cells a = m.cells a := by
  unfold Memory.write64
  dsimp only
  rw [w8_cells _ _ _ _ (h 7 (by omega)), w8_cells _ _ _ _ (h 6 (by omega)),
    w8_cells _ _ _ _ (h 5 (by omega)), w8_cells _ _ _ _ (h 4 (by omega)),
    w8_cells _ _ _ _ (h 3 (by omega)), w8_cells _ _ _ _ (h 2 (by omega)),
    w8_cells _ _ _ _ (h 1 (by omega)), w8_cells _ _ _ _ (h 0 (by omega))]

theorem w128_cells' (m : Memory) (x : BitVec 64) (v : BitVec 128) (a : BitVec 64)
    (h : Out a x 16) : (m.write128 x v).cells a = m.cells a := by
  unfold Memory.write128
  dsimp only
  have h1 : Out a (x + 8#64) 8 := out_shift (k := 8) (j := 8) h (by omega)
  have h0 : Out a x 8 := fun i hi => h i (by omega)
  rw [w64_cells _ _ _ _ h1, w64_cells _ _ _ _ h0]

theorem simd_cells (m : Memory) (sz : SimdMemSize) (x : BitVec 64) (v : BitVec 128)
    (a : BitVec 64) (h : Out a x sz.bytes) : (m.writeSimdSized sz x v).cells a = m.cells a := by
  cases sz
  · exact w8_cells _ _ _ _ (by simpa using h 0 (by decide))
  · exact w16_cells _ _ _ _ h
  · exact w32_cells _ _ _ _ h
  · exact w64_cells _ _ _ _ h
  · exact w128_cells' _ _ _ _ h

theorem stores_cells (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) (a : BitVec 64) :
    ∀ (n : Nat) (vt : BitVec 5) (x : BitVec 64) (m : Memory), Out a x (n * sz.bytes) →
      (simdStoreRegs sz rd n vt x m).cells a = m.cells a
  | 0, _, _, _, _ => rfl
  | n + 1, vt, x, m, h => by
    have e : (n + 1) * sz.bytes = sz.bytes + n * sz.bytes := by rw [Nat.succ_mul]; omega
    rw [simdStoreRegs, stores_cells sz rd a n _ _ _ (out_shift h (by omega)),
      simd_cells _ _ _ _ _ (fun i hi => h i (by omega))]

theorem loadRegs_mem (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).mem = s.mem
  | 0, _, _, _ => rfl
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    exact (loadRegs_mem sz m n _ _ _).trans rfl

theorem allPerm_at (m : Memory) (f : Option Perm → Bool) :
    ∀ (n : Nat) (x : BitVec 64), m.allPerm f x n = true → ∀ i, i < n →
      f (m.perm (x + BitVec.ofNat 64 i)) = true
  | 0, _, _, _, h => by omega
  | n + 1, x, h, i, hi => by
    simp only [Memory.allPerm, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := allPerm_at m f n (x + 1#64) h.2 i (by omega)
      rwa [BitVec.add_assoc, show 1#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) by
        rw [Nat.add_comm, BitVec.ofNat_add]] at this

theorem out_of_canWrite {m : Memory} {x a : BitVec 64} {n : Nat} (h : m.canWrite x n = true)
    (ha : m.perm a = some Perm.rx) : Out a x n := by
  intro i hi e
  have := allPerm_at m _ n x h i hi
  rw [← e, ha] at this
  exact absurd this (by decide)

end AesGcmCe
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

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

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

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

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

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

/-- `REV64 Vd.16B`. -/
def rev64 (v : BitVec 128) : BitVec 128 := revD (v.extractLsb' 64 64) ++ revD (v.truncate 64)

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
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmCe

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
    execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64 ∧
      Keeps s.mem (eff i s).mem

def chain (Q : State → Prop) : List Instr → State → Prop
  | [], s => Q s
  | i :: is, s => Ok i s ∧ chain Q is (eff i s)

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64 ∧
        Keeps s.mem (eff i s).mem) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

theorem wbk_mem (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).mem = s.mem := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

theorem good_ldr (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.ldrSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp
  · intro a _
    show (wbk s _).mem.cells a = _; rw [wbk_mem]

theorem good_str (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.strSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl
  · intro a ha
    show (wbk (s.setMem _) _).mem.cells a = _; rw [wbk_mem]
    exact simd_cells _ _ _ _ _ (out_of_canWrite h2 ha)

theorem good_ldp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.ldpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp
  · intro a _
    show (wbk s _).mem.cells a = _; rw [wbk_mem]

theorem good_stp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.stpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl
  · intro a ha
    show (wbk (s.setMem _) _).mem.cells a = _; rw [wbk_mem]
    exact (simd_cells _ _ _ _ _ (out_of_canWrite h3 ha)).trans
      (simd_cells _ _ _ _ _ (out_of_canWrite h2 ha))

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [execInstWithSvc, eff, h1, h2]
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_status, hp.1] <;> rfl
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_pc, hp.2] <;> rfl
  · intro a ha
    cases l
    · simp only [Bool.false_eq_true, if_false] at h2
      have := stores_cells (SimdMemSize.ofQ q) s.readVReg128 a n vt (s.readReg64 rn) s.mem
        (out_of_canWrite h2 ha)
      cases post <;>
        simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC]
      · exact this
      · refine Eq.trans ?_ this
        exact congrArg (fun m => m.cells a) (wbk_mem (s.setMem _) (some (rn, _)))
    · have hm := loadRegs_mem (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
      cases post <;>
        simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC]
      · exact congrArg (fun m => m.cells a) hm
      · refine Eq.trans ?_ (congrArg (fun m => m.cells a) hm)
        exact congrArg (fun m => m.cells a) (wbk_mem _ (some (rn, _)))

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 66656)
    (hrel : (opensslDebianAesGcmText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 66656 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : opensslDebianAesGcmText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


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

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-- The state after running a block. -/
def runI (is : List Instr) (s : State) : State := is.foldl (fun s i => eff i s) s

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

structure Acc where
  base : Option (BitVec 5)
  off : Nat
  len : Nat
  wr : Bool

def baseVal (s : State) : Option (BitVec 5) → BitVec 64
  | some n => s.regs.regs n
  | none => s.sp

def Perm0 (s0 : State) (a : Acc) : Prop :=
  if a.wr then s0.mem.canWrite (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true
  else s0.mem.canRead (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true

/-- `s` relates to the entry state `s0`: base register `n ∈ B` has advanced by `d n`. -/
structure Rel (B : List (BitVec 5)) (s0 : State) (d : BitVec 5 → Nat) (s : State) : Prop where
  regs : ∀ n ∈ B, s.regs.regs n = s0.regs.regs n + BitVec.ofNat 64 (d n)
  sp : s.sp = s0.sp
  al : s.spAligned = true
  mono : Mono s0.mem s.mem

def One (B : List (BitVec 5)) (i : Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) : Prop :=
  ∀ s0 s : State, Rel B s0 d s → (∀ a ∈ acc, Perm0 s0 a) → Ok i s ∧ Rel B s0 d' (eff i s)

def Sim (B : List (BitVec 5)) : List Instr → (BitVec 5 → Nat) → (BitVec 5 → Nat) → List Acc → Prop
  | [], d, d', acc => d = d' ∧ acc = []
  | i :: is, d, d', acc => ∃ d1 a1 a2, One B i d d1 a1 ∧ Sim B is d1 d' a2 ∧ acc = a1 ++ a2

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem addr_off {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (off : BitVec 64) :
    s.readReg64 (.gpr n) + off = baseVal s0 (some n) + BitVec.ofNat 64 (d n + off.toNat) := by
  rw [AesGcmFw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AesGcmFw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AesGcmFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AesGcmFw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AesGcmFw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [upd_ne _ _ h, upd_ne _ _ h]; exact r.regs k hk

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem perm_wr {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, true⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canWrite a len = true := by
  subst e; exact (r.mono _ _).2 h

theorem one_ldr_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldrd_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .D64 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 8, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldr_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of (rel_write r hn h31 off) rfl rfl (Mono.refl _)

theorem one_str_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.strSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_ldp_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) d d
      [⟨some n, d n + off.toNat, 16, false⟩, ⟨some n, d n + off.toNat + 16, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (addr_off r hn h31 off),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + off + 16#64 = _
    rw [addr_off r hn h31 off, BitVec.add_assoc, BitVec.ofNat_add (d n + off.toNat) 16]
  · exact rel_of r rfl rfl (Mono.refl _)

theorem one_ld1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_st1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_st1_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 vt) d (upd d n (d n + (16#64).toNat))
      [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.readVReg128 vt))) :=
    rel_of r rfl rfl (mono_write128 _ _ _)
  exact rel_of (rel_write r1 hn h31 16#64) rfl rfl (Mono.refl _)

/-- The `n` bytes at `b` may be read. -/
def Rd (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canRead (b + BitVec.ofNat 64 k) len = true

/-- The `n` bytes at `b` may be written. -/
def Wr (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canWrite (b + BitVec.ofNat 64 k) len = true

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

end AesGcmKenc
end

section
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmCe

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach p s' Q) is s → Reach p s Q
  | [], s, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc, hk⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_of hCL hk
    refine Reach.steps (Steps.step hstep (Steps.refl _)) ?_
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 66656)
    (hrel : (opensslDebianAesGcmText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach (P pl ex) s' Q) is s) : Reach (P pl ex) s Q := by
  refine reach_chain' is s hg hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 66656)
    (hrel : (opensslDebianAesGcmText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-- A conditional branch. -/
theorem reach_bcond {p : Program} {s : State} {Q : State → Prop} {c : CondCode} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.bCond c off))
    (k : Reach p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q) :
    Reach p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_bcond]
  exact k

/-! ## The signed conditions after `cmp a, b` -/

theorem cond_ge (a b : BitVec 64) :
    ConditionHolds .GE (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt ≤ a.toInt) := by
  have h : (AddWithCarry64 a (~~~b) true).2.n = (a - b).msb := by
    show (AddWithCarry64 a (~~~b) true).1.msb = _
    rw [awc_sub]
  have hv : (AddWithCarry64 a (~~~b) true).2.v =
      ((1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb != (a - b).msb) := by
    show (_ != (AddWithCarry64 a (~~~b) true).1.msb) = _
    rw [awc_sub]; rfl
  have hs : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)) =
      a.signExtend 65 - b.signExtend 65 := by
    rw [BitVec.signExtend_not (by omega : 0 < 64), BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  have hw : (a.signExtend 65 - b.signExtend 65).toInt = a.toInt - b.toInt := by
    have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
    have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
    rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  show ((AddWithCarry64 a (~~~b) true).2.n == (AddWithCarry64 a (~~~b) true).2.v) = _
  rw [h, hv, hs]
  have m65 : (a.signExtend 65 - b.signExtend 65).msb = decide (a.toInt - b.toInt < 0) := by
    rw [BitVec.msb_eq_toInt, hw]
  have m64 : (a - b).msb = decide ((a - b).toInt < 0) := BitVec.msb_eq_toInt
  rw [m65, m64, BitVec.toInt_sub]
  have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
  have key : (decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) ==
      (decide (a.toInt - b.toInt < 0) != decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0))) =
      !(decide (a.toInt - b.toInt < 0)) := by
    cases decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) <;>
      cases decide (a.toInt - b.toInt < 0) <;> rfl
  rw [key, ← decide_not, decide_eq_decide]
  omega

theorem cond_gt (a b : BitVec 64) :
    ConditionHolds .GT (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt < a.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .GT ps = (!ps.z && ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, res_eq]
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide]
    omega

end AesGcmKenc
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

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Writing -/

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

end AesGcmFw
end

section
/-! # A memory made of disjoint regions, the assertions it satisfies, and determinism of runs -/

set_option autoImplicit false

namespace AesGcmCe

open Arm64 AesGcmFw

/-- A region: its first address, its bytes and the permission of every byte. -/
structure Rg where
  a : BitVec 64
  bs : List (BitVec 8)
  p : Perm

def memOf (L : List Rg) : Memory :=
  ⟨fun x => (L.find? fun r => decide (InRegion r.a r.bs.length x)).map fun r =>
    (some r.p, r.bs.getD (x - r.a).toNat 0)⟩

/-- The regions are listed in increasing order and do not overlap. -/
def Sorted (L : List Rg) : Prop := L.Pairwise fun r s => r.a.toNat + r.bs.length ≤ s.a.toNat

def NoWrap (r : Rg) : Prop := r.a.toNat + r.bs.length ≤ 2 ^ 64

theorem inRegion_nat {a y : BitVec 64} {n : Nat} (hw : a.toNat + n ≤ 2 ^ 64)
    (h : InRegion a n y) : a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + n := by
  unfold InRegion at h
  bv_omega

theorem find_sorted : ∀ (L : List Rg), Sorted L → (∀ r ∈ L, NoWrap r) → ∀ r ∈ L, ∀ x,
    InRegion r.a r.bs.length x →
    (L.find? fun r => decide (InRegion r.a r.bs.length x)) = some r
  | [], _, _, r, hr, _, _ => by cases hr
  | q :: L, hs, hw, r, hr, x, hx => by
    obtain ⟨hq, hs'⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hr with rfl | hr'
    · simp [hx]
    · have hn : ¬ InRegion q.a q.bs.length x := fun h => by
        have h1 := inRegion_nat (hw q (List.mem_cons_self ..)) h
        have h2 := inRegion_nat (hw r hr) hx
        have := hq r hr'
        omega
      rw [List.find?_cons_of_neg (by simpa using hn)]
      exact find_sorted L hs' (fun r h => hw r (List.mem_cons_of_mem _ h)) r hr' x hx

/-- The facts about the bytes of one region. -/
def Has (m : Memory) (r : Rg) : Prop :=
  ∀ (i : Nat) (hi : i < r.bs.length),
    m.cells (r.a + BitVec.ofNat 64 i) = some (some r.p, r.bs[i])

theorem has_memOf {L : List Rg} (hs : Sorted L) (hw : ∀ r ∈ L, NoWrap r) {r : Rg} (hr : r ∈ L) :
    Has (memOf L) r := by
  intro i hi
  have hl : r.bs.length ≤ 2 ^ 64 := by have := hw r hr; unfold NoWrap at this; omega
  have e : (r.a + BitVec.ofNat 64 i - r.a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have hin : InRegion r.a r.bs.length (r.a + BitVec.ofNat 64 i) := by
    unfold InRegion; omega
  unfold memOf
  simp only [find_sorted L hs hw r hr _ hin, Option.map_some, e, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem has_read8 {m : Memory} {r : Rg} (h : Has m r) (i : Nat) (hi : i < r.bs.length) :
    m.read8 (r.a + BitVec.ofNat 64 i) = r.bs[i] := by
  simp only [Memory.read8, h i hi]

theorem has_perm {m : Memory} {r : Rg} (h : Has m r) (i : Nat) (hi : i < r.bs.length) :
    m.perm (r.a + BitVec.ofNat 64 i) = some r.p.rwx := by
  simp only [Memory.perm, h i hi]

theorem has_lazy {m : Memory} {r : Rg} (h : Has m r) (i : Nat) (hi : i < r.bs.length) :
    m.isLazyFree (r.a + BitVec.ofNat 64 i) = r.p.lazyFree := by
  simp only [Memory.isLazyFree, h i hi]

/-- Every byte of `[a, a + n)` is readable and writable. -/
def RW (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
    m.isLazyFree (a + BitVec.ofNat 64 i) = false

theorem rw_of_has {m : Memory} {r : Rg} (h : Has m r) (hp : r.p = Perm.rw) :
    RW m r.a r.bs.length := by
  intro i hi
  rw [has_perm h i hi, has_lazy h i hi, hp]
  exact ⟨rfl, rfl⟩

theorem rw_append {m : Memory} {a : BitVec 64} {n k : Nat} (h1 : RW m a n)
    (h2 : RW m (a + BitVec.ofNat 64 n) k) : RW m a (n + k) := by
  intro i hi
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [add_add_ofNat, show n + (i - n) = i by omega] at this

theorem rd_of_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RW m a n) (o k : Nat)
    (hk : o + k ≤ n) : m.canRead (a + BitVec.ofNat 64 o) k = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  have := h (o + i) (by omega)
  rw [this.1]; exact ⟨rfl, this.2⟩

theorem wr_of_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RW m a n) (o k : Nat)
    (hk : o + k ≤ n) : m.canWrite (a + BitVec.ofNat 64 o) k = true := by
  refine canWrite_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (o + i) (by omega)).1

/-! ## The assertions -/

/-- `P` holds of a sub-heap of `m` that has only physical cells, all inside `[lo, hi)`-like set `S`. -/
def Own (m : Memory) (P : SepProp) (S : Nat → Prop) : Prop :=
  ∃ h : Heap, P.holds h ∧ h.Matches m ∧ h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧
    h.mapped = (fun _ => false) ∧ ∀ y, h.phys y ≠ none → S y.toNat

theorem Own.sat {m : Memory} {P : SepProp} {S : Nat → Prop} (h : Own m P S) : m ⊨ P := by
  obtain ⟨h, hp, hm, _⟩ := h
  exact SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩

theorem Own.sep {m : Memory} {P Q : SepProp} {S T : Nat → Prop} (h1 : Own m P S)
    (h2 : Own m Q T) (d : ∀ y, S y → T y → False) : Own m (P ∗ Q) (fun y => S y ∨ T y) := by
  obtain ⟨a, pa, ma, aa, fa, pm, sa⟩ := h1
  obtain ⟨b, pb, mb, ab, fb, qm, sb⟩ := h2
  have hd : a.Disjoint b := by
    refine ⟨fun y => ?_, fun γ k => Or.inl (by rw [aa]), fun γ k => Or.inl (by rw [fa]),
      fun γ k oa v h => ?_, fun y => Or.inl (by rw [pm])⟩
    · by_cases ha : a.phys y = none
      · exact Or.inl ha
      by_cases hb : b.phys y = none
      · exact Or.inr (Or.inl hb)
      exact (d _ (sa y ha) (sb y hb)).elim
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · rw [aa] at h; cases h
      · rw [ab] at h; cases h
  refine ⟨a.union b, SepProp.holds_sepConj_iff.mpr ⟨a, b, hd, rfl, pa, pb⟩,
    Heap.Matches.union ma mb, ?_, ?_, ?_, fun y hy => ?_⟩
  · funext γ k; simp [Heap.union, aa, ab]
  · funext γ k; simp [Heap.union, fa, fb]
  · funext y; simp [Heap.union, pm, qm]
  · by_cases ha : a.phys y = none
    · refine Or.inr (sb y ?_)
      simpa [Heap.union, ha] using hy
    · exact Or.inl (sa y ha)

theorem Own.pure {m : Memory} {φ : Prop} (h : φ) : Own m ⌜φ⌝ (fun y => y < 0) :=
  ⟨Heap.empty, SepProp.holds_pure_iff.mpr ⟨rfl, h⟩, Heap.Matches.empty m, rfl, rfl, rfl,
    fun _ hy => (hy rfl).elim⟩

theorem Own.emp {m : Memory} : Own m Arm64.emp (fun y => y < 0) :=
  ⟨Heap.empty, SepProp.holds_emp_iff.mpr rfl, Heap.Matches.empty m, rfl, rfl, rfl,
    fun _ hy => (hy rfl).elim⟩

theorem readBytes_eq {m : Memory} : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (∀ (i : Nat) (hi : i < bs.length), m.read8 (a + BitVec.ofNat 64 i) = bs[i]) →
    m.readBytes a bs.length = bs
  | [], _, _ => rfl
  | b :: bs, a, h => by
    have h0 : m.read8 a = b := by
      have h00 := h 0 (by simp)
      rw [show a + BitVec.ofNat 64 0 = a by simp] at h00
      simpa using h00
    have ih := readBytes_eq (m := m) bs (a + 1#64) (fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rw [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this
      simpa using this)
    simp only [List.length_cons, Memory.readBytes, h0, ih]

theorem regionHeapRO_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ᵣ m.readBytes a n).holds (regionHeapRO a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeapRO, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeapRO_holds_bytes n (a + 1#64) m (by omega)
    have ph : ∀ y, (regionHeapRO (a + 1#64) n m).phys y =
        if (y - (a + 1#64)).toNat < n then some (.ro (m.read8 y)) else none := fun y => by
      unfold regionHeapRO InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    have ph' : ∀ y, (regionHeapRO a (n + 1) m).phys y =
        if (y - a).toNat < n + 1 then some (.ro (m.read8 y)) else none := fun y => by
      unfold regionHeapRO InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singletonRO a (m.read8 a),
      regionHeapRO (a + 1#64) n m, ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [ph, if_neg]; bv_omega
        · left; simp [Heap.singletonRO, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singletonRO, if_true, ph']
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singletonRO, hy, if_false, ph, ph']
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem Own.bytes {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Has m ⟨a, bs, Perm.rw⟩)
    (hw : a.toNat + bs.length < 2 ^ 64) :
    Own m (a ↦ₛ bs) (fun y => a.toNat ≤ y ∧ y < a.toNat + bs.length) := by
  have e : m.readBytes a bs.length = bs := readBytes_eq bs a (fun i hi => has_read8 h i hi)
  have hold := regionHeap_holds_bytes bs.length a m (by omega)
  rw [e] at hold
  refine ⟨regionHeap a bs.length m, hold, Heap.Matches.of_phys rfl rfl (fun y c hc => ?_), rfl,
    rfl, rfl, fun y hy => ?_⟩
  · rw [regionHeap_phys] at hc
    split at hc
    · rename_i hy
      cases hc
      have ey : a + BitVec.ofNat 64 (y - a).toNat = y := by bv_omega
      refine ⟨rfl, ?_, ?_⟩
      · have := has_perm h _ hy; rwa [ey] at this
      · have := has_lazy h _ hy; rwa [ey] at this
    · cases hc
  · rw [regionHeap_phys] at hy
    split at hy
    · rename_i h'; exact inRegion_nat (by omega) h'
    · exact (hy rfl).elim

theorem Own.bytesRO {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (h : Has m ⟨a, bs, Perm.ro⟩) (hw : a.toNat + bs.length < 2 ^ 64) :
    Own m (a ↦ᵣ bs) (fun y => a.toNat ≤ y ∧ y < a.toNat + bs.length) := by
  have e : m.readBytes a bs.length = bs := readBytes_eq bs a (fun i hi => has_read8 h i hi)
  have hold := regionHeapRO_holds_bytes bs.length a m (by omega)
  rw [e] at hold
  have ph : ∀ y, (regionHeapRO a bs.length m).phys y =
      if (y - a).toNat < bs.length then some (.ro (m.read8 y)) else none := fun y => by
    unfold regionHeapRO InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  refine ⟨regionHeapRO a bs.length m, hold, Heap.Matches.of_phys rfl rfl (fun y c hc => ?_), rfl,
    rfl, rfl, fun y hy => ?_⟩
  · rw [ph] at hc
    split at hc
    · rename_i hy
      cases hc
      have ey : a + BitVec.ofNat 64 (y - a).toNat = y := by bv_omega
      refine ⟨rfl, ?_, ?_⟩
      · have := has_perm h _ hy; rw [ey] at this; rw [this]; rfl
      · have := has_lazy h _ hy; rwa [ey] at this
    · cases hc
  · rw [ph] at hy
    split at hy
    · rename_i h'; exact inRegion_nat (by omega) h'
    · exact (hy rfl).elim

theorem Own.region {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Has m ⟨a, bs, Perm.rw⟩)
    (hw : a.toNat + bs.length < 2 ^ 64) :
    Own m (memRegion a bs.length) (fun y => a.toNat ≤ y ∧ y < a.toNat + bs.length) := by
  obtain ⟨hp, hold, hm, ha, hf, hmap, hs⟩ := Own.bytes h hw
  exact ⟨hp, bytes_entails_memRegion a bs hp hold, hm, ha, hf, hmap, hs⟩

/-! ## Determinism -/

theorem step_det {p : Program} {s a b : State} (h1 : Step p s a) (h2 : Step p s b) : a = b := by
  have fx : ∀ f, p.externAt? s.pc = some f → p.fetchMem s.mem s.pc = none := fun f h => by
    simp [Program.fetchMem, h]
  cases h1 with
  | exec _ f1 =>
    cases h2 with
    | exec _ f2 => rw [f1] at f2; cases f2; rfl
    | halt_unmapped _ f2 _ => rw [f1] at f2; cases f2
    | externHook _ e _ _ => rw [fx _ e] at f1; cases f1
    | extern_fault _ e _ => rw [fx _ e] at f1; cases f1
  | halt_unmapped _ f1 e1 =>
    cases h2 with
    | exec _ f2 => rw [f1] at f2; cases f2
    | halt_unmapped _ _ _ => rfl
    | externHook _ e _ _ => rw [e1] at e; cases e
    | extern_fault _ e _ => rw [e1] at e; cases e
  | externHook _ e1 k1 y1 =>
    cases h2 with
    | exec _ f2 => rw [fx _ e1] at f2; cases f2
    | halt_unmapped _ _ e => rw [e1] at e; cases e
    | externHook _ e _ _ => rw [e1] at e; cases e; rfl
    | extern_fault _ e n => rw [e1] at e; cases e; exact (n ⟨k1, y1⟩).elim
  | extern_fault _ e1 n1 =>
    cases h2 with
    | exec _ f2 => rw [fx _ e1] at f2; cases f2
    | halt_unmapped _ _ e => rw [e1] at e; cases e
    | externHook _ e k y => rw [e1] at e; cases e; exact (n1 ⟨k, y⟩).elim
    | extern_fault _ _ _ => rfl

theorem steps_linear {p : Program} {s a b : State} (h1 : Steps p s a) :
    Steps p s b → Steps p a b ∨ Steps p b a := by
  induction h1 with
  | refl => exact fun h => Or.inl h
  | step h r ih =>
    intro h2
    cases h2 with
    | refl => exact Or.inr (Steps.step h r)
    | step h' r' =>
      cases step_det h h'
      exact ih r'

theorem steps_stopped {p : Program} {s a : State} (h : Steps p s a) (hs : s.status ≠ .Running) :
    a = s := by
  cases h with
  | refl => rfl
  | step h _ =>
    cases h with
    | exec r _ => exact (hs r).elim
    | halt_unmapped r _ _ => exact (hs r).elim
    | externHook r _ _ _ => exact (hs r).elim
    | extern_fault r _ _ => exact (hs r).elim

/-- Two running states reachable from `s`, one of them at an address with nothing to execute, are
equal. -/
theorem steps_unique {p : Program} {s a b : State} (ha : Steps p s a) (hb : Steps p s b)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (f : p.fetchMem a.mem a.pc = none) (e : p.externAt? a.pc = none)
    (f' : p.fetchMem b.mem b.pc = none) (e' : p.externAt? b.pc = none) : b = a := by
  have key : ∀ x y : State, Steps p x y → x.status = .Running → y.status = .Running →
      p.fetchMem x.mem x.pc = none → p.externAt? x.pc = none → y = x := by
    intro x y h rx ry fx ex
    cases h with
    | refl => rfl
    | step h r =>
      have := step_det h (Step.halt_unmapped rx fx ex)
      subst this
      have := steps_stopped r (by simp)
      rw [this] at ry
      cases ry
  rcases steps_linear ha hb with h | h
  · exact key a b h ra rb f e
  · exact (key b a h rb ra f' e').symm

end AesGcmCe
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc
open AesGcmFw

def wBig : List (BitVec 32) := [3573752927#32, 3019936353#32, 1840981992#32, 3544448041#32, 2852389872#32, 2852455400#32, 1828794346#32, 1828861932#32, 1828929518#32, 3539484677#32, 2835644389#32, 2432762858#32, 1279291904#32, 2852717541#32, 3535798319#32, 1325458463#32, 1310203391#32, 3506439333#32, 2457460901#32, 2332033189#32, 1847592990#32, 1321175006#32, 1847593921#32, 1321175006#32, 1847593922#32, 1321175006#32, 1847593923#32, 1321175006#32, 1847593924#32, 1321175006#32, 1847593925#32, 1321175006#32, 2906680602#32, 1847593926#32, 1321175006#32, 1847593927#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 2906745116#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263587#32, 1311271011#32, 1311263590#32, 1311271110#32, 1311263589#32, 1311271077#32, 1311263586#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263617#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 2906812699#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263618#32, 1311270978#32, 2906877210#32, 1311263617#32, 1311270945#32, 1311263620#32, 1311271044#32, 1311263621#32, 1311271077#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263623#32, 1311271143#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 2906941724#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263618#32, 1311270978#32, 1279291507#32, 1846755955#32, 1310722675#32, 2907009307#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263588#32, 1311271044#32, 1311263552#32, 1311270912#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263590#32, 1311271110#32, 1311263620#32, 1311271044#32, 2907073818#32, 1311263621#32, 1311271077#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263616#32, 1311270912#32, 1311263619#32, 1311271011#32, 1311263623#32, 1311271143#32, 1321175006#32, 1036007708#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263586#32, 1311263585#32, 1311263588#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263584#32, 1311263589#32, 1311263590#32, 1311263591#32, 1311263587#32, 2336295940#32, 3942973471#32, 1409308330#32, 2898338824#32, 2898340874#32, 3456135432#32, 1847593920#32, 1321175006#32, 3456201001#32, 3456332139#32, 1847593921#32, 1321175006#32, 2898342924#32, 2898344974#32, 3456266570#32, 3942973471#32, 1847593922#32, 1321175006#32, 2894144584#32, 2894146634#32, 1847593923#32, 1321175006#32, 3456397708#32, 3456594415#32, 3456528846#32, 3456463277#32, 2894148684#32, 1847593924#32, 2894150734#32, 1321175006#32, 1409297322#32, 2906680602#32, 1847593925#32, 1321175006#32, 1036002421#32, 1036005496#32, 1310722411#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1310722345#32, 1847593926#32, 1321175006#32, 1310722312#32, 1310722444#32, 1846755955#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1311263555#32, 1311271011#32, 1311263557#32, 1311271077#32, 1847593927#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263556#32, 1311271044#32, 2906745116#32, 1848843528#32, 1311263590#32, 1311271110#32, 1311263586#32, 1311270978#32, 1311263585#32, 1311270945#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263587#32, 1311271011#32, 1311263589#32, 1311271077#32, 1324998929#32, 251257107#32, 1324867888#32, 1321740594#32, 1321756968#32, 1311263591#32, 1311271143#32, 1311263617#32, 1311270945#32, 1311263621#32, 1311271077#32, 1311263622#32, 1311271110#32, 1311263618#32, 1311270978#32, 251126071#32, 1311263620#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263558#32, 1311271110#32, 1311263616#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 1311263556#32, 1311271044#32, 1310722510#32, 1324671337#32, 1311263555#32, 1311271011#32, 2906812699#32, 1310722378#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263552#32, 1311270912#32, 1848647217#32, 1324802397#32, 1310722477#32, 250929524#32, 1849106035#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1322002864#32, 3458016817#32, 251060566#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263591#32, 1311271143#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1321871741#32, 1311263590#32, 1311271110#32, 1311263584#32, 1311270912#32, 1321888106#32, 1848777992#32, 2906877210#32, 1311263621#32, 1311271077#32, 1311263623#32, 1311271143#32, 1311263620#32, 1311271044#32, 1849498954#32, 1311263618#32, 1311270978#32, 1310722543#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1324736861#32, 1324933394#32, 1311263616#32, 1311270912#32, 251191576#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263553#32, 1311270945#32, 1311263559#32, 1311271143#32, 1849171538#32, 250995029#32, 1311263557#32, 1311271077#32, 3457569395#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 2906941724#32, 1324999048#32, 1311263589#32, 1311271077#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 1311263586#32, 1311270978#32, 3457513042#32, 1035996277#32, 1035999352#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 251257241#32, 1322019244#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1324868010#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 251126199#32, 1322133997#32, 1848647052#32, 1311263619#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263617#32, 1311270945#32, 1324933520#32, 251191704#32, 1311263618#32, 1311270978#32, 1311263621#32, 1311271077#32, 1324802507#32, 251060694#32, 1311263622#32, 1311271110#32, 1322150382#32, 1311263620#32, 1311271044#32, 3457696338#32, 1311263559#32, 1311271143#32, 1311263557#32, 1311271077#32, 1848450510#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 2907009307#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1324671468#32, 3457769075#32, 250929652#32, 4248830288#32, 1324736973#32, 250995157#32, 1311263553#32, 1311270945#32, 3457496658#32, 3457569395#32, 3456641585#32, 1311263588#32, 1311271044#32, 1311263587#32, 1311271011#32, 1311263589#32, 1311271077#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1321175006#32, 1311263585#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 3456840241#32, 2907073818#32, 1847593940#32, 1846624821#32, 2898338824#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1321175006#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 250667581#32, 1311263617#32, 1311270945#32, 1311263559#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1847593942#32, 1321175006#32, 1311263620#32, 1311271044#32, 3457240658#32, 1311263557#32, 1311271077#32, 1036007708#32, 1311263591#32, 2898340874#32, 1311263554#32, 1311270978#32, 1311263556#32, 1311271044#32, 3458029138#32, 1311263553#32, 1311270945#32, 2898342924#32, 2898344974#32, 1311263586#32, 1311263588#32, 1847593943#32, 1321175006#32, 1311263589#32, 1311263552#32, 1311270912#32, 1311263587#32, 3942973471#32, 3456266570#32, 1847593945#32, 1321175006#32, 1311263584#32, 1311263590#32, 3456463277#32, 1846690389#32, 250667601#32, 1311263585#32, 3456397708#32, 1847593924#32, 3456332139#32, 1320754979#32, 3456201001#32, 3456135432#32, 1321175006#32, 2894144584#32, 1320623842#32, 3456594415#32, 3457500787#32, 2894146634#32, 3456528846#32, 1320558273#32, 2894148684#32, 2894150734#32, 1320427136#32, 1426052267#32, 1847593925#32, 2906680602#32, 1321175006#32, 1310722378#32, 1847593926#32, 1321175006#32, 1310722477#32, 1036002421#32, 1036005496#32, 1847593927#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263552#32, 1311270912#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1846755955#32, 1310722312#32, 1311263585#32, 1311270945#32, 1310722345#32, 2906745116#32, 1311263587#32, 1311271011#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1311263586#32, 1311270978#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1311263584#32, 1311270912#32, 1311263589#32, 1311271077#32, 1311263588#32, 1311271044#32, 1848843528#32, 1310722411#32, 1311263590#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 2906812699#32, 1321740594#32, 1324998929#32, 1310722510#32, 1311263556#32, 1311271044#32, 1324867888#32, 1311263559#32, 1311271143#32, 251257107#32, 1321756968#32, 1324802397#32, 1311263558#32, 1311271110#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1848647217#32, 251126071#32, 1324671337#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1848777992#32, 1311263557#32, 1311271077#32, 251060566#32, 1311263585#32, 1311270945#32, 1311263590#32, 1311271110#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1311263588#32, 1311271044#32, 1311263622#32, 1311271110#32, 1324933394#32, 3458016817#32, 1311263591#32, 1311271143#32, 1321871741#32, 1321888106#32, 1311263589#32, 1311271077#32, 1849106035#32, 1311263587#32, 1311271011#32, 250929524#32, 251191576#32, 1849498954#32, 1310722444#32, 1311263617#32, 1311270945#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263620#32, 1311271044#32, 2906877210#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1324736861#32, 250995029#32, 3457569395#32, 1849171538#32, 1311263621#32, 1311271077#32, 1310722543#32, 1322002864#32, 1311263619#32, 1311271011#32, 1311263618#32, 1311270978#32, 3457513042#32, 1311263559#32, 1311271143#32, 1311263556#32, 1311271044#32, 1311263558#32, 1311271110#32, 1035996277#32, 1035999352#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1324999048#32, 251257241#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 2906941724#32, 1311263585#32, 1311270945#32, 1311263588#32, 1311271044#32, 1324868010#32, 1322019244#32, 1311263589#32, 1311271077#32, 1311263590#32, 1311271110#32, 251126199#32, 1311263591#32, 1311271143#32, 1311263587#32, 1311271011#32, 1848647052#32, 1324802507#32, 251060694#32, 1311263586#32, 1311270978#32, 1322133997#32, 1322150382#32, 1311263584#32, 1311270912#32, 1311263623#32, 1311271143#32, 3457769075#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 1311263621#32, 1311271077#32, 1848450510#32, 1311263616#32, 1311270912#32, 1324933520#32, 251191704#32, 1311263617#32, 1311270945#32, 1324671468#32, 1324736973#32, 250995157#32, 250929652#32, 3457696338#32, 3456641585#32, 2907009307#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 3456840241#32, 3457496658#32, 4248830288#32, 3457569395#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263589#32, 1311271077#32, 1311263585#32, 1311270945#32, 1311263556#32, 1311271044#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 250667581#32, 3457240658#32, 1311263623#32, 1311271143#32, 2907073818#32, 1846624821#32, 1311263618#32, 1311270978#32, 3458029138#32, 1311263617#32, 1311270945#32, 1311263622#32, 1311271110#32, 1311263616#32, 1311270912#32, 1311263620#32, 1311271044#32, 1311263621#32, 1311271077#32, 250667601#32, 1311263619#32, 1311271011#32, 1036007708#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1846690389#32, 1311263556#32, 1311271044#32, 1321175006#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 1311263584#32, 3457500787#32, 1311263589#32, 1311263585#32, 1311263587#32, 1311263588#32, 1311263591#32, 1311263586#32, 1311263590#32, 2907071608#32, 1847149369#32, 3405774981#32, 1019282440#32, 2906936436#32, 1846821524#32, 1846755952#32, 2907004022#32, 1846952662#32, 1847018231#32, 1320951709#32, 4043423935#32, 3456136457#32, 1409287660#32, 251716627#32, 1319509191#32, 251716625#32, 1319443622#32, 1319378053#32, 1319312484#32, 1319246915#32, 1858045918#32, 1319181346#32, 251716626#32, 4043407551#32, 1409287660#32, 1319509191#32, 1319443622#32, 4043391167#32, 1319378053#32, 1319312484#32, 1319181347#32, 1858045918#32, 1409287852#32, 1319509191#32, 1858045918#32, 1319443622#32, 1319378053#32, 4043374783#32, 1319181348#32, 1409288108#32, 4043358399#32, 1319509191#32, 1319443622#32, 1319181349#32, 1858045918#32, 1409288364#32, 4043342015#32, 1319509191#32, 1035999352#32, 1319181350#32, 1858045918#32, 1409288748#32, 1319181351#32, 1858045918#32, 4043325631#32, 1409289132#32, 1858045918#32, 1035996277#32, 335544428#32, 1285517385#32, 1310722344#32, 1848646920#32, 1019282441#32, 1324998929#32, 1846035739#32, 1846036242#32, 251716624#32, 774381435#32, 3456202025#32, 250798962#32, 251257107#32, 1285517385#32, 1310722344#32, 1848646920#32, 251126042#32, 1846035739#32, 1324867868#32, 1019282441#32, 1849302643#32, 774381435#32, 251192187#32, 3456267561#32, 251716624#32, 1849368146#32, 1849433649#32, 1285517385#32, 1310722344#32, 1848646920#32, 1846035739#32, 1324802332#32, 1849433649#32, 774381435#32, 1847068539#32, 1019282441#32, 251060506#32, 1324737403#32, 251716624#32, 1849302643#32, 1849368146#32, 3456333097#32, 1285517385#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 1324671260#32, 3456398633#32, 250929434#32, 774381435#32, 1849302643#32, 250995579#32, 251716624#32, 1849368146#32, 1849433649#32, 1285517385#32, 1036000377#32, 1847149369#32, 1310722344#32, 1848646920#32, 1846035739#32, 1324998940#32, 1849433649#32, 774381435#32, 1035999352#32, 1847068539#32, 1019282441#32, 1324934011#32, 251257114#32, 3456464169#32, 251716624#32, 1849368146#32, 1849302643#32, 1035998327#32, 1847018231#32, 1285517385#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 251716624#32, 1324867868#32, 3456529705#32, 774381435#32, 1849433649#32, 251192187#32, 251126042#32, 1849368146#32, 1849302643#32, 1285517385#32, 1035997302#32, 1846952662#32, 1310722344#32, 1019282441#32, 1848646920#32, 251716624#32, 1846035739#32, 1324802332#32, 3456595241#32, 1849433649#32, 251060506#32, 774381435#32, 1035996277#32, 1849302643#32, 1847068539#32, 1324737403#32, 1849368146#32, 2453674017#32, 3506569249#32, 3405841377#32, 2856256486#32, 2453674017#32, 2596349126#32, 4043374655#32, 2856256487#32, 2594156750#32, 2592518381#32, 1309154720#32, 1035995252#32, 1846821524#32, 1279291482#32, 1310203328#32, 1310727465#32, 1310722344#32, 1847593950#32, 1860181833#32, 1031799326#32, 1848646920#32, 1275097161#32, 1846035728#32, 1324671260#32, 250929434#32, 1849433649#32, 1849302643#32, 774381072#32, 250995216#32, 1848647250#32, 4248830288#32, 1846624821#32, 3457240658#32, 250667581#32, 3458029138#32, 250667601#32, 1846690389#32, 3457242739#32, 1846755955#32, 1310722675#32, 1275097203#32, 2852717536#32, 1832988650#32, 1833056236#32, 1833123822#32, 1824860136#32, 3596551104#32]

theorem sBig : Slice 48352 wBig := by unfold Slice wBig; decide +kernel

end AesGcmKenc
end

section
/-! # The ends of the 128-bit encrypt kernel: the entry branch 0x0..0x8 and 0xf24..`ret`.
0x8..0x2c (`iPro`) has decode and `Good` facts only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-- One instruction whose effect is known. -/
theorem reach_exec {p : Program} {s s' : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some i)
    (e : execInstWithSvc (evalSvc p.svc) i s = s') (k : Reach p s' Q) : Reach p s Q :=
  Reach.steps (Steps.step (e ▸ Step.exec hrun f) (Steps.refl _)) k

theorem sl_head : Slice 48352 [3573752927#32, 3019936353#32] := slice_of sBig 0 (by decide) (by decide +kernel) (by decide +kernel)

/-- `bti c; cbz x1, …` with a nonzero bit length. -/
theorem reach_entry {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 48352) (h1 : s.regs.regs 1#5 ≠ 0#64)
    (k : Reach (P pl ex) { s with pc := pl.base + BitVec.ofNat 64 48360 } Q) :
    Reach (P pl ex) s Q := by
  have f0 : (P pl ex).fetchMem s.mem (pl.base + BitVec.ofNat 64 48352) = some (.hint 0x22#7) :=
    fetch_slice hP hCL sl_head 0 48352 (by rfl) ⟨by omega, by omega, by omega⟩
      (relocAt_none_of_range (F := 48352) (len := 8) (by decide +kernel) (by omega) (by omega))
      (by decide +kernel)
  have f1 : (P pl ex).fetchMem s.mem (pl.base + BitVec.ofNat 64 48356) =
      some (.cbz .W64 false (.gpr 1#5) 0x000000000000124c#64) :=
    fetch_slice hP hCL sl_head 1 48356 (by rfl) ⟨by omega, by omega, by omega⟩
      (relocAt_none_of_range (F := 48352) (len := 8) (by decide +kernel) (by omega) (by omega))
      (by decide +kernel)
  rw [← mkS_self s, hpc]
  refine Reach.mk hrun f0 ?_
  rw [ex_hint, pc4]
  refine Reach.mk hrun f1 ?_
  rw [ex_cbz 1#5 (by decide), if_neg h1, pc4]
  exact k

theorem eff_stpD_pre (t : State) (a c : BitVec 5) (o : BitVec 64) :
    eff (.stpSimd .D64 a c (.PreIndex .sp o)) t =
      mkS t (t.pc + 4#64) t.regs.regs (t.sp + o) t.pstate
        ((t.mem.write64 (t.sp + o) ((t.vregs.regs a).truncate 64)).write64 (t.sp + o + 8#64)
          ((t.vregs.regs c).truncate 64)) t.vregs.regs := by
  delta eff; dsimp only; simp only [evalAddrMode, wbk, stepBytes, Memory.writeSimdSized, State.readVReg128,
    State.readReg64, State.setMem, State.writeReg64, State.advancePC]
  rfl

theorem eff_stpD_off (t : State) (a c : BitVec 5) (o : BitVec 64) :
    eff (.stpSimd .D64 a c (.Offset .sp o)) t =
      mkS t (t.pc + 4#64) t.regs.regs t.sp t.pstate
        ((t.mem.write64 (t.sp + o) ((t.vregs.regs a).truncate 64)).write64 (t.sp + o + 8#64)
          ((t.vregs.regs c).truncate 64)) t.vregs.regs := by
  delta eff; dsimp only; simp only [evalAddrMode, wbk, stepBytes, Memory.writeSimdSized, State.readVReg128,
    State.readReg64, State.setMem, State.advancePC]
  rfl

def wPro : List (BitVec 32) := [1840981992#32, 3544448041#32, 2852389872#32, 2852455400#32, 1828794346#32, 1828861932#32, 1828929518#32, 3539484677#32]
def iPro : List Instr :=
  (.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64)) ::
  (.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) 3 63) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0xc200#16 48) :: []

theorem sPro : Slice 48360 wPro := slice_of sBig 2 (by decide) (by decide +kernel) (by decide +kernel)
theorem dPro : wPro.map decode = iPro.map some := by decide +kernel
theorem gPro : ∀ i ∈ iPro, Good i := by
  unfold iPro
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem sStp : Slice 48392 [2835644389#32] := slice_of sBig 10 (by decide) (by decide +kernel) (by decide +kernel)

def wEpi : List (BitVec 32) := [1832988650#32, 1833056236#32, 1833123822#32, 1824860136#32]
def iEpi : List Instr :=
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000050#64)) :: []

theorem sEpi : Slice 53020 wEpi := slice_of sBig 1167 (by decide) (by decide +kernel) (by decide +kernel)
theorem dEpi : wEpi.map decode = iEpi.map some := by decide +kernel
theorem gEpi : ∀ i ∈ iEpi, Good i := by
  unfold iEpi
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem sRet : Slice 53036 [3596551104#32] := slice_of sBig 1171 (by decide) (by decide +kernel) (by decide +kernel)

theorem f_ldpOff (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.ldpSimd .D64 a c (.Offset .sp o)) t
    t'.regs = t.regs ∧ t'.sp = t.sp ∧ t'.mem = t.mem := ⟨rfl, rfl, rfl⟩

theorem f_ldpPost (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.ldpSimd .D64 a c (.PostIndex .sp o)) t
    t'.regs = t.regs ∧ t'.mem = t.mem := ⟨rfl, rfl⟩

/-- `ldp d10..d15`, `ldp d8, d9, [sp], #0x50`, `ret`. -/
theorem reach_epilogue {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 53020) (hal : s.spAligned = true)
    (hr : Rd s.mem s.sp 80)
    (h : ∀ s' : State, s'.status = .Running → s'.pc = s.regs.regs 30#5 → s'.mem = s.mem →
      Reach (P pl ex) s' Q) : Reach (P pl ex) s Q := by
  have ok : ∀ t : State, t.sp = s.sp → t.mem = s.mem → ∀ k : Nat, k + 16 ≤ 80 →
      t.spAligned = true ∧ t.mem.canRead (t.sp + BitVec.ofNat 64 k) 8 = true ∧
      t.mem.canRead (t.sp + BitVec.ofNat 64 k + 8#64) 8 = true := fun t h1 h2 k hk => by
    refine ⟨?_, ?_, ?_⟩
    · unfold State.spAligned at hal ⊢; rwa [h1]
    · rw [h1, h2]; exact hr k 8 (by omega)
    · rw [h1, h2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hr (k + 8) 8 (by omega)
  refine reach_block' hP sEpi dEpi gEpi (by omega) (by decide) (by decide +kernel) hrun hCL hpc ?_
  unfold iEpi
  refine ⟨ok s rfl rfl 16 (by omega), ?_⟩
  obtain ⟨r1, p1, m1⟩ := f_ldpOff s 10#5 11#5 0x10#64
  generalize eff (.ldpSimd .D64 10#5 11#5 (.Offset .sp 0x10#64)) s = t1 at r1 p1 m1 ⊢
  refine ⟨ok t1 p1 m1 32 (by omega), ?_⟩
  obtain ⟨r2, p2, m2⟩ := f_ldpOff t1 12#5 13#5 0x20#64
  generalize eff (.ldpSimd .D64 12#5 13#5 (.Offset .sp 0x20#64)) t1 = t2 at r2 p2 m2 ⊢
  refine ⟨ok t2 (p2.trans p1) (m2.trans m1) 48 (by omega), ?_⟩
  obtain ⟨r3, p3, m3⟩ := f_ldpOff t2 14#5 15#5 0x30#64
  generalize eff (.ldpSimd .D64 14#5 15#5 (.Offset .sp 0x30#64)) t2 = t3 at r3 p3 m3 ⊢
  have c := ok t3 (p3.trans (p2.trans p1)) (m3.trans (m2.trans m1)) 0 (by omega)
  rw [show t3.sp + BitVec.ofNat 64 0 = t3.sp from BitVec.add_zero _] at c
  refine ⟨c, ?_⟩
  obtain ⟨r4, m4⟩ := f_ldpPost t3 8#5 9#5 0x50#64
  generalize eff (.ldpSimd .D64 8#5 9#5 (.PostIndex .sp 0x50#64)) t3 = t4 at r4 m4 ⊢
  intro hrun' hpc' hCL'
  have f := fetch1 (ex := ex) hP sRet (i := .ret (.gpr 30#5)) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL'
  have hpc2 : t4.pc = pl.base + BitVec.ofNat 64 53036 := hpc'
  rw [← hpc2] at f
  rw [← mkS_self t4]
  refine Reach.mk hrun' f ?_
  rw [ex_ret]
  refine h _ hrun' ?_ (m4.trans (m3.trans (m2.trans m1)))
  show t4.regs.regs 30#5 = s.regs.regs 30#5
  rw [r4, r3, r2, r1]

end AesGcmKenc
end

section
/-! # The prologue 0x8..0x2c: register saves, `x9`, `x16`, `x8`, `x5`, the reduction constant -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmCe

theorem f_stpPre (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.stpSimd .D64 a c (.PreIndex .sp o)) t
    t'.regs.regs = t.regs.regs ∧ t'.sp = t.sp + o ∧
      t'.mem = (t.mem.write64 (t.sp + o) ((t.vregs.regs a).truncate 64)).write64 (t.sp + o + 8#64)
        ((t.vregs.regs c).truncate 64) := by
  intro t'
  simp only [t', eff_stpD_pre]
  exact ⟨rfl, rfl, rfl⟩

theorem f_stpOff (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.stpSimd .D64 a c (.Offset .sp o)) t
    t'.regs.regs = t.regs.regs ∧ t'.sp = t.sp ∧
      t'.mem = (t.mem.write64 (t.sp + o) ((t.vregs.regs a).truncate 64)).write64 (t.sp + o + 8#64)
        ((t.vregs.regs c).truncate 64) := by
  intro t'
  simp only [t', eff_stpD_off]
  exact ⟨rfl, rfl, rfl⟩

theorem f_ubfm (t : State) :
    let t' := eff (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 1#5) 3 63) t
    t'.regs.regs = upd t.regs.regs 9#5 (t.regs.regs 1#5 >>> 3) ∧ t'.sp = t.sp ∧
      t'.mem = t.mem := by
  intro t'
  have ebf : ∀ x y : BitVec 64, evalBitfield .W64 .UBFM x y 3 63 = y >>> 3 := by
    intro x y
    simp [evalBitfield]
    intro hh
    exact absurd hh (by decide)
  have e : t' = mkS t (t.pc + 4#64) (upd t.regs.regs 9#5 (t.regs.regs 1#5 >>> 3)) t.sp t.pstate
      t.mem t.vregs.regs := by
    show execInstWithSvc id (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 1#5) 3 63) t = _
    refine (congrArg (execInstWithSvc id _) (mkS_self t).symm).trans ?_
    rw [ex_bitfield _ 9#5 1#5 (by decide) (by decide), ebf]
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

theorem or_zero_shl (x : BitVec 64) : 0#64 ||| (x <<< 0) = x := by
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

theorem f_mov16 (t : State) :
    let t' := eff (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 4#5) .LSL 0) t
    t'.regs.regs = upd t.regs.regs 16#5 (t.regs.regs 4#5) ∧ t'.sp = t.sp ∧ t'.mem = t.mem := by
  intro t'
  have e : t'.regs.regs = upd t.regs.regs 16#5 (0#64 ||| (t.regs.regs 4#5 <<< 0)) := rfl
  rw [or_zero_shl] at e
  exact ⟨e, rfl, rfl⟩

theorem f_mov8 (t : State) :
    let t' := eff (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 5#5) .LSL 0) t
    t'.regs.regs = upd t.regs.regs 8#5 (t.regs.regs 5#5) ∧ t'.sp = t.sp ∧ t'.mem = t.mem := by
  intro t'
  have e : t'.regs.regs = upd t.regs.regs 8#5 (0#64 ||| (t.regs.regs 5#5 <<< 0)) := rfl
  rw [or_zero_shl] at e
  exact ⟨e, rfl, rfl⟩

theorem f_movz (t : State) :
    let t' := eff (.moveWide .W64 .MOVZ (.gpr 5#5) 0xc200#16 48) t
    t'.regs.regs = upd t.regs.regs 5#5 0xc200000000000000#64 ∧ t'.sp = t.sp ∧
      t'.mem = t.mem := by
  intro t'
  have e : t' = mkS t (t.pc + 4#64) (upd t.regs.regs 5#5 0xc200000000000000#64) t.sp t.pstate
      t.mem t.vregs.regs := by
    show execInstWithSvc id (.moveWide .W64 .MOVZ (.gpr 5#5) 0xc200#16 48) t = _
    simp [execInstWithSvc, execMoveWide, State.writeReg]
    rfl
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

theorem two_w64 (m : Memory) (x v w : _) (a : BitVec 64) (h : Out a x 16) :
    ((m.write64 x v).write64 (x + 8#64) w).cells a = m.cells a := by
  have h1 : Out a (x + 8#64) 8 := out_shift (k := 8) (j := 8) h (by omega)
  have h0 : Out a x 8 := fun i hi => h i (by omega)
  rw [w64_cells _ _ _ _ h1, w64_cells _ _ _ _ h0]

theorem reach_prologue {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 48360) (b : BitVec 64)
    (hb : s.sp + 0xffffffffffffffb0#64 = b) (hb16 : b &&& 0b1111#64 = 0#64)
    (hal : s.spAligned = true) (hw : Wr s.mem b 80)
    (h : ∀ s' : State, s'.status = .Running → s'.pc = pl.base + BitVec.ofNat 64 48396 →
      (P pl ex).CodeLoaded s'.mem → s'.sp = b → s'.spAligned = true →
      s'.regs.regs = upd (upd (upd (upd s.regs.regs 9#5 (s.regs.regs 1#5 >>> 3)) 16#5
        (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5)) 5#5 0xc200000000000000#64 →
      (∀ a, Out a b 80 → s'.mem.cells a = s.mem.cells a) →
      Mono s.mem s'.mem → Reach (P pl ex) s' Q) : Reach (P pl ex) s Q := by
  have al : ∀ t : State, t.sp = b → t.spAligned = true := fun t ht => by
    simp [State.spAligned, ht, hb16]
  have two : ∀ (m : Memory), Mono s.mem m → ∀ k : Nat, k + 16 ≤ 80 →
      m.canWrite (b + BitVec.ofNat 64 k) 8 = true ∧
      m.canWrite (b + BitVec.ofNat 64 k + 8#64) 8 = true := fun m hm k hk => by
    refine ⟨(hm _ _).2 (hw k 8 (by omega)), ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hm _ _).2 (hw (k + 8) 8 (by omega))
  have fr : ∀ (m : Memory) (k : Nat) (v w : BitVec 64), k + 16 ≤ 80 → ∀ a, Out a b 80 →
      ((m.write64 (b + BitVec.ofNat 64 k) v).write64 (b + BitVec.ofNat 64 k + 8#64) w).cells a
        = m.cells a := fun m k v w hk a ha => two_w64 m _ _ _ a (out_shift ha (by omega))
  have mo : ∀ (m : Memory) (x y : BitVec 64) (v w : BitVec 64),
      Mono m ((m.write64 x v).write64 y w) := fun m x y v w =>
    (mono_write64 _ _ _).trans (mono_write64 _ _ _)
  refine reach_block' hP sPro dPro gPro (by omega) (by decide) (by decide +kernel) hrun hCL hpc ?_
  unfold iPro
  have c0 := two s.mem (Mono.refl _) 0 (by omega)
  rw [show b + BitVec.ofNat 64 0 = b by simp] at c0
  have ok1 : Ok (.stpSimd .D64 8#5 9#5 (.PreIndex .sp 0xffffffffffffffb0#64)) s := by
    refine ⟨hal, ?_⟩
    show s.mem.canWrite (s.sp + 0xffffffffffffffb0#64) 8 = true ∧
      s.mem.canWrite (s.sp + 0xffffffffffffffb0#64 + 8#64) 8 = true
    rw [hb]; exact c0
  refine ⟨ok1, ?_⟩
  obtain ⟨r1, p1, m1⟩ := f_stpPre s 8#5 9#5 0xffffffffffffffb0#64
  rw [hb] at p1 m1
  generalize eff (.stpSimd .D64 8#5 9#5 (.PreIndex .sp 0xffffffffffffffb0#64)) s = t1 at r1 p1 m1 ⊢
  have M1 : Mono s.mem t1.mem := by rw [m1]; exact mo _ _ _ _ _
  have F1 : ∀ a, Out a b 80 → t1.mem.cells a = s.mem.cells a := fun a ha => by
    rw [m1]
    have := fr s.mem 0 ((s.vregs.regs 8#5).truncate 64) ((s.vregs.regs 9#5).truncate 64)
      (by omega) a ha
    rwa [show b + BitVec.ofNat 64 0 = b by simp] at this
  refine ⟨trivial, ?_⟩
  obtain ⟨r2, p2, m2⟩ := f_ubfm t1
  generalize eff (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 1#5) 3 63) t1 = t2 at r2 p2 m2 ⊢
  refine ⟨trivial, ?_⟩
  obtain ⟨r3, p3, m3⟩ := f_mov16 t2
  generalize eff (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 4#5) .LSL 0) t2 = t3 at r3 p3 m3 ⊢
  refine ⟨trivial, ?_⟩
  obtain ⟨r4, p4, m4⟩ := f_mov8 t3
  generalize eff (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 5#5) .LSL 0) t3 = t4 at r4 p4 m4 ⊢
  have sp4 : t4.sp = b := by rw [p4, p3, p2, p1]
  have em4 : t4.mem = t1.mem := by rw [m4, m3, m2]
  have M4 : Mono s.mem t4.mem := by rw [em4]; exact M1
  refine ⟨⟨al _ sp4, by
    show t4.mem.canWrite (t4.sp + 0x10#64) 8 = true ∧ t4.mem.canWrite (t4.sp + 0x10#64 + 8#64) 8 = true
    rw [sp4]; exact two _ M4 16 (by omega)⟩, ?_⟩
  obtain ⟨r5, p5, m5⟩ := f_stpOff t4 10#5 11#5 0x10#64
  rw [sp4] at p5 m5
  generalize eff (.stpSimd .D64 10#5 11#5 (.Offset .sp 0x10#64)) t4 = t5 at r5 p5 m5 ⊢
  have M5 : Mono s.mem t5.mem := by rw [m5]; exact M4.trans (mo _ _ _ _ _)
  have F5 : ∀ a, Out a b 80 → t5.mem.cells a = s.mem.cells a := fun a ha => by
    rw [m5]; exact (fr t4.mem 16 _ _ (by omega) a ha).trans (em4 ▸ F1 a ha)
  refine ⟨⟨al _ p5, by
    show t5.mem.canWrite (t5.sp + 0x20#64) 8 = true ∧ t5.mem.canWrite (t5.sp + 0x20#64 + 8#64) 8 = true
    rw [p5]; exact two _ M5 32 (by omega)⟩, ?_⟩
  obtain ⟨r6, p6, m6⟩ := f_stpOff t5 12#5 13#5 0x20#64
  rw [p5] at p6 m6
  generalize eff (.stpSimd .D64 12#5 13#5 (.Offset .sp 0x20#64)) t5 = t6 at r6 p6 m6 ⊢
  have M6 : Mono s.mem t6.mem := by rw [m6]; exact M5.trans (mo _ _ _ _ _)
  have F6 : ∀ a, Out a b 80 → t6.mem.cells a = s.mem.cells a := fun a ha => by
    rw [m6]; exact (fr t5.mem 32 _ _ (by omega) a ha).trans (F5 a ha)
  refine ⟨⟨al _ p6, by
    show t6.mem.canWrite (t6.sp + 0x30#64) 8 = true ∧ t6.mem.canWrite (t6.sp + 0x30#64 + 8#64) 8 = true
    rw [p6]; exact two _ M6 48 (by omega)⟩, ?_⟩
  obtain ⟨r7, p7, m7⟩ := f_stpOff t6 14#5 15#5 0x30#64
  rw [p6] at p7 m7
  generalize eff (.stpSimd .D64 14#5 15#5 (.Offset .sp 0x30#64)) t6 = t7 at r7 p7 m7 ⊢
  have M7 : Mono s.mem t7.mem := by rw [m7]; exact M6.trans (mo _ _ _ _ _)
  have F7 : ∀ a, Out a b 80 → t7.mem.cells a = s.mem.cells a := fun a ha => by
    rw [m7]; exact (fr t6.mem 48 _ _ (by omega) a ha).trans (F6 a ha)
  refine ⟨trivial, ?_⟩
  obtain ⟨r8, p8, m8⟩ := f_movz t7
  generalize eff (.moveWide .W64 .MOVZ (.gpr 5#5) 0xc200#16 48) t7 = t8 at r8 p8 m8 ⊢
  have sp8 : t8.sp = b := p8.trans p7
  have regs8 : t8.regs.regs = upd (upd (upd (upd s.regs.regs 9#5 (s.regs.regs 1#5 >>> 3)) 16#5
      (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5)) 5#5 0xc200000000000000#64 := by
    rw [r8, r7, r6, r5, r4, r3, r2, r1]
    rfl
  intro hrun' hpc' hCL'
  have hpc2 : t8.pc = pl.base + BitVec.ofNat 64 48392 := hpc'
  have f := fetch1 (ex := ex) hP sStp
    (i := .stp .W64 (.gpr 5#5) .xzr (.Offset .sp 0x40#64)) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL'
  rw [← hpc2] at f
  have M8 : Mono s.mem t8.mem := by rw [m8]; exact M7
  have c := two _ M8 64 (by omega)
  have c1 : t8.mem.canWrite (b + 64#64) 8 = true := c.1
  have c2 : t8.mem.canWrite (b + 64#64 + 8#64) 8 = true := c.2
  let m9 := (t8.mem.write64 (b + 64#64) 0xc200000000000000#64).write64 (b + 64#64 + 8#64) 0#64
  have x5 : t8.regs.regs 5#5 = 0xc200000000000000#64 := by rw [regs8, upd_same]
  have x : execInstWithSvc (evalSvc (P pl ex).svc) (.stp .W64 (.gpr 5#5) .xzr (.Offset .sp 0x40#64))
      t8 = mkS t8 (t8.pc + 4#64) t8.regs.regs t8.sp t8.pstate m9 t8.vregs.regs := by
    have al8 := al _ sp8
    simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, sp8, c1, c2, x5,
      Memory.writeSized, AddrMode.baseReg, State.spAligned, State.readReg, State.readReg64, m9,
      hb16]
    rw [show t8.regs.read 5#5 = 0xc200000000000000#64 from x5, ← sp8]
    rfl
  refine reach_exec hrun' f x ?_
  have M9 : Mono s.mem m9 := M8.trans (mo _ _ _ _ _)
  refine h _ hrun' ?_ ?_ sp8 (al _ sp8) regs8 (fun a ha => ?_) M9
  · show t8.pc + 4#64 = _
    rw [hpc2, pc_add]
  · refine codeLoaded_of hCL' (fun a ha => ?_)
    have o1 : Out a (b + 64#64) 8 := out_of_canWrite c1 ha
    have o2 : Out a (b + 64#64 + 8#64) 8 := out_of_canWrite c2 ha
    exact (w64_cells _ _ _ _ o2).trans (w64_cells _ _ _ _ o1)
  · show m9.cells a = _
    have := fr t8.mem 64 0xc200000000000000#64 0#64 (by omega) a ha
    refine this.trans ?_
    rw [m8]; exact F7 a ha

end AesGcmKenc
end

section
/-! Generated by `gen/branches.py`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem sl_31c : Slice 49412 [1409308330#32] := slice_of sBig 265 (by decide) (by decide +kernel) (by decide +kernel)
theorem br_31c {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 49412)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 52184 else 49416) } Q) :
    Reach (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_31c (i := .bCond (Arm64.CondCode.GE) 0x0000000000000ad4#64) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GE s.pstate then s.pc + 0x0000000000000ad4#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 52184 else 49416) := by
    rw [hf, cond_ge, hpc]
    by_cases h : b.toInt ≤ a.toInt
    · simp only [h, decide_true, if_true]
      have e : pl.base + BitVec.ofNat 64 49412 + 0x0000000000000ad4#64 = pl.base + BitVec.ofNat 64 52184 := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 49412 + 0x0000000000000ad4#64 = BitVec.ofNat 64 52184 by decide]
      exact e
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

theorem sl_c14 : Slice 52236 [1409287660#32] := slice_of sBig 971 (by decide) (by decide +kernel) (by decide +kernel)
theorem br_c14 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52236)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 52424 else 52240) } Q) :
    Reach (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_c14 (i := .bCond (Arm64.CondCode.GT) 0x00000000000000bc#64) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GT s.pstate then s.pc + 0x00000000000000bc#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 52424 else 52240) := by
    rw [hf, cond_gt, hpc]
    by_cases h : b.toInt < a.toInt
    · simp only [h, decide_true, if_true]
      have e : pl.base + BitVec.ofNat 64 52236 + 0x00000000000000bc#64 = pl.base + BitVec.ofNat 64 52424 := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 52236 + 0x00000000000000bc#64 = BitVec.ofNat 64 52424 by decide]
      exact e
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

end AesGcmKenc
end

section
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmKenc

open Arm64 AesGcmFw

def aese (k x : BitVec 128) : BitVec 128 := evalAesOp .AESE x k
def mc (y : BitVec 128) : BitVec 128 := evalAesOp .AESMC y y
/-- One full round: `AESE` then `AESMC`. -/
def rnd (k x : BitVec 128) : BitVec 128 := mc (aese k x)
def pmull (a b : BitVec 128) : BitVec 128 := evalPmull false true a b
def pmull2 (a b : BitVec 128) : BitVec 128 := evalPmull true true a b
/-- `REV32 .16b`. -/
def rev32s (vn : BitVec 128) : BitVec 128 :=
  let esize := 8 <<< (0#2).toNat
  let subLanes := 32 / esize
  let revWord (w : BitVec 32) : BitVec 32 := Id.run do
    let mut acc : BitVec 32 := 0#32
    let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
    for i in [0:subLanes] do
      let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
      acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    return acc
  let w0 := revWord (vn.extractLsb' 0 32)
  let w1 := revWord (vn.extractLsb' 32 32)
  let w2 := revWord (vn.extractLsb' 64 32)
  let w3 := revWord (vn.extractLsb' 96 32)
  w3 ++ w2 ++ w1 ++ w0
/-- `ADD .4s`. -/
def add4s (vn vm : BitVec 128) : BitVec 128 := zipSimdLanes true 32 vn vm (fun a b => a + b)
/-- `EXT #8`. -/
def ext8 (vn vm : BitVec 128) : BitVec 128 := ((vm ++ vn) >>> (8 * 8)).truncate 128
/-- `TRN1`/`TRN2 .2d` (`part` = 0, 1). -/
def trn (part : Nat) (vn vm : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for p in [0:1] do
      acc := acc ||| (getSimdLane vn 64 (2 * p + part) <<< ((2 * p) * 64))
      acc := acc ||| (getSimdLane vm 64 (2 * p + part) <<< ((2 * p + 1) * 64))
    return acc

end AesGcmKenc
end

section
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmKenc.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmKenc

/-- Insert the 64-bit lane `e` (low bits) at lane `i`. -/
def setLane (d : BitVec 128) (i : Nat) (e : BitVec 128) : BitVec 128 :=
  (d &&& ~~~(((1#128 <<< 64) - 1#128) <<< (i * 64))) ||| (e <<< (i * 64))

/-- `BIF`: keep `d` where `m` is set, take `n` elsewhere. -/
def vbif (d n m : BitVec 128) : BitVec 128 := d ^^^ ((d ^^^ n) &&& ~~~m)

/-- `EOR` on the low halves (`.8b`). -/
def xor8 (a b : BitVec 128) : BitVec 128 := ((a ^^^ b).truncate 64).zeroExtend 128

/-- Lane-wise 32-bit subtraction. -/
def sub4s (vn vm : BitVec 128) : BitVec 128 :=
  Arm64.zipSimdLanes true 32 vn vm (fun a b => a - b)

namespace T

open Arm64 AesGcmFw

/-- `CSEL` after `CMP x, y`. -/
def csel64 (c : Arm64.CondCode) (x y a b : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds c (Arm64.AddWithCarry64 x (~~~y) true).2 = true then a else b

/-- 64-bit values. -/
inductive A where
  | reg (n : BitVec 5)
  | sp
  | lit (v : BitVec 64)
  | add (a : A) (off : BitVec 64)
  | addr (a b : A)
  | sub (a b : A)
  | and (a b : A)
  | lsr (a : A) (k : Nat)
  | lsrv (a b : A)
  | csel (c : CondCode) (x y a b : A)
  deriving DecidableEq

mutual
/-- 128-bit values. -/
inductive E where
  | v (j : BitVec 5)
  | zero
  | aese (k x : E)
  | mc (y : E)
  | pmull (a b : E)
  | pmull2 (a b : E)
  | xor (a b : E)
  | xor8 (a b : E)
  | xor3 (a b c : E)
  | or (a b : E)
  | and (a b : E)
  | bif (d n m : E)
  | add4s (a b : E)
  | sub4s (a b : E)
  | rev64 (a : E)
  | rev32 (a : E)
  | ext8 (a b : E)
  | trn (p : Nat) (a b : E)
  | insX (i : Nat) (x : A) (d : E)
  | insE (i j : Nat) (n d : E)
  | q (m : M) (a : A)
  | d (m : M) (a : A)
/-- Memories. -/
inductive M where
  | init
  | w128 (m : M) (a : A) (v : E)
end

deriving instance DecidableEq for E, M

def A.den (s : State) : A → BitVec 64
  | .reg n => s.regs.regs n
  | .sp => s.sp
  | .lit v => v
  | .add a off => a.den s + off
  | .addr a b => a.den s + b.den s
  | .sub a b => a.den s - b.den s
  | .and a b => a.den s &&& b.den s
  | .lsr a k => a.den s >>> k
  | .lsrv a b => a.den s >>> ((b.den s).toNat % 64)
  | .csel c x y a b => csel64 c (x.den s) (y.den s) (a.den s) (b.den s)

mutual
def E.den (s : State) : E → BitVec 128
  | .v j => s.vregs.regs j
  | .zero => 0#128
  | .aese k x => AesGcmKenc.aese (k.den s) (x.den s)
  | .mc y => AesGcmKenc.mc (y.den s)
  | .pmull a b => AesGcmKenc.pmull (a.den s) (b.den s)
  | .pmull2 a b => AesGcmKenc.pmull2 (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .xor8 a b => AesGcmKenc.xor8 (a.den s) (b.den s)
  | .xor3 a b c => a.den s ^^^ b.den s ^^^ c.den s
  | .or a b => a.den s ||| b.den s
  | .and a b => a.den s &&& b.den s
  | .bif d n m => AesGcmKenc.vbif (d.den s) (n.den s) (m.den s)
  | .add4s a b => AesGcmKenc.add4s (a.den s) (b.den s)
  | .sub4s a b => AesGcmKenc.sub4s (a.den s) (b.den s)
  | .rev64 a => AesGcmFw.rev64 (a.den s)
  | .rev32 a => AesGcmKenc.rev32s (a.den s)
  | .ext8 a b => AesGcmKenc.ext8 (a.den s) (b.den s)
  | .trn p a b => AesGcmKenc.trn p (a.den s) (b.den s)
  | .insX i x d => setLane (d.den s) i (((x.den s).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))
  | .insE i j n d => setLane (d.den s) i (getSimdLane (n.den s) 64 j)
  | .q m a => (m.den s).read128 (a.den s)
  | .d m a => (m.den s).readSimdSized .D64 (a.den s)
def M.den (s : State) : M → Memory
  | .init => s.mem
  | .w128 m a v => (m.den s).write128 (a.den s) (v.den s)
end

structure SSt where
  v : BitVec 5 → E
  x : BitVec 5 → A
  m : M
  /-- operands of the last `SUBS`, if any -/
  f : Option (A × A)

def init : SSt := ⟨.v, .reg, .init, none⟩

def flagsDen (s : State) : Option (A × A) → PState
  | none => s.pstate
  | some (a, b) => (AddWithCarry64 (a.den s) (~~~(b.den s)) true).2

def SSt.setV (σ : SSt) (d : BitVec 5) (e : E) : SSt := { σ with v := upd σ.v d e }
def SSt.setX (σ : SSt) (n : BitVec 5) (a : A) : SSt := { σ with x := upd σ.x n a }

/-- One instruction; `none` on a shape that is not supported. -/
def sstep (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .aes .AESE d n => some (σ.setV d (.aese (σ.v n) (σ.v d)))
  | .aes .AESMC d n => if d = n then some (σ.setV d (.mc (σ.v n))) else none
  | .simdPmull false true m n d => some (σ.setV d (.pmull (σ.v n) (σ.v m)))
  | .simdPmull true true m n d => some (σ.setV d (.pmull2 (σ.v n) (σ.v m)))
  | .cryptoSha3FourReg false m a n d => some (σ.setV d (.xor3 (σ.v n) (σ.v m) (σ.v a)))
  | .simdThreeSame true true 0#2 m 3#5 n d => some (σ.setV d (.xor (σ.v n) (σ.v m)))
  | .simdThreeSame false true 0#2 m 3#5 n d => some (σ.setV d (.xor8 (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 3#5 n d => some (σ.setV d (.or (σ.v n) (σ.v m)))
  | .simdThreeSame true false 0#2 m 3#5 n d => some (σ.setV d (.and (σ.v n) (σ.v m)))
  | .simdThreeSame true true 3#2 m 3#5 n d => some (σ.setV d (.bif (σ.v d) (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 16#5 n d => some (σ.setV d (.add4s (σ.v n) (σ.v m)))
  | .simdThreeSame true true 2#2 m 16#5 n d => some (σ.setV d (.sub4s (σ.v n) (σ.v m)))
  | .simdTwoRegMisc true false 0#2 0#5 n d => some (σ.setV d (.rev64 (σ.v n)))
  | .simdTwoRegMisc true true 0#2 0#5 n d => some (σ.setV d (.rev32 (σ.v n)))
  | .simdExt true m 8#4 n d => some (σ.setV d (.ext8 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 2#3 n d => some (σ.setV d (.trn 0 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 6#3 n d => some (σ.setV d (.trn 1 (σ.v n) (σ.v m)))
  | .simdImmShift true false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdImmShift false false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdInsDup true false 24#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 1 (σ.x n) (σ.v d)))
  | .simdInsDup true false 8#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 0 (σ.x n) (σ.v d)))
  | .simdInsDup true true 8#5 8#4 n d => some (σ.setV d (.insE 0 1 (σ.v n) (σ.v d)))
  | .simdInsDup true true 24#5 0#4 n d => some (σ.setV d (.insE 1 0 (σ.v n) (σ.v d)))
  | .ldrSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (.add (σ.x n) off)))
  | .ldrSimd .D64 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.d σ.m (.add (σ.x n) off)))
  | .ldrSimd .Q128 t (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setX n (.add (σ.x n) off)).setV t (.q σ.m (σ.x n)))
  | .strSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (.add (σ.x n) off) (σ.v t) }
  | .ldpSimd .Q128 a b (.Offset (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setV a (.q σ.m (.add (σ.x n) off))).setV b (.q σ.m (.add (.add (σ.x n) off) 16#64)))
  | .ldpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (((σ.setX n (.add (σ.x n) off)).setV a (.q σ.m (σ.x n))).setV b
        (.q σ.m (.add (σ.x n) 16#64)))
  | .stpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v b) }).setX n
        (.add (σ.x n) off))
  | .simdLdSt1Multi true true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (σ.x n)))
  | .simdLdSt1Multi false true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (σ.x n) (σ.v t) }
  | .simdLdSt1Multi false true _ 1 (.gpr n) true 31#5 t =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 σ.m (σ.x n) (σ.v t) }).setX n (.add (σ.x n) 16#64))
  | .addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0 =>
    if n = 31#5 ∨ k = 31#5 then none else some { σ with f := some (σ.x n, σ.x k) }
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.addr (σ.x n) (σ.x k)))
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR 3 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      some (σ.setX d (.addr (σ.x n) (.lsr (σ.x k) 3)))
  | .addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (σ.x n) (σ.x k)))
  | .addSubShift .W64 .SUB (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (.lit 0#64) (σ.x k)))
  | .addSubImm .W64 .SUBS .xzr (.gpr n) imm false =>
    if n = 31#5 then none else some { σ with f := some (σ.x n, .lit (imm.zeroExtend 64)) }
  | .addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else
      some (σ.setX d (.sub (σ.x n) (.lit (imm.zeroExtend 64))))
  | .addSubImm .W64 .ADD (.gpr d) .sp imm false =>
    if d = 31#5 then none else some (σ.setX d (.add .sp (imm.zeroExtend 64)))
  | .logicalImm .W64 .AND (.gpr d) (.gpr n) mask =>
    if d = 31#5 ∨ n = 31#5 then none else some (σ.setX d (.and (σ.x n) (.lit mask)))
  | .logicalShift .W64 .ORR (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (σ.x k))
  | .logicalShift .W64 .ORN (.gpr d) .xzr .xzr .LSL 0 =>
    if d = 31#5 then none else some (σ.setX d (.lit (~~~(0#64))))
  | .moveWide .W64 .MOVZ (.gpr d) imm k =>
    if d = 31#5 then none else some (σ.setX d (.lit ((imm.zeroExtend 64) <<< k)))
  | .dataProc2 .W64 .LSRV (.gpr d) (.gpr n) (.gpr k) =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.lsrv (σ.x n) (σ.x k)))
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (σ.x k)))
      | none => none
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) .xzr c =>
    if d = 31#5 ∨ n = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (.lit 0#64)))
      | none => none
  | _ => none

def run : List Instr → SSt → Option SSt
  | [], σ => some σ
  | i :: is, σ => (sstep i σ).bind (run is)

structure Agree (s0 s : State) (σ : SSt) : Prop where
  v : ∀ j, s.vregs.regs j = (σ.v j).den s0
  x : ∀ n, s.regs.regs n = (σ.x n).den s0
  m : s.mem = σ.m.den s0
  f : s.pstate = flagsDen s0 σ.f
  sp : s.sp = s0.sp

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl, rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f,
    hs.trans h.sp⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl rfl

/-- An integer instruction that writes one register and moves `pc`. -/
theorem agree_int {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0)
    (e : s' = (s.writeReg64 (.gpr n) x).advancePC) : Agree s0 s' (σ.setX n a) := by
  subst e
  exact agree_same (agree_writeX h n hn a x hx) rfl rfl rfl rfl rfl

theorem eff_int (i : Instr) (s : State) (hi : isMem i = false) : eff i s = execInstWithSvc id i s := by
  cases i <;> first | rfl | (simp [isMem] at hi)

theorem eff_mk (i : Instr) (s : State) (hi : isMem i = false) :
    eff i s = execInstWithSvc id i (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
  rw [AesGcmFw.mkS_self, eff_int i s hi]

theorem mk_int (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    mkS s (s.pc + 4#64) (upd s.regs.regs n x) s.sp s.pstate s.mem s.vregs.regs =
      (s.writeReg64 (.gpr n) x).advancePC := by
  rw [writeGpr s n hn]; rfl

theorem ex_mov_fast {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (svc : State → State) (d n : BitVec 5)
    (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  delta execInstWithSvc
  dsimp only
  simp [execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn]

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  -- BULLETS
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 24#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      delta eff; dsimp only
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 8#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      delta eff; dsimp only
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d
    have e : eff (.simdInsDup true true 8#5 8#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (getSimdLane (s.vregs.regs n) 64 1))).advancePC := by
      delta eff; dsimp only
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i n d
    have e : eff (.simdInsDup true true 24#5 0#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (getSimdLane (s.vregs.regs n) 64 0))).advancePC := by
      delta eff; dsimp only
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmFw.readGpr_eq s n hn]
  · rename_i t n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine agree_same (agree_write h t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i _ n t hn
    have h0 : Agree s0 (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs t)))
        { σ with m := .w128 σ.m (σ.x n) (σ.v t) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    rw [eff_mk _ _ rfl, AesGcmFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_add_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + (s.regs.regs k >>> 3)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_add_shift d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_sub_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (0#64 - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
      AesGcmFw.awc_sub, hd, hk]
  · rename_i n imm hn
    rw [eff_mk _ _ rfl, AesGcmFw.ex_cmp_imm n hn]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~(imm.zeroExtend 64)) true).2
    rw [← h.x]; rfl
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_sub_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d imm hd
    refine agree_int h d hd _ (s.sp + imm.zeroExtend 64) (by simp only [A.den, h.sp]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_add_gpr_sp d hd]; exact mk_int s d hd _
  · rename_i d n mask hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& mask) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_and_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs k) (by simp only [← h.x]) ?_
    rw [eff_mk _ _ rfl, ex_mov_fast _ d k hd hk]; exact mk_int s d hd _
  · rename_i d hd
    refine agree_int h d hd _ (~~~(0#64)) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
      shift64, hd]
  · rename_i d imm k hd
    refine agree_int h d hd _ ((imm.zeroExtend 64) <<< k) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execMoveWide, State.writeReg, hd]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> ((s.regs.regs k).toNat % 64))
      (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64, hd, hn, hk]
  · rename_i d n k c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else s.regs.regs k)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    exact AesGcmFw.ex_csel c d n k hd hn hk
  · rename_i d n c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else 0#64)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    by_cases hc : ConditionHolds c s.pstate = true <;>
      simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hc]

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmKenc
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wHead : List (BitVec 32) := [2432762858#32, 1279291904#32, 2852717541#32, 3535798319#32, 1325458463#32, 1310203391#32, 3506439333#32, 2457460901#32, 2332033189#32, 1847592990#32, 1321175006#32, 1847593921#32, 1321175006#32, 1847593922#32, 1321175006#32, 1847593923#32, 1321175006#32, 1847593924#32, 1321175006#32, 1847593925#32, 1321175006#32, 2906680602#32, 1847593926#32, 1321175006#32, 1847593927#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 2906745116#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263587#32, 1311271011#32, 1311263590#32, 1311271110#32, 1311263589#32, 1311271077#32, 1311263586#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263617#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 2906812699#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263618#32, 1311270978#32, 2906877210#32, 1311263617#32, 1311270945#32, 1311263620#32, 1311271044#32, 1311263621#32, 1311271077#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263623#32, 1311271143#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 2906941724#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263618#32, 1311270978#32, 1279291507#32, 1846755955#32, 1310722675#32, 2907009307#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263588#32, 1311271044#32, 1311263552#32, 1311270912#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263590#32, 1311271110#32, 1311263620#32, 1311271044#32, 2907073818#32, 1311263621#32, 1311271077#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263616#32, 1311270912#32, 1311263619#32, 1311271011#32, 1311263623#32, 1311271143#32, 1321175006#32, 1036007708#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263586#32, 1311263585#32, 1311263588#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263584#32, 1311263589#32, 1311263590#32, 1311263591#32, 1311263587#32, 2336295940#32, 3942973471#32]
def iHead : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.sp) 0x040#12 false) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 32) ::
  (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x00#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0f#5 0x1f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffff80#64) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x00#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :: []

theorem sHead : Slice 48396 wHead := slice_of sBig 11 (by decide) (by decide +kernel) (by decide +kernel)
theorem dHead : wHead.map decode = iHead.map some := by decide +kernel
theorem gHead : ∀ i ∈ iHead, Good i := by
  unfold iHead
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainHead (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [16#5, 8#5, 3#5] s d (runI iHead s) → d 16#5 = 0 → d 8#5 = 0 → d 3#5 = 0 → Q (runI iHead s)) :
    chain Q iHead s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [16#5, 8#5, 3#5] iHead (fun _ => 0) d acc ∧ (d 16#5 = 0 ∧ d 8#5 = 0 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iHead
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ld1 0x0#2 0x00#5 0x00#5 0x10#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1a#5 0x1b#5 0x08#5 0x0000000000000000#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1c#5 0x1a#5 0x08#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1b#5 0x1c#5 0x08#5 0x0000000000000040#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1a#5 0x1b#5 0x08#5 0x0000000000000060#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1c#5 0x1a#5 0x08#5 0x0000000000000080#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ld1 0x0#2 0x00#5 0x13#5 0x03#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1b#5 0x1c#5 0x08#5 0x00000000000000a0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1a#5 0x1b#5 0x08#5 0x00000000000000c0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x1c#5 0x08#5 0x00000000000000e0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hIv.perm (by decide) | with_reducible exact hK.perm (by decide) | with_reducible exact hXi.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachHead {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 48396) (hal : s.spAligned = true)
    (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iHead s).status = .Running →
      (runI iHead s).pc = pl.base + BitVec.ofNat 64 49412 →
      (P pl ex).CodeLoaded (runI iHead s).mem → (runI iHead s).sp = s.sp →
      Mono s.mem (runI iHead s).mem → Reach (P pl ex) (runI iHead s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sHead dHead gHead (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainHead s _ hal hIv hK hXi (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Head`
(function offsets 0x2c to 0x424) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.HeadSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iHead T.init).getD T.init

theorem sym_ok : (T.run iHead T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iHead s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iHead T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.reg 0#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iHead s).regs.regs 0#5 =
    (s.regs.regs 0#5) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iHead s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iHead s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x4 : sym.x 4#5 = (.addr (.reg 0#5) (.lsr (.reg 1#5) 3)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x4 (s : State) : (runI iHead s).regs.regs 4#5 =
    ((s.regs.regs 0#5) + ((s.regs.regs 1#5) >>> 3)) := by
  rw [(agree s).x, sym_x4]; simp only [T.A.den]

theorem sym_x5 : sym.x 5#5 = (.addr (.and (.sub (.reg 9#5) (.lit ((0x001#12).zeroExtend 64))) (.lit (0xffffffffffffff80#64))) (.reg 0#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iHead s).regs.regs 5#5 =
    ((((s.regs.regs 9#5) - ((0x001#12).zeroExtend 64)) &&& (0xffffffffffffff80#64)) + (s.regs.regs 0#5)) := by
  rw [(agree s).x, sym_x5]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.add .sp ((0x040#12).zeroExtend 64)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iHead s).regs.regs 10#5 =
    (s.sp + ((0x040#12).zeroExtend 64)) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iHead s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iHead s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iHead s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 0#5) ∧ p.2 = (.addr (.and (.sub (.reg 9#5) (.lit ((0x001#12).zeroExtend 64))) (.lit (0xffffffffffffff80#64))) (.reg 0#5)))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.reg 0#5), (.addr (.and (.sub (.reg 9#5) (.lit ((0x001#12).zeroExtend 64))) (.lit (0xffffffffffffff80#64))) (.reg 0#5))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iHead s).pstate =
    (AddWithCarry64 (s.regs.regs 0#5) (~~~((((s.regs.regs 9#5) - ((0x001#12).zeroExtend 64)) &&& (0xffffffffffffff80#64)) + (s.regs.regs 0#5))) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmKenc.HeadSeg
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wTStart : List (BitVec 32) := [2907071608#32, 1847149369#32, 3405774981#32, 1019282440#32, 2906936436#32, 1846821524#32, 1846755952#32, 2907004022#32, 1846952662#32, 1847018231#32, 1320951709#32, 4043423935#32, 3456136457#32]
def iTStart : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x18#5 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x08#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x14#5 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x10#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x16#5 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x1d#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x070#12 false) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1d#5 0x08#5 0x09#5) :: []

theorem sTStart : Slice 52184 wTStart := slice_of sBig 958 (by decide) (by decide +kernel) (by decide +kernel)
theorem dTStart : wTStart.map decode = iTStart.map some := by decide +kernel
theorem gTStart : ∀ i ∈ iTStart, Good i := by
  unfold iTStart
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainTStart (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 3#5] s d (runI iTStart s) → d 0#5 = 16 → d 3#5 = 0 → Q (runI iTStart s)) :
    chain Q iTStart s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 3#5] iTStart (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iTStart
      exact
      (Sim.cons (one_ldp_off 0x18#5 0x19#5 0x03#5 0x00000000000000c0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x08#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_ldp_off 0x14#5 0x15#5 0x03#5 0x0000000000000080#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x16#5 0x17#5 0x03#5 0x00000000000000a0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      Sim.nil _ _)))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hI.perm (by decide) | with_reducible exact hH.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachTStart {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52184) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : (runI iTStart s).status = .Running →
      (runI iTStart s).pc = pl.base + BitVec.ofNat 64 52236 →
      (P pl ex).CodeLoaded (runI iTStart s).mem → (runI iTStart s).sp = s.sp →
      Mono s.mem (runI iTStart s).mem → Reach (P pl ex) (runI iTStart s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sTStart dTStart gTStart (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainTStart s _ hal hI hH (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `TStart`
(function offsets 0xef8 to 0xf2c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.TStartSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iTStart T.init).getD T.init

theorem sym_ok : (T.run iTStart T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iTStart s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iTStart T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iTStart s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iTStart s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iTStart s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iTStart s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iTStart s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iTStart s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iTStart s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.sub (.reg 4#5) (.reg 0#5)) ∧ p.2 = (.lit ((0x070#12).zeroExtend 64)))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.sub (.reg 4#5) (.reg 0#5)), (.lit ((0x070#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iTStart s).pstate =
    (AddWithCarry64 ((s.regs.regs 4#5) - (s.regs.regs 0#5)) (~~~((0x070#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmKenc.TStartSeg
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wStage1 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 1019282441#32, 1324998929#32, 1846035739#32, 1846036242#32, 251716624#32, 774381435#32, 3456202025#32, 250798962#32, 251257107#32]
def iStage1 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) :: []

theorem sStage1 : Slice 52424 wStage1 := slice_of sBig 1018 (by decide) (by decide +kernel) (by decide +kernel)
theorem dStage1 : wStage1.map decode = iStage1.map some := by decide +kernel
theorem gStage1 : ∀ i ∈ iStage1, Good i := by
  unfold iStage1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainStage1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage1 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage1 s)) :
    chain Q iStage1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage1 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage1
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hI.perm (by decide) | with_reducible exact hO.perm (by decide) | with_reducible exact hH.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52424) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : (runI iStage1 s).status = .Running →
      (runI iStage1 s).pc = pl.base + BitVec.ofNat 64 52472 →
      (P pl ex).CodeLoaded (runI iStage1 s).mem → (runI iStage1 s).sp = s.sp →
      Mono s.mem (runI iStage1 s).mem → Reach (P pl ex) (runI iStage1 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage1 dStage1 gStage1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage1 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage1`
(function offsets 0xfe8 to 0x1018) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.Stage1Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iStage1 T.init).getD T.init

theorem sym_ok : (T.run iStage1 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage1 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage1 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage1 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage1 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iStage1 s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iStage1 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iStage1 s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iStage1 s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage1 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKenc.Stage1Seg
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wStage2 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 251126042#32, 1846035739#32, 1324867868#32, 1019282441#32, 1849302643#32, 774381435#32, 251192187#32, 3456267561#32, 251716624#32, 1849368146#32, 1849433649#32]
def iStage2 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

theorem sStage2 : Slice 52472 wStage2 := slice_of sBig 1030 (by decide) (by decide +kernel) (by decide +kernel)
theorem dStage2 : wStage2.map decode = iStage2.map some := by decide +kernel
theorem gStage2 : ∀ i ∈ iStage2, Good i := by
  unfold iStage2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainStage2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage2 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage2 s)) :
    chain Q iStage2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage2 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage2
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hI.perm (by decide) | with_reducible exact hO.perm (by decide) | with_reducible exact hH.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage2 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52472) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : (runI iStage2 s).status = .Running →
      (runI iStage2 s).pc = pl.base + BitVec.ofNat 64 52528 →
      (P pl ex).CodeLoaded (runI iStage2 s).mem → (runI iStage2 s).sp = s.sp →
      Mono s.mem (runI iStage2 s).mem → Reach (P pl ex) (runI iStage2 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage2 dStage2 gStage2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage2 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage2`
(function offsets 0x1018 to 0x1050) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.Stage2Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iStage2 T.init).getD T.init

theorem sym_ok : (T.run iStage2 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage2 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage2 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage2 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage2 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iStage2 s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iStage2 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iStage2 s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iStage2 s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage2 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKenc.Stage2Seg
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wStage3 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 1846035739#32, 1324802332#32, 1849433649#32, 774381435#32, 1847068539#32, 1019282441#32, 251060506#32, 1324737403#32, 251716624#32, 1849302643#32, 1849368146#32, 3456333097#32]
def iStage3 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x09#5) :: []

theorem sStage3 : Slice 52528 wStage3 := slice_of sBig 1044 (by decide) (by decide +kernel) (by decide +kernel)
theorem dStage3 : wStage3.map decode = iStage3.map some := by decide +kernel
theorem gStage3 : ∀ i ∈ iStage3, Good i := by
  unfold iStage3
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainStage3 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage3 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage3 s)) :
    chain Q iStage3 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage3 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage3
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _)))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hI.perm (by decide) | with_reducible exact hO.perm (by decide) | with_reducible exact hH.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage3 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52528) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : (runI iStage3 s).status = .Running →
      (runI iStage3 s).pc = pl.base + BitVec.ofNat 64 52588 →
      (P pl ex).CodeLoaded (runI iStage3 s).mem → (runI iStage3 s).sp = s.sp →
      Mono s.mem (runI iStage3 s).mem → Reach (P pl ex) (runI iStage3 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage3 dStage3 gStage3 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage3 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage3`
(function offsets 0x1050 to 0x108c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.Stage3Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iStage3 T.init).getD T.init

theorem sym_ok : (T.run iStage3 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage3 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage3 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage3 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage3 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iStage3 s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iStage3 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iStage3 s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iStage3 s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage3 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKenc.Stage3Seg
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wStage4 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 1324671260#32, 3456398633#32, 250929434#32, 774381435#32, 1849302643#32, 250995579#32, 251716624#32, 1849368146#32, 1849433649#32]
def iStage4 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

theorem sStage4 : Slice 52588 wStage4 := slice_of sBig 1059 (by decide) (by decide +kernel) (by decide +kernel)
theorem dStage4 : wStage4.map decode = iStage4.map some := by decide +kernel
theorem gStage4 : ∀ i ∈ iStage4, Good i := by
  unfold iStage4
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainStage4 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage4 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage4 s)) :
    chain Q iStage4 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage4 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage4
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hI.perm (by decide) | with_reducible exact hO.perm (by decide) | with_reducible exact hH.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage4 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52588) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : (runI iStage4 s).status = .Running →
      (runI iStage4 s).pc = pl.base + BitVec.ofNat 64 52644 →
      (P pl ex).CodeLoaded (runI iStage4 s).mem → (runI iStage4 s).sp = s.sp →
      Mono s.mem (runI iStage4 s).mem → Reach (P pl ex) (runI iStage4 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage4 dStage4 gStage4 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage4 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage4`
(function offsets 0x108c to 0x10c4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.Stage4Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iStage4 T.init).getD T.init

theorem sym_ok : (T.run iStage4 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage4 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage4 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage4 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage4 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iStage4 s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iStage4 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iStage4 s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iStage4 s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage4 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKenc.Stage4Seg
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wStage5 : List (BitVec 32) := [1285517385#32, 1036000377#32, 1847149369#32, 1310722344#32, 1848646920#32, 1846035739#32, 1324998940#32, 1849433649#32, 774381435#32, 1035999352#32, 1847068539#32, 1019282441#32, 1324934011#32, 251257114#32, 3456464169#32, 251716624#32, 1849368146#32, 1849302643#32]
def iStage5 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: []

theorem sStage5 : Slice 52644 wStage5 := slice_of sBig 1073 (by decide) (by decide +kernel) (by decide +kernel)
theorem dStage5 : wStage5.map decode = iStage5.map some := by decide +kernel
theorem gStage5 : ∀ i ∈ iStage5, Good i := by
  unfold iStage5
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainStage5 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage5 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage5 s)) :
    chain Q iStage5 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage5 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage5
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_ldr_off 0x19#5 0x03#5 0x0000000000000070#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x18#5 0x03#5 0x0000000000000060#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hI.perm (by decide) | with_reducible exact hO.perm (by decide) | with_reducible exact hH.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage5 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52644) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : (runI iStage5 s).status = .Running →
      (runI iStage5 s).pc = pl.base + BitVec.ofNat 64 52716 →
      (P pl ex).CodeLoaded (runI iStage5 s).mem → (runI iStage5 s).sp = s.sp →
      Mono s.mem (runI iStage5 s).mem → Reach (P pl ex) (runI iStage5 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage5 dStage5 gStage5 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage5 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage5`
(function offsets 0x10c4 to 0x110c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.Stage5Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iStage5 T.init).getD T.init

theorem sym_ok : (T.run iStage5 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage5 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage5 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage5 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage5 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iStage5 s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iStage5 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iStage5 s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iStage5 s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage5 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKenc.Stage5Seg
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wStage6 : List (BitVec 32) := [1035998327#32, 1847018231#32, 1285517385#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 251716624#32, 1324867868#32, 3456529705#32, 774381435#32, 1849433649#32, 251192187#32, 251126042#32, 1849368146#32, 1849302643#32]
def iStage6 : List Instr :=
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: []

theorem sStage6 : Slice 52716 wStage6 := slice_of sBig 1091 (by decide) (by decide +kernel) (by decide +kernel)
theorem dStage6 : wStage6.map decode = iStage6.map some := by decide +kernel
theorem gStage6 : ∀ i ∈ iStage6, Good i := by
  unfold iStage6
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainStage6 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage6 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage6 s)) :
    chain Q iStage6 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage6 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage6
      exact
      (Sim.cons (one_ldr_off 0x17#5 0x03#5 0x0000000000000050#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hI.perm (by decide) | with_reducible exact hO.perm (by decide) | with_reducible exact hH.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage6 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52716) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : (runI iStage6 s).status = .Running →
      (runI iStage6 s).pc = pl.base + BitVec.ofNat 64 52780 →
      (P pl ex).CodeLoaded (runI iStage6 s).mem → (runI iStage6 s).sp = s.sp →
      Mono s.mem (runI iStage6 s).mem → Reach (P pl ex) (runI iStage6 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage6 dStage6 gStage6 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage6 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage6`
(function offsets 0x110c to 0x114c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.Stage6Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iStage6 T.init).getD T.init

theorem sym_ok : (T.run iStage6 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage6 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage6 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage6 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage6 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iStage6 s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iStage6 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iStage6 s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iStage6 s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage6 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKenc.Stage6Seg
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wStage7 : List (BitVec 32) := [1285517385#32, 1035997302#32, 1846952662#32, 1310722344#32, 1019282441#32, 1848646920#32, 251716624#32, 1846035739#32, 1324802332#32, 3456595241#32, 1849433649#32, 251060506#32, 774381435#32, 1035996277#32, 1849302643#32, 1847068539#32, 1324737403#32, 1849368146#32]
def iStage7 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

theorem sStage7 : Slice 52780 wStage7 := slice_of sBig 1107 (by decide) (by decide +kernel) (by decide +kernel)
theorem dStage7 : wStage7.map decode = iStage7.map some := by decide +kernel
theorem gStage7 : ∀ i ∈ iStage7, Good i := by
  unfold iStage7
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainStage7 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage7 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage7 s)) :
    chain Q iStage7 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage7 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage7
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_ldr_off 0x16#5 0x03#5 0x0000000000000040#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x15#5 0x03#5 0x0000000000000030#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hI.perm (by decide) | with_reducible exact hO.perm (by decide) | with_reducible exact hH.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage7 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52780) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (h : (runI iStage7 s).status = .Running →
      (runI iStage7 s).pc = pl.base + BitVec.ofNat 64 52852 →
      (P pl ex).CodeLoaded (runI iStage7 s).mem → (runI iStage7 s).sp = s.sp →
      Mono s.mem (runI iStage7 s).mem → Reach (P pl ex) (runI iStage7 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage7 dStage7 gStage7 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage7 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage7`
(function offsets 0x114c to 0x1194) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.Stage7Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iStage7 T.init).getD T.init

theorem sym_ok : (T.run iStage7 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage7 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage7 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage7 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage7 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iStage7 s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iStage7 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iStage7 s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iStage7 s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage7 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKenc.Stage7Seg
end

section
/-! # The memory of a symbolic run changes only at its store addresses -/

set_option autoImplicit false

namespace AesGcmKenc.T

open Arm64 AesGcmCe

def addrs : M → List A
  | .init => []
  | .w128 m a _ => a :: addrs m

theorem frame (s : State) (x : BitVec 64) :
    ∀ m : M, (∀ e ∈ addrs m, Out x (e.den s) 16) → (m.den s).cells x = s.mem.cells x
  | .init, _ => by simp only [M.den]
  | .w128 m a v, h => by
    simp only [M.den]
    rw [w128_cells' _ _ _ _ (h a (by simp [addrs]))]
    exact frame s x m (fun e he => h e (by simp [addrs, he]))

end AesGcmKenc.T
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wFin : List (BitVec 32) := [2453674017#32, 3506569249#32, 3405841377#32, 2856256486#32, 2453674017#32, 2596349126#32, 4043374655#32, 2856256487#32, 2594156750#32, 2592518381#32, 1309154720#32, 1035995252#32, 1846821524#32, 1279291482#32, 1310203328#32, 1310727465#32, 1310722344#32, 1847593950#32, 1860181833#32, 1031799326#32, 1848646920#32, 1275097161#32, 1846035728#32, 1324671260#32, 250929434#32, 1849433649#32, 1849302643#32, 774381072#32, 250995216#32, 1848647250#32, 4248830288#32, 1846624821#32, 3457240658#32, 250667581#32, 3458029138#32, 250667601#32, 1846690389#32, 3457242739#32, 1846755955#32, 1310722675#32, 1275097203#32, 2852717536#32]
def iFin : List Instr :=
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x01#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0d#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0e#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x3#2 0x00#5 0x03#5 0x1a#5 0x09#5) ::
  (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x1e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x09#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :: []

theorem sFin : Slice 52852 wFin := slice_of sBig 1125 (by decide) (by decide +kernel) (by decide +kernel)
theorem dFin : wFin.map decode = iFin.map some := by decide +kernel
theorem gFin : ∀ i ∈ iFin, Good i := by
  unfold iFin
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainFin (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hIv : Wr s.mem (baseVal s (some 16#5)) 16)
    (hOr : Rd s.mem (baseVal s (some 2#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (hXi : Wr s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [16#5, 2#5, 10#5, 3#5] s d (runI iFin s) → d 16#5 = 0 → d 2#5 = 0 → d 10#5 = 0 → d 3#5 = 0 → Q (runI iFin s)) :
    chain Q iFin s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [16#5, 2#5, 10#5, 3#5] iFin (fun _ => 0) d acc ∧ (d 16#5 = 0 ∧ d 2#5 = 0 ∧ d 10#5 = 0 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iFin
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x14#5 0x03#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_ld1 0x0#2 0x00#5 0x1a#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_str_off 0x1e#5 0x10#5 0x0000000000000000#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_st1 0x0#2 0x00#5 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_ldrd_off 0x10#5 0x0a#5 0x0000000000000000#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_st1 0x0#2 0x00#5 0x13#5 0x03#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | with_reducible exact hIv.perm (by decide) | with_reducible exact hOr.perm (by decide) | with_reducible exact hO.perm (by decide) | with_reducible exact hM.perm (by decide) | with_reducible exact hH.perm (by decide) | with_reducible exact hXi.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2.1 hd.2.2.2)

theorem reachFin {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52852) (hal : s.spAligned = true)
    (hIv : Wr s.mem (baseVal s (some 16#5)) 16)
    (hOr : Rd s.mem (baseVal s (some 2#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (hH : Rd s.mem (baseVal s (some 3#5)) 224)
    (hXi : Wr s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iFin s).status = .Running →
      (runI iFin s).pc = pl.base + BitVec.ofNat 64 53020 →
      (P pl ex).CodeLoaded (runI iFin s).mem → (runI iFin s).sp = s.sp →
      Mono s.mem (runI iFin s).mem → Reach (P pl ex) (runI iFin s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sFin dFin gFin (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainFin s _ hal hIv hOr hO hM hH hXi (fun _ r _ _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKenc
end

section
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Fin`
(function offsets 0x1194 to 0x123c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc.FinSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc AesGcmKenc.T

def sym : T.SSt := (T.run iFin T.init).getD T.init

theorem sym_ok : (T.run iFin T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iFin s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iFin T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x30 : sym.x 30#5 = (.reg 30#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x30 (s : State) : (runI iFin s).regs.regs 30#5 =
    (s.regs.regs 30#5) := by
  rw [(agree s).x, sym_x30]; simp only [T.A.den]

theorem sym_addrs : (T.addrs sym.m).all (fun a =>
    decide (a = .reg 3#5 ∨ a = .reg 2#5 ∨ a = .add (.reg 16#5) 0x0000000000000000#64)) = true := by
  decide +kernel

theorem out_frame (s : State) (x : BitVec 64) (h3 : AesGcmCe.Out x (s.regs.regs 3#5) 16)
    (h2 : AesGcmCe.Out x (s.regs.regs 2#5) 16)
    (h16 : AesGcmCe.Out x (s.regs.regs 16#5 + 0x0000000000000000#64) 16) :
    (runI iFin s).mem.cells x = s.mem.cells x := by
  rw [(agree s).m]
  refine T.frame s x _ (fun e he => ?_)
  have := List.all_eq_true.mp sym_addrs e he
  rcases of_decide_eq_true this with rfl | rfl | rfl
  · simpa only [T.A.den] using h3
  · simpa only [T.A.den] using h2
  · simpa only [T.A.den] using h16

end AesGcmKenc.FinSeg
end

section
/-! A concrete placement of `AesGcmDebian.opensslDebianAesGcmLib`: text at `0x100000`, data objects
from `0x120000`, `OPENSSL_armcap_P` at `0x121000`, external functions from `0x130000`; every GOT
access (`adrGotPage` site) relaxed to `NOP + ADR`. Kernel-checked proofs that it is `Placeable`,
`GotLocalRelaxed` and `ArmcapUniform`. -/

namespace AesGcmDebianNonvac

open Arm64 Arm64.Obj AesGcmDebian

/-! ## Decidability of the range conditions -/

instance (p t : BitVec 64) : Decidable (BranchInRange p t) := by
  unfold BranchInRange; infer_instance
instance (p t : BitVec 64) : Decidable (AdrpInRange p t) := by
  unfold AdrpInRange; infer_instance
instance (p t : BitVec 64) : Decidable (AdrInRange p t) := by
  unfold AdrInRange; infer_instance
instance (s : Nat) (t : BitVec 64) : Decidable (Lo12Aligned s t) := by
  unfold Lo12Aligned; infer_instance
instance (p t : BitVec 64) : Decidable (Imm19InRange p t) := by
  unfold Imm19InRange; infer_instance
instance (p t : BitVec 64) : Decidable (TstBr14InRange p t) := by
  unfold TstBr14InRange; infer_instance
instance (p t : BitVec 64) : Decidable (Prel32InRange p t) := by
  unfold Prel32InRange; infer_instance
instance (t : BitVec 64) : Decidable (Abs32InRange t) := by
  unfold Abs32InRange; infer_instance
instance (t : BitVec 64) : Decidable (TlsUInt32InRange t) := by
  unfold TlsUInt32InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelHi12InRange t) := by
  unfold TprelHi12InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelLo12InRange t) := by
  unfold TprelLo12InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelG1InRange t) := by
  unfold TprelG1InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelG0InRange t) := by
  unfold TprelG0InRange; infer_instance
instance (t : BitVec 64) : Decidable (TlsIeInRange t) := by
  unfold TlsIeInRange; infer_instance

instance (k : RelocKind) (p t : BitVec 64) : Decidable (CodeRelocInRange k p t) := by
  cases k <;> unfold CodeRelocInRange <;> infer_instance

instance (blk : CodeBlock) (pl : Placement) (k : RelocKind) (off : Nat) (p t : BitVec 64) :
    Decidable (blk.relocInRange pl k off p t) := by
  unfold CodeBlock.relocInRange
  split <;> infer_instance

/-! ## The placement -/

/-- Addresses of the non-block symbols. -/
def rhoTable : List (String × Nat) := [
  ("libcrypto_lib_aesv8_armx:.rodata", 0x120000),
  ("libcrypto_lib_gcm128:.rodata.str1.8+0x0", 0x120100),
  ("rem_4bit [libcrypto_lib_gcm128]", 0x120200),
  ("libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro", 0x120300),
  ("OPENSSL_armcap_P", 0x121000),
  ("memcpy", 0x130000),
  ("memset", 0x130100),
  ("CRYPTO_memcmp", 0x130200),
  ("AES_set_encrypt_key", 0x130300),
  ("CRYPTO_clear_free", 0x130400),
  ("CRYPTO_malloc", 0x130500),
  ("AES_encrypt", 0x130600),
  ("ossl_bsaes_ctr32_encrypt_blocks", 0x130700)]

/-- The byte offsets of the GOT accesses (`adrGotPage` relocations) of the text block. -/
def gotOffs : List Nat :=
  (opensslDebianAesGcmText.relocs.filter fun r => r.kind == .adrGotPage).map (·.off)

def pl0 : Placement where
  base := 0x100000#64
  ρ := fun s => BitVec.ofNat 64 ((lookup s rhoTable).getD 0)
  relax := fun off => decide (off ∈ gotOffs)
  b2b := fun _ => false

set_option maxRecDepth 100000

/-! ## Range conditions that hold whether or not a pair is relaxed

`relocInRange` branches on `gotPairAt`, which reads the code bytes; `Strong` is the conjunction of
the branches, so it can be checked without reading the (66656-byte) code list. -/

def Strong (kind : RelocKind) (place target : BitVec 64) : Prop :=
  match kind with
  | .adrGotPage => AdrpInRange place target
  | .ld64GotLo12Nc => AdrInRange place target ∧ Lo12Aligned 3 target
  | .tlsieAdrGottprelPage21 => TlsIeInRange target ∧ AdrpInRange place target
  | .tlsieLd64GottprelLo12Nc => TlsIeInRange target ∧ Lo12Aligned 3 target
  | k => CodeRelocInRange k place target

instance (k : RelocKind) (p t : BitVec 64) : Decidable (Strong k p t) := by
  cases k <;> unfold Strong <;> infer_instance

theorem relocInRange_of_strong (blk : CodeBlock) (pl : Placement) (k : RelocKind) (off : Nat)
    (p t : BitVec 64) (h : Strong k p t) : blk.relocInRange pl k off p t := by
  cases k <;> unfold Strong at h <;> unfold CodeBlock.relocInRange <;>
    (repeat' split) <;> first | trivial | exact h | exact h.1 | exact h.2

theorem code_len : opensslDebianAesGcmText.code.length = 66656 := by
  rw [AesGcmFw.text_code, AesGcmFw.code_length]

theorem text_relocs_strong : ∀ r ∈ opensslDebianAesGcmText.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ 66656 ∧
    Strong r.kind (pl0.base + BitVec.ofNat 64 r.off)
      (opensslDebianAesGcmText.relocTarget pl0 r.off r) := by
  decide +kernel

theorem text_relocs_ok : ∀ r ∈ opensslDebianAesGcmLib.text.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ opensslDebianAesGcmLib.text.code.length ∧
    opensslDebianAesGcmLib.text.relocInRange pl0 r.kind r.off
      (pl0.base + BitVec.ofNat 64 r.off)
      (opensslDebianAesGcmLib.text.relocTarget pl0 r.off r) := by
  intro r hr
  obtain ⟨h1, h2, h3⟩ := text_relocs_strong r hr
  refine ⟨h1, ?_, relocInRange_of_strong _ _ _ _ _ _ h3⟩
  show r.off + 4 ≤ opensslDebianAesGcmText.code.length
  rw [code_len]; exact h2

theorem got_not_relaxable : ∀ off ∈ gotOffs, opensslDebianAesGcmText.relaxableAt off = false := by
  decide +kernel

theorem symbols_ok' : ∀ s ∈ opensslDebianAesGcmText.symbols, s.2 % 4 = 0 ∧ s.2 ≤ 66656 := by
  decide +kernel

theorem externs_ok' : ∀ e ∈ opensslDebianAesGcmText.externs,
    lookup e opensslDebianAesGcmText.symbols = none ∧ 66656 ≤ (pl0.ρ e - pl0.base).toNat := by
  decide +kernel

theorem text_placeable : opensslDebianAesGcmLib.text.Placeable pl0 where
  align_pos := by decide +kernel
  base_aligned := by decide +kernel
  no_wrap := by
    rw [AesGcmFw.text_length]; decide
  len_aligned := by
    rw [AesGcmFw.text_length]
  relocs_nodup := by decide +kernel
  relocs_ok := text_relocs_ok
  relaxed_ok := by
    intro off r h
    exfalso
    simp only [CodeBlock.relaxedAt, Bool.and_eq_true] at h
    have hm : off ∈ gotOffs := of_decide_eq_true h.2
    have h1 : opensslDebianAesGcmText.relaxableAt off = true := h.1
    rw [got_not_relaxable off hm] at h1
    exact Bool.false_ne_true h1
  symbols_ok := by
    intro s hs
    show s.2 % 4 = 0 ∧ s.2 ≤ opensslDebianAesGcmText.code.length
    rw [code_len]; exact symbols_ok' s hs
  externs_ok := by
    intro e he
    show lookup e opensslDebianAesGcmText.symbols = none ∧
      opensslDebianAesGcmText.code.length ≤ (pl0.ρ e - pl0.base).toNat
    rw [code_len]; exact externs_ok' e he

theorem placeable : opensslDebianAesGcmLib.Placeable pl0 where
  text := text_placeable
  data_nodup := by decide +kernel
  data_ok := by decide +kernel
  data_relocs_ok := by decide +kernel

theorem gotLocalRelaxed : GotLocalRelaxed pl0 := by
  intro r hr hk _
  have : r.off ∈ gotOffs := List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [hk]⟩, rfl⟩
  simp [gotDirect, pl0, this]

theorem armcapUniform : ArmcapUniform pl0 := by
  unfold ArmcapUniform gotDirect
  decide +kernel

end AesGcmDebianNonvac
end

section
/-! Shared lemmas for the `memcpy` and `CRYPTO_memcmp` hooks: writing bytes given by a function of
the address (`writeFn`), the heaps `fHeap` it produces, reading a byte string out of `↦ₛ`/`↦ᵣ`. -/

open Arm64

namespace AesGcmDebianNonvac.Hk

/-! ## Single-byte writes -/

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Memory.read8 Memory.write8
  by_cases h : x = a <;> simp [h]

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp [Perm.rwx]
  · simp [h]

theorem isLazyFree_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isLazyFree x = if x = a then false else m.isLazyFree x := by
  unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

theorem isAnon_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isAnon x = m.isAnon x := by
  unfold Memory.isAnon Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

/-! ## Writing `f x` at each address `x` of a region -/

/-- Writes `f x` at each `x` of `[a, a + n)`. -/
def writeFn (f : BitVec 64 → BitVec 8) : Memory → BitVec 64 → Nat → Memory
  | m, _, 0 => m
  | m, a, n + 1 => writeFn f (m.write8 a (f a)) (a + 1#64) n

theorem inRegion_succ (a x : BitVec 64) (n : Nat) :
    InRegion a (n + 1) x ↔ x = a ∨ InRegion (a + 1#64) n x := by
  unfold InRegion
  bv_omega

theorem wf_read8 (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).read8 x = if InRegion a n x then f x else m.read8 x := by
  induction n with
  | zero => intro m a x; simp [writeFn, InRegion]
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, read8_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · subst h2
        simp [(inRegion_succ x x n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

theorem wf_perm (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).perm x = m.perm x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, perm_write8]

theorem wf_isAnon (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).isAnon x = m.isAnon x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, isAnon_write8]

theorem wf_isLazyFree (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).isLazyFree x = if InRegion a n x then false else m.isLazyFree x := by
  induction n with
  | zero => intro m a x; simp [writeFn, InRegion]
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, isLazyFree_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

/-! ## Heaps -/

/-- The heap owning `[a, a + n)` read-write with byte `f x` at `x`. -/
def fHeap (f : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) : Heap :=
  { phys := fun x => if InRegion a n x then some (.rw (f x)) else none }

theorem empty_union (h : Heap) : Heap.empty.union h = h := rfl

theorem empty_disjoint (h : Heap) : Heap.empty.Disjoint h := by
  refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_,
    fun _ => Or.inl rfl⟩
  intro γ k oa v h
  rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

theorem ofNat_succ (a : BitVec 64) (i : Nat) :
    a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fHeap_holds (f : BitVec 64 → BitVec 8) : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    bs.length ≤ 2 ^ 64 →
    (∀ (i : Nat) (hi : i < bs.length), f (a + BitVec.ofNat 64 i) = bs[i]) →
    (pointsToBytes a bs).holds (fHeap f a bs.length) := by
  intro bs
  induction bs with
  | nil =>
    intro a _ _
    show fHeap f a 0 = Heap.empty
    unfold fHeap Heap.empty
    congr
  | cons b bs ih =>
    intro a hn hf
    have hb : f a = b := by
      have := hf 0 (by simp)
      simpa using this
    refine ⟨Heap.singleton a b, fHeap f (a + 1#64) bs.length, ?_, ?_, rfl,
      ih (a + 1#64) (by simp at hn; omega) (fun i hi => by
        rw [ofNat_succ]
        exact hf (i + 1) (by simp; omega))⟩
    · have ha : ¬ InRegion (a + 1#64) bs.length a := by
        simp at hn
        unfold InRegion
        bv_omega
      refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
      · by_cases hx : x = a
        · subst hx
          exact Or.inr (Or.inl (by simp [fHeap, ha]))
        · exact Or.inl (by simp [Heap.singleton, hx])
      · intro γ k oa v h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · unfold fHeap Heap.singleton Heap.union
      congr
      funext x
      by_cases hx : x = a
      · subst hx
        simp [(inRegion_succ x x bs.length).2 (Or.inl rfl), hb]
      · by_cases h1 : InRegion (a + 1#64) bs.length x
        · simp [hx, h1, (inRegion_succ a x bs.length).2 (Or.inr h1)]
        · have h3 : ¬ InRegion a (bs.length + 1) x := fun h => by
            rcases (inRegion_succ a x bs.length).1 h with h | h
            · exact hx h
            · exact h1 h
          simp [hx, h1, h3]

/-- `h'` is `h` with the values of some read-write cells changed. -/
def Rew (h h' : Heap) : Prop :=
  (∀ a, h'.phys a = h.phys a ∨
    ∃ b b', h.phys a = some (.rw b) ∧ h'.phys a = some (.rw b')) ∧
  h'.auth = h.auth ∧ h'.frag = h.frag ∧ h'.mapped = h.mapped

theorem Rew.disjoint {h h' g : Heap} (r : Rew h h') (d : h.Disjoint g) : h'.Disjoint g := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · rw [e]; exact d1 a
    · rcases d1 a with h0 | h0 | ⟨c, c1, _⟩
      · rw [e1] at h0; cases h0
      · exact Or.inr (Or.inl h0)
      · rw [e1] at c1; cases c1
  · rw [ra]; exact d2
  · rw [rf]; exact d3
  · rw [ra, rf]; exact d4
  · rw [rm]; exact d5

theorem Rew.union_left {h h' : Heap} (g : Heap) (r : Rew h h') : Rew (h.union g) (h'.union g) := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · left; simp only [Heap.union, e]
    · right; exact ⟨b, b', by simp [Heap.union, e1], by simp [Heap.union, e2]⟩
  · simp only [Heap.union, ra]
  · simp only [Heap.union, rf]
  · simp only [Heap.union, rm]

theorem matches_fn {H H' : Heap} {m : Memory} {p : BitVec 64} {n : Nat}
    {f : BitVec 64 → BitVec 8}
    (hM : H.Matches m) (r : Rew H H')
    (hin : ∀ a, InRegion p n a → H'.phys a = some (.rw (f a)) ∧ ∃ b, H.phys a = some (.rw b))
    (hout : ∀ a, ¬ InRegion p n a → H'.phys a = H.phys a) :
    H'.Matches (writeFn f m p n) := by
  obtain ⟨_, ra, rf, rm⟩ := r
  obtain ⟨hM1, ⟨B, hB⟩, hM3⟩ := hM
  refine ⟨fun a c hc => ?_, ⟨B, fun γ hγ k => by rw [ra, rf]; exact hB γ hγ k⟩, fun a ha => ?_⟩
  · by_cases h : InRegion p n a
    · obtain ⟨h1, b, h2⟩ := hin a h
      rw [h1] at hc
      cases hc
      have := hM1 a _ h2
      simp only at this
      simp [wf_read8, wf_perm, wf_isLazyFree, h, this.2.1]
    · rw [hout a h] at hc
      have := hM1 a c hc
      cases c <;> simpa [wf_read8, wf_perm, wf_isLazyFree, h] using this
  · rw [rm] at ha
    rw [wf_perm, wf_isAnon]
    exact hM3 a ha

/-! ## Reading byte strings out of a matched heap -/

theorem union_phys_left {h₁ h₂ : Heap} {x : BitVec 64} {c : HeapCell}
    (hc : h₁.phys x = some c) : (h₁.union h₂).phys x = some c := by
  show (match h₁.phys x with | some b => some b | none => h₂.phys x) = some c
  rw [hc]

theorem union_phys_right {h₁ h₂ : Heap} (d : h₁.Disjoint h₂) {x : BitVec 64} {c : HeapCell}
    (hc : h₂.phys x = some c) : (h₁.union h₂).phys x = some c := by
  show (match h₁.phys x with | some b => some b | none => h₂.phys x) = some c
  rcases d.1 x with e | e | ⟨b, e1, e2⟩
  · rw [e]; exact hc
  · rw [e] at hc; cases hc
  · rw [e1]; rw [e2] at hc; exact hc

/-- Every cell of `h` is a cell of `H`. -/
def Sub (h H : Heap) : Prop := ∀ x c, h.phys x = some c → H.phys x = some c

theorem Sub.refl (h : Heap) : Sub h h := fun _ _ hc => hc

theorem Sub.left {h H : Heap} (g : Heap) (s : Sub h H) : Sub h (H.union g) :=
  fun x c hc => union_phys_left (s x c hc)

theorem Sub.right {h H g : Heap} (d : g.Disjoint H) (s : Sub h H) : Sub h (g.union H) :=
  fun x c hc => union_phys_right d (s x c hc)

theorem pts_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytes a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.rw bs[i]) := by
  intro bs
  induction bs with
  | nil => intro a h _ i hi; simp at hi
  | cons b bs ih =>
    intro a h hh i hi
    obtain ⟨h₁, h₂, d, rfl, rfl, h2h⟩ := hh
    cases i with
    | zero =>
      apply union_phys_left
      simp [Heap.singleton]
    | succ i =>
      apply union_phys_right d
      rw [← ofNat_succ]
      exact ih (a + 1#64) h₂ h2h i (by simp at hi; omega)

theorem pts_phys_ro : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytesRO a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.ro bs[i]) := by
  intro bs
  induction bs with
  | nil => intro a h _ i hi; simp at hi
  | cons b bs ih =>
    intro a h hh i hi
    obtain ⟨h₁, h₂, d, rfl, rfl, h2h⟩ := hh
    cases i with
    | zero =>
      apply union_phys_left
      simp [Heap.singletonRO]
    | succ i =>
      apply union_phys_right d
      rw [← ofNat_succ]
      exact ih (a + 1#64) h₂ h2h i (by simp at hi; omega)

theorem matches_read {H : Heap} {m : Memory} (hM : H.Matches m) {x : BitVec 64} {b : BitVec 8}
    (h : H.phys x = some (.rw b) ∨ H.phys x = some (.ro b)) : m.read8 x = b := by
  rcases h with h | h
  · exact (hM.1 x _ h).1
  · exact (hM.1 x _ h).1

theorem readBytes_eq (m : Memory) : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (∀ (i : Nat) (hi : i < bs.length), m.read8 (a + BitVec.ofNat 64 i) = bs[i]) →
    m.readBytes a bs.length = bs := by
  intro bs
  induction bs with
  | nil => intro a _; rfl
  | cons b bs ih =>
    intro a h
    show m.read8 a :: m.readBytes (a + 1#64) bs.length = b :: bs
    have h0 := h 0 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by
      rw [ofNat_succ]; exact h (i + 1) (by simp; omega))]

/-- A `rw` cell of `h` at `x` and a `rw` cell of `g` at `x` contradict `h.Disjoint g`. -/
theorem disjoint_rw {h g : Heap} (d : h.Disjoint g) {x : BitVec 64} {b c : BitVec 8}
    (hb : h.phys x = some (.rw b)) (hc : g.phys x = some (.rw c)) : False := by
  rcases d.1 x with e | e | ⟨b', e1, _⟩
  · rw [e] at hb; cases hb
  · rw [e] at hc; cases hc
  · rw [e1] at hb; cases hb

/-- A heap with a `rw` cell at every address `a + i`, `i < n`, disjoint from a heap with a `rw` cell
at some address, has `n < 2 ^ 64`. -/
theorem lt_of_cover {h g : Heap} (d : h.Disjoint g) {a x : BitVec 64} {c : BitVec 8} {n : Nat}
    (hh : ∀ (i : Nat), i < n → ∃ b, h.phys (a + BitVec.ofNat 64 i) = some (.rw b))
    (hg : g.phys x = some (.rw c)) : n < 2 ^ 64 := by
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨b, hb⟩ := hh (x - a).toNat (Nat.lt_of_lt_of_le (BitVec.isLt _) hle)
  have hx : a + BitVec.ofNat 64 (x - a).toNat = x := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact BitVec.sub_add_cancel x a
  rw [hx] at hb
  exact disjoint_rw d hb hg

theorem stack_phys (sp : BitVec 64) (m : Memory) :
    (regionHeap (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack m).phys
        (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) =
      some (.rw (m.read8 (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack))) := by
  simp [regionHeap, InRegion, VerifiedLibraries.Musl.externStack]

theorem inRegion_add (a : BitVec 64) {i n : Nat} (h : i < n) :
    InRegion a n (a + BitVec.ofNat 64 i) := by
  unfold InRegion
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-! ## Register writes -/

theorem rd_x0 (s : State) (v : BitVec 64) : (s.writeReg64 .x0 v).readReg64 .x0 = v := by
  simp [State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

theorem rd_ne (s : State) (v : BitVec 64) (i : BitVec 5) (h : i ≠ 0#5) :
    (s.writeReg64 .x0 v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [State.writeReg64, State.readReg64, RegFile.write, RegFile.read, h]

end AesGcmDebianNonvac.Hk
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`: a hook that
copies the `x2` bytes at `x1` to `x0` and returns to `x30`, leaving `x0`, meets both contracts. -/

open Arm64

namespace AesGcmDebianNonvac.Copy

open AesGcmDebianNonvac.Hk

/-- Writes, at each address `x` of `[x0, x0 + x2)`, the byte that was at `x - x0 + x1` on entry,
and returns to `x30`, leaving `x0`. -/
def hookMemcpy (s : State) : State :=
  (s.setMem (writeFn (fun x => s.mem.read8 (x - s.readReg64 .x0 + s.readReg64 .x1)) s.mem
    (s.readReg64 .x0) (s.readReg64 .x2).toNat)).setPC (s.readReg64 .lr)

/-- The two `memcpy` contracts, with the source assertion `P src bs` abstracted. -/
def cpySpec (P : BitVec 64 → List (BitVec 8) → SepProp) :
    Spec (BitVec 64 × BitVec 64 × List (BitVec 8)) :=
  VerifiedLibraries.Musl.cExtern
    (fun (dst, src, bs) s =>
      s.readReg64 .x0 = dst ∧ s.readReg64 .x1 = src ∧
      s.readReg64 .x2 = BitVec.ofNat 64 bs.length)
    (fun (dst, src, bs) => memRegion dst bs.length ∗ P src bs)
    (fun (dst, src, bs) sf => ⌜sf.readReg64 .x0 = dst⌝ ∗ (dst ↦ₛ bs) ∗ P src bs)

theorem hookMemcpy_ok (P : BitVec 64 → List (BitVec 8) → SepProp)
    (hP : ∀ src bs h, (P src bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (src + BitVec.ofNat 64 i) = some (.rw bs[i]) ∨
      h.phys (src + BitVec.ofNat 64 i) = some (.ro bs[i])) :
    HookOk hookMemcpy (cpySpec P) := by
  rintro ⟨dst, src, bs⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0, hx1, hx2⟩,
    ⟨hPre, hS, d2, rfl, ⟨hD, hSrc, d3, rfl, ⟨mm, rfl⟩, hSrcH⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : bs.length < 2 ^ 64 :=
    lt_of_cover (h := (regionHeap dst bs.length mm).union hSrc) (a := dst) d2
      (fun i hi => ⟨mm.read8 (dst + BitVec.ofNat 64 i),
        union_phys_left (by simp [regionHeap, inRegion_add dst hi])⟩)
      (by rw [hS_eq]; exact stack_phys _ _)
  have hsub : Sub hSrc ((((regionHeap dst bs.length mm).union hSrc).union hS).union hR) :=
    Sub.left _ (Sub.left _ (Sub.right d3 (Sub.refl _)))
  have hsrc : ∀ (i : Nat) (hi : i < bs.length),
      s0.mem.read8 (src + BitVec.ofNat 64 i) = bs[i] := fun i hi => by
    apply matches_read hM
    rcases hP src bs hSrc hSrcH i hi with h | h
    · exact Or.inl (hsub _ _ h)
    · exact Or.inr (hsub _ _ h)
  let f : BitVec 64 → BitVec 8 := fun x => s0.mem.read8 (x - dst + src)
  have hf : ∀ (i : Nat) (hi : i < bs.length), f (dst + BitVec.ofNat 64 i) = bs[i] := by
    intro i hi
    show s0.mem.read8 (dst + BitVec.ofNat 64 i - dst + src) = bs[i]
    rw [BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.add_comm]
    exact hsrc i hi
  have r0 : Rew (regionHeap dst bs.length mm) (fHeap f dst bs.length) := by
    refine ⟨fun a => ?_, rfl, rfl, rfl⟩
    by_cases h : InRegion dst bs.length a
    · exact Or.inr ⟨mm.read8 a, f a, by simp [regionHeap, h], by simp [fHeap, h]⟩
    · left; simp [regionHeap, fHeap, h]
  have r0' := Rew.union_left hSrc r0
  have r1 := Rew.union_left hS r0'
  have r2 := Rew.union_left hR r1
  have hmem : (hookMemcpy s0).mem = writeFn f s0.mem dst bs.length := by
    show writeFn (fun x => s0.mem.read8 (x - s0.readReg64 .x0 + s0.readReg64 .x1)) s0.mem
      (s0.readReg64 .x0) (s0.readReg64 .x2).toNat = _
    rw [hx0, hx1, hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine ⟨?_, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩, ?_⟩⟩
  · intro a hfr
    rw [hmem]
    have hout : ¬ InRegion dst bs.length a := by
      intro h
      have := hM.1 a (.rw (mm.read8 a)) (by simp [Heap.union, regionHeap, h])
      simp only at this
      simp [Memory.Frozen, this.2.1, Perm.rw, Perm.frozen] at hfr
    simp [wf_read8, wf_perm, wf_isLazyFree, wf_isAnon, hout]
  · rw [hmem]
    refine ⟨(((fHeap f dst bs.length).union hSrc).union hS).union hR,
      ⟨((fHeap f dst bs.length).union hSrc).union hS, hR, r1.disjoint d1, rfl,
        ⟨(fHeap f dst bs.length).union hSrc, hS, r0'.disjoint d2, rfl,
          ⟨Heap.empty, (fHeap f dst bs.length).union hSrc, empty_disjoint _,
            (empty_union _).symm, ⟨rfl, hx0⟩,
            ⟨fHeap f dst bs.length, hSrc, r0.disjoint d3, rfl,
              fHeap_holds f bs dst (Nat.le_of_lt hn) hf, hSrcH⟩⟩, ⟨mS, hSh⟩⟩, hRh⟩,
      matches_fn hM r2 (fun a h => ⟨by simp [Heap.union, fHeap, h],
        mm.read8 a, by simp [Heap.union, regionHeap, h]⟩) (fun a h => by
          simp [Heap.union, fHeap, regionHeap, h])⟩

theorem hookMemcpy_ok_owned : HookOk hookMemcpy VerifiedLibraries.Musl.cryptoMemcpySpec :=
  hookMemcpy_ok pointsToBytes (fun src bs h hh i hi => Or.inl (pts_phys bs src h hh i hi))

theorem hookMemcpy_ok_ro : HookOk hookMemcpy VerifiedLibraries.Musl.cryptoMemcpyROSpec :=
  hookMemcpy_ok pointsToBytesRO (fun src bs h hh i hi => Or.inr (pts_phys_ro bs src h hh i hi))

end AesGcmDebianNonvac.Copy
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemsetSpec`: a hook that writes `x2` copies of
the low byte of `x1` at `x0` and returns to `x30` meets the contract. Copied from the
Poly1305 (Debian libsodium) non-vacuity proof, `poly1305-debian-ct-readings/proofs/Memset.lean`,
under a new namespace. Self-contained against the published bundles. -/

open Arm64

namespace AesGcmDebianNonvac.Fill

/-! ## Single-byte writes -/

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Memory.read8 Memory.write8
  by_cases h : x = a <;> simp [h]

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp [Perm.rwx]
  · simp [h]

theorem isLazyFree_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isLazyFree x = if x = a then false else m.isLazyFree x := by
  unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

theorem isAnon_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isAnon x = m.isAnon x := by
  unfold Memory.isAnon Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

/-! ## Writing `n` copies of a byte -/

theorem inRegion_succ (a x : BitVec 64) (n : Nat) :
    InRegion a (n + 1) x ↔ x = a ∨ InRegion (a + 1#64) n x := by
  unfold InRegion
  bv_omega

theorem zeros_read8 (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).read8 x = if InRegion a n x then c else m.read8 x := by
  induction n with
  | zero => intro m a x; simp [Memory.writeBytes, InRegion]
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, read8_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

theorem zeros_perm (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).perm x = m.perm x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, perm_write8]

theorem zeros_isAnon (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).isAnon x = m.isAnon x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, isAnon_write8]

theorem zeros_isLazyFree (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).isLazyFree x =
      if InRegion a n x then false else m.isLazyFree x := by
  induction n with
  | zero => intro m a x; simp [Memory.writeBytes, InRegion]
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, isLazyFree_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

/-! ## Heaps -/

/-- The heap owning `[a, a + n)` read-write with every byte zero. -/
def zHeap (c : BitVec 8) (a : BitVec 64) (n : Nat) : Heap :=
  { phys := fun x => if InRegion a n x then some (.rw c) else none }

theorem empty_union (h : Heap) : Heap.empty.union h = h := rfl

theorem zHeap_holds (c : BitVec 8) (n : Nat) : ∀ (a : BitVec 64), n ≤ 2 ^ 64 →
    (pointsToBytes a (List.replicate n c)).holds (zHeap c a n) := by
  induction n with
  | zero =>
    intro a _
    show zHeap c a 0 = Heap.empty
    unfold zHeap Heap.empty
    congr
  | succ n ih =>
    intro a hn
    refine ⟨Heap.singleton a c, zHeap c (a + 1#64) n, ?_, ?_, rfl, ih (a + 1#64) (by omega)⟩
    · have ha : ¬ InRegion (a + 1#64) n a := by
        unfold InRegion
        bv_omega
      refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
      · by_cases hx : x = a
        · subst hx
          exact Or.inr (Or.inl (by simp [zHeap, ha]))
        · exact Or.inl (by simp [Heap.singleton, hx])
      · intro γ k oa v h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · unfold zHeap Heap.singleton Heap.union
      congr
      funext x
      by_cases hx : x = a
      · subst hx
        simp [(inRegion_succ x x n).2 (Or.inl rfl)]
      · by_cases h1 : InRegion (a + 1#64) n x
        · simp [hx, h1, (inRegion_succ a x n).2 (Or.inr h1)]
        · have h3 : ¬ InRegion a (n + 1) x := fun h => by
            rcases (inRegion_succ a x n).1 h with h | h
            · exact hx h
            · exact h1 h
          simp [hx, h1, h3]

/-- `h'` is `h` with the values of some read-write cells changed. -/
def Rew (h h' : Heap) : Prop :=
  (∀ a, h'.phys a = h.phys a ∨
    ∃ b b', h.phys a = some (.rw b) ∧ h'.phys a = some (.rw b')) ∧
  h'.auth = h.auth ∧ h'.frag = h.frag ∧ h'.mapped = h.mapped

theorem Rew.disjoint {h h' g : Heap} (r : Rew h h') (d : h.Disjoint g) : h'.Disjoint g := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · rw [e]; exact d1 a
    · rcases d1 a with h0 | h0 | ⟨c, c1, _⟩
      · rw [e1] at h0; cases h0
      · exact Or.inr (Or.inl h0)
      · rw [e1] at c1; cases c1
  · rw [ra]; exact d2
  · rw [rf]; exact d3
  · rw [ra, rf]; exact d4
  · rw [rm]; exact d5

theorem Rew.union_left {h h' : Heap} (g : Heap) (r : Rew h h') : Rew (h.union g) (h'.union g) := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · left; simp only [Heap.union, e]
    · right; exact ⟨b, b', by simp [Heap.union, e1], by simp [Heap.union, e2]⟩
  · simp only [Heap.union, ra]
  · simp only [Heap.union, rf]
  · simp only [Heap.union, rm]

theorem matches_zeros {H H' : Heap} {m : Memory} {p : BitVec 64} {n : Nat} {c : BitVec 8}
    (hM : H.Matches m) (r : Rew H H')
    (hin : ∀ a, InRegion p n a → H'.phys a = some (.rw c) ∧ ∃ b, H.phys a = some (.rw b))
    (hout : ∀ a, ¬ InRegion p n a → H'.phys a = H.phys a) :
    H'.Matches (m.writeBytes p (List.replicate n c)) := by
  obtain ⟨_, ra, rf, rm⟩ := r
  obtain ⟨hM1, ⟨B, hB⟩, hM3⟩ := hM
  refine ⟨fun a c hc => ?_, ⟨B, fun γ hγ k => by rw [ra, rf]; exact hB γ hγ k⟩, fun a ha => ?_⟩
  · by_cases h : InRegion p n a
    · obtain ⟨h1, b, h2⟩ := hin a h
      rw [h1] at hc
      cases hc
      have := hM1 a _ h2
      simp only at this
      simp [zeros_read8, zeros_perm, zeros_isLazyFree, h, this.2.1]
    · rw [hout a h] at hc
      have := hM1 a c hc
      cases c <;> simpa [zeros_read8, zeros_perm, zeros_isLazyFree, h] using this
  · rw [rm] at ha
    rw [zeros_perm, zeros_isAnon]
    exact hM3 a ha

/-! ## The hook -/

/-- Writes `x2` copies of the low byte of `x1` at `x0` and returns to `x30`, leaving `x0`. -/
def hookMemset (s : State) : State :=
  (s.setMem (s.mem.writeBytes (s.readReg64 .x0)
    (List.replicate (s.readReg64 .x2).toNat ((s.readReg32 .x1).truncate 8)))).setPC (s.readReg64 .lr)

theorem hookMemset_ok : HookOk hookMemset VerifiedLibraries.Musl.cryptoMemsetSpec := by
  rintro ⟨p, c, n⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP, H2, -, rfl, ⟨rfl, hx0, hx1, hx2⟩,
    ⟨hReg, hS, d2, rfl, ⟨mm, rfl⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : n < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun hle => ?_
    have hin : InRegion p n (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) := by
      unfold InRegion
      exact Nat.lt_of_lt_of_le (BitVec.isLt _) hle
    rcases d2.1 (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) with h | h | ⟨c, h, _⟩
    · simp [regionHeap, hin] at h
    · simp [hS_eq, regionHeap, InRegion, VerifiedLibraries.Musl.externStack] at h
    · simp [regionHeap, hin] at h
  have r0 : Rew (regionHeap p n mm) (zHeap c p n) := by
    refine ⟨fun a => ?_, rfl, rfl, rfl⟩
    by_cases h : InRegion p n a
    · exact Or.inr ⟨mm.read8 a, c, by simp [regionHeap, h], by simp [zHeap, h]⟩
    · left; simp [regionHeap, zHeap, h]
  have r1 := Rew.union_left hS r0
  have r2 := Rew.union_left hR r1
  have hmem : (hookMemset s0).mem = s0.mem.writeBytes p (List.replicate n c) := by
    simp only [hookMemset, hx0, hx1, hx2]; rfl
  have hd0 : Heap.empty.Disjoint (zHeap c p n) := by
    refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_,
      fun _ => Or.inl rfl⟩
    intro γ k oa v h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  refine ⟨?_, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩, ?_⟩⟩
  · intro a hfr
    rw [hmem]
    have hout : ¬ InRegion p n a := by
      intro h
      have := hM.1 a (.rw (mm.read8 a)) (by simp [Heap.union, regionHeap, h])
      simp only at this
      simp [Memory.Frozen, this.2.1, Perm.rw, Perm.frozen] at hfr
    simp [zeros_read8, zeros_perm, zeros_isLazyFree, zeros_isAnon, hout]
  · rw [hmem]
    refine ⟨((zHeap c p n).union hS).union hR,
      ⟨(zHeap c p n).union hS, hR, r1.disjoint d1, rfl,
        ⟨zHeap c p n, hS, r0.disjoint d2, rfl,
          ⟨Heap.empty, zHeap c p n, hd0, (empty_union _).symm, ⟨rfl, hx0⟩,
            zHeap_holds c n p (Nat.le_of_lt hn)⟩, ⟨mS, hSh⟩⟩, hRh⟩,
      matches_zeros hM r2 (fun a h => ⟨by simp [Heap.union, zHeap, h],
        mm.read8 a, by simp [Heap.union, regionHeap, h]⟩) (fun a h => by
          simp [Heap.union, zHeap, regionHeap, h])⟩

end AesGcmDebianNonvac.Fill
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoBcmpSpec`: a hook that compares the `x2` bytes at
`x0` and at `x1`, writes `0` (equal) or `1` (different) to `x0` and returns to `x30` meets the
contract. -/

open Arm64

namespace AesGcmDebianNonvac.Cmp

open AesGcmDebianNonvac.Hk

/-- `x0 := 0` if the `x2` bytes at `x0` and at `x1` agree, else `1`; returns to `x30`. -/
def hookMemcmp (s : State) : State :=
  (s.writeReg64 .x0
    (if s.mem.readBytes (s.readReg64 .x0) (s.readReg64 .x2).toNat =
        s.mem.readBytes (s.readReg64 .x1) (s.readReg64 .x2).toNat then 0#64 else 1#64)).setPC
    (s.readReg64 .lr)

theorem hookMemcmp_ok : HookOk hookMemcmp VerifiedLibraries.Musl.cryptoBcmpSpec := by
  rintro ⟨p, q, bs, cs⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0, hx1, hx2, hlen⟩,
    ⟨hPre, hS, d2, rfl, ⟨hp, hq, d3, rfl, hpH, hqH⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : bs.length < 2 ^ 64 :=
    lt_of_cover (h := hp.union hq) (a := p) d2
      (fun i hi => ⟨bs[i], union_phys_left (pts_phys bs p hp hpH i hi)⟩)
      (by rw [hS_eq]; exact stack_phys _ _)
  have rb : s0.mem.readBytes p bs.length = bs :=
    readBytes_eq _ bs p (fun i hi => matches_read hM (Or.inl
      (Sub.left _ (Sub.left _ (Sub.left _ (Sub.refl _))) _ _ (pts_phys bs p hp hpH i hi))))
  have rc : s0.mem.readBytes q bs.length = cs := by
    rw [← hlen]
    exact readBytes_eq _ cs q (fun i hi => matches_read hM (Or.inl
      (Sub.left _ (Sub.left _ (Sub.right d3 (Sub.refl _))) _ _ (pts_phys cs q hq hqH i hi))))
  have hnat : (s0.readReg64 .x2).toNat = bs.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hv : (hookMemcmp s0).readReg64 .x0 = (if bs = cs then 0#64 else 1#64) := by
    show (s0.writeReg64 .x0 _).readReg64 .x0 = _
    rw [rd_x0, hx0, hx1, hnat, rb, rc]
  have hres : (hookMemcmp s0).readReg32 .x0 = 0#32 ↔ bs = cs := by
    show ((hookMemcmp s0).readReg64 .x0).truncate 32 = 0#32 ↔ bs = cs
    rw [hv]
    by_cases h : bs = cs
    · simp [h]
    · simp only [h, if_false, iff_false]
      decide
  refine ⟨fun a _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩,
    ⟨rfl, rd_ne s0 _ 19#5 (by decide), rd_ne s0 _ 20#5 (by decide), rd_ne s0 _ 21#5 (by decide),
      rd_ne s0 _ 22#5 (by decide), rd_ne s0 _ 23#5 (by decide), rd_ne s0 _ 24#5 (by decide),
      rd_ne s0 _ 25#5 (by decide), rd_ne s0 _ 26#5 (by decide), rd_ne s0 _ 27#5 (by decide),
      rd_ne s0 _ 28#5 (by decide), rd_ne s0 _ 29#5 (by decide), rfl⟩, ?_⟩⟩
  exact ⟨((hp.union hq).union hS).union hR,
    ⟨(hp.union hq).union hS, hR, d1, rfl,
      ⟨hp.union hq, hS, d2, rfl,
        ⟨Heap.empty, hp.union hq, empty_disjoint _, rfl, ⟨rfl, hres⟩,
          ⟨hp, hq, d3, rfl, hpH, hqH⟩⟩, ⟨mS, hSh⟩⟩, hRh⟩, hM⟩

end AesGcmDebianNonvac.Cmp
end

section
/-! # Non-vacuity of the Debian OpenSSL AES-GCM contracts

`AesGcmDebian.exists_placement_hooks`: the placement `pl0` (`Placement.lean`), the hook table
`hooks0` (`memcpy` ↦ `Copy.hookMemcpy`, `memset` ↦ `Fill.hookMemset`, `CRYPTO_memcmp` ↦
`Cmp.hookMemcmp`, everything else none) and the capability word `0x1024` (bits 2, 5, 12) satisfy
`EnvOk` and `CapOk`. -/

namespace AesGcmDebianNonvac

open Arm64 Arm64.Obj AesGcmDebian

/-- The hook table. -/
def hooks0 (name : String) : Option (State → State) :=
  if name = "memcpy" then some Copy.hookMemcpy
  else if name = "memset" then some Fill.hookMemset
  else if name = "CRYPTO_memcmp" then some Cmp.hookMemcmp
  else none

theorem hooksOk : HooksOk hooks0 :=
  ⟨⟨⟨Copy.hookMemcpy, by simp [hooks0], Copy.hookMemcpy_ok_owned⟩,
    ⟨Copy.hookMemcpy, by simp [hooks0], Copy.hookMemcpy_ok_ro⟩⟩,
   ⟨Fill.hookMemset, by simp [hooks0], Fill.hookMemset_ok⟩,
   ⟨Cmp.hookMemcmp, by simp [hooks0], Cmp.hookMemcmp_ok⟩⟩

instance (a b : BitVec 64) (n : Nat) : Decidable (Link.InRange a b n) := by
  unfold Link.InRange; infer_instance

instance (b1 n1 b2 n2 : Nat) : Decidable (RangesDisjoint b1 n1 b2 n2) := by
  unfold RangesDisjoint; infer_instance

theorem externFns_inj : ∀ e₁ ∈ Link.PlacedLib.externFns opensslDebianAesGcmLib,
    ∀ e₂ ∈ Link.PlacedLib.externFns opensslDebianAesGcmLib, pl0.ρ e₁ = pl0.ρ e₂ → e₁ = e₂ := by
  decide +kernel

theorem linkOk : Link.PlacedLib.LinkOk opensslDebianAesGcmLib pl0 hooks0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ h
    rw [externFns_inj e₁ h₁ e₂ h₂ h]
  · rw [AesGcmFw.text_length]; decide +kernel
  · decide +kernel
  · unfold Link.DataDisjoint; decide +kernel
  · rw [AesGcmFw.text_length]; decide +kernel

theorem envOk : EnvOk pl0 hooks0 :=
  ⟨placeable, gotLocalRelaxed, armcapUniform, hooksOk, linkOk⟩

end AesGcmDebianNonvac

end

section
/-! # The counterexample

A 144-byte (nine-block) input at address `2^63 - 64`, in a buffer separate from the output. The
kernel compares input pointers as signed integers (`cmp x0, x5; b.ge` at `+0x31c`), so it enters
the tail at once, processes eight blocks and returns: the ninth output block is never written. The
initial output bytes are chosen to differ from the ciphertext byte the contract asks for. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCe

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKenc Fips197 Sp80038D AesGcmDebianNonvac

/-! ## The call -/

def keyC : List (BitVec 8) := List.replicate 32 0#8
def ksC : List (BitVec 8) :=
  expandedKey keyC ++ List.replicate (240 - (expandedKey keyC).length) 0#8 ++
    leBytes 4 (BitVec.ofNat 32 (rounds keyC.length))
def xC : List (BitVec 8) := List.replicate 144 0#8
def zC : List (BitVec 8) := List.replicate 16 0#8

theorem ek_length : (expandedKey keyC).length = 240 := by decide +kernel
theorem key_length : keyC.length = 32 := by simp only [keyC, List.length_replicate]
theorem ks_length : ksC.length = 244 := by
  simp only [ksC, List.length_append, List.length_replicate, ek_length, leBytes_length]

theorem sched : KeySchedOk keyC ksC := by
  have hr : rounds keyC.length = 14 := by rw [key_length]; rfl
  have l1 : (expandedKey keyC ++ List.replicate (240 - (expandedKey keyC).length) 0#8).length
      = 240 := by rw [List.length_append, List.length_replicate, ek_length]
  refine ⟨Or.inr <| Or.inr key_length, ks_length, ?_, ?_⟩
  · rw [hr, ksC, List.append_assoc, List.take_left' (by rw [ek_length])]
  · rw [ksC, List.drop_left' l1]

/-! ## The ciphertext has 144 bytes -/

theorem encrypt_len (p : List (BitVec 8)) : (encrypt keyC p).length = 16 := by
  have hr : rounds keyC.length = 14 := by rw [key_length]; rfl
  have hs : ∀ l : List (BitVec 8), (shiftRows l).length = 16 := fun l => by
    simp only [shiftRows, List.length_map, List.length_range]
  unfold encrypt cipher
  simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, ek_length, hr, hs]
  decide

theorem fold_len : ∀ (L : List (List (BitVec 8))) (acc : List (BitVec 8) × BitVec 128),
    (∀ l ∈ L, l.length = 16) →
    (L.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
      (acc.1 ++ Fips197.xorBytes Xi (Fips197.encrypt keyC (bytesOfBlock acc.2)), inc32 acc.2))
      acc).1.length = acc.1.length + 16 * L.length
  | [], _, _ => by simp
  | l :: L, acc, h => by
    rw [List.foldl_cons, fold_len L _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [List.length_append, xorBytes, List.length_zipWith, encrypt_len,
      h l (List.mem_cons_self ..), List.length_cons]
    omega

theorem chunks_x : chunks16 xC = List.replicate 9 (List.replicate 16 0#8) := by decide +kernel

theorem y_len (c : BitVec 128) : (gctr keyC c xC).length = 144 := by
  unfold gctr
  rw [chunks_x, fold_len _ _ (fun l hl => by
    rw [List.eq_of_mem_replicate hl, List.length_replicate])]
  simp only [List.length_nil, List.length_replicate]

/-! ## The memory -/

def inpA : BitVec 64 := 0x7fffffffffffffc0#64
def outA : BitVec 64 := 0x300000#64
def xiA : BitVec 64 := 0x310000#64
def ivA : BitVec 64 := 0x320000#64
def keyA : BitVec 64 := 0x330000#64
def bA : BitVec 64 := 0x3fffb0#64
def spA : BitVec 64 := 0x400000#64
def lrA : BitVec 64 := 0x500001#64

def d0 : SymDataInfo := opensslDebianAesGcmData[0]'(by decide)
def d1 : SymDataInfo := opensslDebianAesGcmData[1]'(by decide)
def d2 : SymDataInfo := opensslDebianAesGcmData[2]'(by decide)
def d3 : SymDataInfo := opensslDebianAesGcmData[3]'(by decide)

def dat (d : SymDataInfo) : List (BitVec 8) := opensslDebianAesGcmLib.patchedData pl0 d

def codeC : List (BitVec 8) := (P pl0 hooks0).code

def rCode : Rg := ⟨0x100000#64, codeC, Perm.rx⟩
def rD0 : Rg := ⟨0x120000#64, dat d0, Perm.ro⟩
def rD1 : Rg := ⟨0x120100#64, dat d1, Perm.ro⟩
def rD2 : Rg := ⟨0x120200#64, dat d2, Perm.ro⟩
def rD3 : Rg := ⟨0x120300#64, dat d3, Perm.rw⟩
def rOut (o : List (BitVec 8)) : Rg := ⟨outA, o, Perm.rw⟩
def rXi : Rg := ⟨xiA, zC, Perm.rw⟩
def rGap : Rg := ⟨0x310010#64, zC, Perm.rw⟩
def rHt : Rg := ⟨0x310020#64, htable 0#128, Perm.rw⟩
def rIv : Rg := ⟨ivA, zC, Perm.rw⟩
def rKey : Rg := ⟨keyA, ksC, Perm.rw⟩
def rStk : Rg := ⟨bA, List.replicate 80 0#8, Perm.rw⟩
def rInp : Rg := ⟨inpA, xC, Perm.rw⟩

def L (o : List (BitVec 8)) : List Rg :=
  [rCode, rD0, rD1, rD2, rD3, rOut o, rXi, rGap, rHt, rIv, rKey, rStk, rInp]

def mC (o : List (BitVec 8)) : Memory := memOf (L o)

theorem code_len' : codeC.length = 66656 := by
  rw [codeC, prog_code, patched_length]

theorem d0_len : (dat d0).length ≤ 256 := by decide +kernel
theorem d1_len : (dat d1).length ≤ 256 := by decide +kernel
theorem d2_len : (dat d2).length ≤ 256 := by decide +kernel
theorem d3_len : (dat d3).length ≤ 256 := by decide +kernel

theorem ht_len : (htable 0#128).length = 192 := by
  have e : List.range 4 = [0, 1, 2, 3] := by decide
  simp only [htable, e, List.flatMap_cons, List.flatMap_nil, List.length_append, leBytes_length,
    List.length_nil]

theorem zC_len : zC.length = 16 := by simp only [zC, List.length_replicate]
theorem xC_len : xC.length = 144 := by simp only [xC, List.length_replicate]

theorem sorted (o : List (BitVec 8)) (ho : o.length = 144) : Sorted (L o) := by
  have := d0_len; have := d1_len; have := d2_len; have := d3_len
  unfold Sorted L
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, rCode, rD0, rD1, rD2,
    rD3, rOut, rXi, rGap, rHt, rIv, rKey, rStk, rInp, outA, xiA, ivA, keyA, bA, inpA,
    BitVec.toNat_ofNat, code_len', ht_len, zC_len, xC_len, ks_length, ho, List.length_replicate]
  omega

theorem nowrap (o : List (BitVec 8)) (ho : o.length = 144) : ∀ r ∈ L o, NoWrap r := by
  have := d0_len; have := d1_len; have := d2_len; have := d3_len
  unfold L NoWrap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, rCode, rD0, rD1, rD2,
    rD3, rOut, rXi, rGap, rHt, rIv, rKey, rStk, rInp, outA, xiA, ivA, keyA, bA, inpA,
    BitVec.toNat_ofNat, code_len', ht_len, zC_len, xC_len, ks_length, ho, List.length_replicate]
  omega

theorem has (o : List (BitVec 8)) (ho : o.length = 144) (r : Rg) (hr : r ∈ L o) : Has (mC o) r :=
  has_memOf (sorted o ho) (nowrap o ho) hr

theorem loaded_of_has (p : Program) (m : Memory) (a : BitVec 64) (c : List (BitVec 8))
    (hb : p.base = a) (hc : p.code = c) (h4 : a.toNat % 4 = 0)
    (hl : a.toNat + c.length ≤ 2 ^ 64) (h : Has m ⟨a, c, Perm.rx⟩) : p.CodeLoaded m := by
  subst hb hc
  unfold Program.CodeLoaded
  exact ⟨h4, hl, fun i hi => ⟨has_read8 h i hi, has_perm h i hi, has_lazy h i hi⟩⟩

theorem codeLoaded0 (o : List (BitVec 8)) (ho : o.length = 144) :
    (P pl0 hooks0).CodeLoaded (mC o) :=
  loaded_of_has _ _ 0x100000#64 codeC (by rw [prog_base]; rfl) rfl (by decide)
    (by rw [code_len']; decide) (has o ho rCode (by simp [L]))

/-! ## The precondition -/

def gC (o : List (BitVec 8)) : BulkGhost :=
  (some false, false, false, keyC, ksC, xC, o, zC, 0#128, zC)

def regsC (i : BitVec 5) : BitVec 64 :=
  if i = 0#5 then inpA else if i = 1#5 then 1152#64 else if i = 2#5 then outA
  else if i = 3#5 then xiA else if i = 4#5 then ivA else if i = 5#5 then keyA
  else if i = 30#5 then lrA else 0#64

def sC (o : List (BitVec 8)) : State :=
  { regs := ⟨regsC⟩, sp := spA, pc := pl0.base + BitVec.ofNat 64 48352, status := .Running,
    mem := mC o }

theorem pre_holds (o : List (BitVec 8)) (ho : o.length = 144) :
    mC o ⊨ (withData pl0 (kernelSpec 32 true)).pre (gC o) (sC o) ∗ emp := by
  have l0 := d0_len; have l1 := d1_len; have l2 := d2_len; have l3 := d3_len
  have H := has o ho
  have hin := Own.bytes (m := mC o) (a := inpA) (bs := xC) (H rInp (by simp [L]))
    (by rw [xC_len]; decide)
  have hout := Own.bytes (m := mC o) (a := outA) (bs := o) (H (rOut o) (by simp [L]))
    (by rw [ho]; decide)
  have hxi := Own.bytes (m := mC o) (a := xiA) (bs := zC) (H rXi (by simp [L]))
    (by rw [zC_len]; decide)
  have hht := Own.bytes (m := mC o) (a := 0x310020#64) (bs := htable 0#128) (H rHt (by simp [L]))
    (by rw [ht_len]; decide)
  have hiv := Own.bytes (m := mC o) (a := ivA) (bs := zC) (H rIv (by simp [L]))
    (by rw [zC_len]; decide)
  have hkey := Own.bytes (m := mC o) (a := keyA) (bs := ksC) (H rKey (by simp [L]))
    (by rw [ks_length]; decide)
  have hstk := Own.region (m := mC o) (a := bA) (bs := List.replicate 80 0#8)
    (H rStk (by simp [L])) (by rw [List.length_replicate]; decide)
  have h0 := Own.bytesRO (m := mC o) (a := 0x120000#64) (bs := dat d0) (H rD0 (by simp [L]))
    (by simp only [BitVec.toNat_ofNat]; omega)
  have h1 := Own.bytesRO (m := mC o) (a := 0x120100#64) (bs := dat d1) (H rD1 (by simp [L]))
    (by simp only [BitVec.toNat_ofNat]; omega)
  have h2 := Own.bytesRO (m := mC o) (a := 0x120200#64) (bs := dat d2) (H rD2 (by simp [L]))
    (by simp only [BitVec.toNat_ofNat]; omega)
  have h3 := Own.bytes (m := mC o) (a := 0x120300#64) (bs := dat d3) (H rD3 (by simp [L]))
    (by simp only [BitVec.toNat_ofNat]; omega)
  rw [xC_len] at hin
  rw [ho] at hout
  rw [zC_len] at hxi hiv
  rw [ht_len] at hht
  rw [ks_length] at hkey
  rw [List.length_replicate] at hstk
  simp only [inpA, outA, xiA, ivA, keyA, bA, BitVec.toNat_ofNat] at hin hout hxi hht hiv hkey hstk h0 h1 h2 h3
  have hpre : (withData pl0 (kernelSpec 32 true)).pre (gC o) (sC o) =
      ((⌜BulkOk 32 (gC o) ∧ ((sC o).readReg64 .x1).toNat = 8 * (gC o).input.length⌝ ∗
        ((((inpA ↦ₛ xC) ∗ (outA ↦ₛ o)) ∗ ((xiA ↦ₛ zC) ∗ ((0x310020#64 ↦ₛ htable 0#128) ∗
          ((ivA ↦ₛ zC) ∗ (keyA ↦ₛ ksC))))) ∗ memRegion bA 80)) ∗
        opensslDebianAesGcmLib.dataInit pl0) := by
    have r0 : (sC o).readReg64 .x0 = inpA := rfl
    have r2 : (sC o).readReg64 .x2 = outA := rfl
    have r3 : (sC o).readReg64 .x3 = xiA := rfl
    have r4 : (sC o).readReg64 .x4 = ivA := rfl
    have r5 : (sC o).readReg64 .x5 = keyA := rfl
    have hsp : (sC o).sp - BitVec.ofNat 64 80 = bA := show spA - BitVec.ofNat 64 80 = bA by decide
    have hx : xiA + 32#64 = 0x310020#64 := by decide
    simp only [withData, kernelSpec]
    unfold stackFrame
    rw [r0, r2, r3, r4, r5, hsp]
    simp only [bulkMem, gC, ioPre, bytesIn, Bool.false_eq_true, if_false, hx]
  have hdata : opensslDebianAesGcmLib.dataInit pl0 =
      ((0x120000#64 ↦ᵣ dat d0) ∗ ((0x120100#64 ↦ᵣ dat d1) ∗ ((0x120200#64 ↦ᵣ dat d2) ∗
        (0x120300#64 ↦ₛ dat d3)))) := by
    unfold PlacedLib.dataInit
    rw [show opensslDebianAesGcmLib.data = [d0, d1, d2, d3] by
      unfold opensslDebianAesGcmLib; rfl]
    have ro : d0.readOnly = true ∧ d1.readOnly = true ∧ d2.readOnly = true ∧
        d3.readOnly = false := by decide +kernel
    have a0 : pl0.ρ d0.sym = 0x120000#64 := by decide +kernel
    have a1 : pl0.ρ d1.sym = 0x120100#64 := by decide +kernel
    have a2 : pl0.ρ d2.sym = 0x120200#64 := by decide +kernel
    have a3 : pl0.ρ d3.sym = 0x120300#64 := by decide +kernel
    simp only [List.map_cons, List.map_nil, sepAll, ro.1, ro.2.1, ro.2.2.1, ro.2.2.2, if_true,
      Bool.false_eq_true, if_false, a0, a1, a2, a3]
    rfl
  have hpure : BulkOk 32 (gC o) ∧ ((sC o).readReg64 .x1).toNat = 8 * (gC o).input.length := by
    refine ⟨⟨sched, Or.inr key_length, ?_, ?_, ?_, zC_len, zC_len⟩, ?_⟩
    · rw [xC_len]
    · rw [xC_len]; decide
    · rw [ho, xC_len]
    · show (1152#64).toNat = 8 * xC.length
      rw [xC_len]; rfl
  have hbulk := (Own.sep (Own.sep hin hout (fun y p q => by omega))
    (Own.sep hxi (Own.sep hht (Own.sep hiv hkey (fun y p q => by omega))
      (fun y p q => by omega)) (fun y p q => by omega)) (fun y p q => by omega))
  have hspec := Own.sep (Own.pure (m := mC o) hpure)
    (Own.sep hbulk hstk (fun y p q => by omega)) (fun y p q => by omega)
  have hd := Own.sep h0 (Own.sep h1 (Own.sep h2 h3 (fun y p q => by omega))
    (fun y p q => by omega)) (fun y p q => by omega)
  have hall := Own.sep (Own.sep hspec hd (fun y p q => by omega)) (Own.emp (m := mC o))
    (fun y _ q => by omega)
  rw [hpre, hdata]
  exact hall.sat

/-! ## The run -/

theorem outx (k : Nat) (h : k + 16 ≤ 128) :
    Out (outA + 128#64) (outA + BitVec.ofNat 64 k) 16 := by
  intro i hi e
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
  have := congrArg BitVec.toNat (BitVec.add_right_inj outA |>.mp e)
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- What holds between the tail's segments: `x0` is `inp + i`, `x2` is `out + j`. -/
structure St (m0 : Memory) (off i j : Nat) (s : State) : Prop where
  run : s.status = .Running
  code : (P pl0 hooks0).CodeLoaded s.mem
  pc : s.pc = pl0.base + BitVec.ofNat 64 off
  al : s.spAligned = true
  sp : s.sp = bA
  x0 : s.regs.regs 0#5 = inpA + BitVec.ofNat 64 i
  x2 : s.regs.regs 2#5 = outA + BitVec.ofNat 64 j
  x3 : s.regs.regs 3#5 = xiA
  x10 : s.regs.regs 10#5 = bA + 64#64
  x16 : s.regs.regs 16#5 = ivA
  x30 : s.regs.regs 30#5 = lrA
  mono : Mono m0 s.mem
  keep : s.mem.cells (outA + 128#64) = m0.cells (outA + 128#64)

structure Mem0 (m0 : Memory) : Prop where
  inp : RW m0 inpA 144
  out : RW m0 outA 144
  xi : RW m0 xiA 224
  iv : RW m0 ivA 16
  key : RW m0 keyA 244
  stk : RW m0 bA 80

theorem mem0 (o : List (BitVec 8)) (ho : o.length = 144) : Mem0 (mC o) := by
  have H := has o ho
  have go : ∀ r ∈ L o, r.p = Perm.rw → RW (mC o) r.a r.bs.length :=
    fun r hr hp => rw_of_has (H r hr) hp
  have g1 := go rInp (by simp [L]) rfl
  have g2 := go (rOut o) (by simp [L]) rfl
  have g3 := go rXi (by simp [L]) rfl
  have g4 := go rGap (by simp [L]) rfl
  have g5 := go rHt (by simp [L]) rfl
  have g6 := go rIv (by simp [L]) rfl
  have g7 := go rKey (by simp [L]) rfl
  have g8 := go rStk (by simp [L]) rfl
  simp only [rInp, rOut, rXi, rGap, rHt, rIv, rKey, rStk, xC_len, zC_len, ht_len, ks_length, ho,
    List.length_replicate] at g1 g2 g3 g4 g5 g6 g7 g8
  have g34 : RW (mC o) xiA 32 := rw_append (n := 16) (k := 16) g3 g4
  have gx : RW (mC o) xiA 224 := rw_append (n := 32) (k := 192) g34 g5
  exact ⟨g1, g2, gx, g6, g7, g8⟩

theorem rdM {m0 m : Memory} (hm : Mono m0 m) {a b : BitVec 64} {n k len : Nat} (h : RW m0 a n)
    (e : b = a + BitVec.ofNat 64 k) (hk : k + len ≤ n) : Rd m b len := by
  intro o l hl
  rw [e, add_add_ofNat]
  exact (hm _ _).1 (rd_of_rw h (k + o) l (by omega))

theorem wrM {m0 m : Memory} (hm : Mono m0 m) {a b : BitVec 64} {n k len : Nat} (h : RW m0 a n)
    (e : b = a + BitVec.ofNat 64 k) (hk : k + len ≤ n) : Wr m b len := by
  intro o l hl
  rw [e, add_add_ofNat]
  exact (hm _ _).2 (wr_of_rw h (k + o) l (by omega))

theorem z64 (a : BitVec 64) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm

/-- A tail stage: it reads sixteen bytes at `x0`, writes sixteen at `x2` and advances both. -/
theorem stage {m0 : Memory} (M : Mem0 m0) (seg : List Instr) (F G k : Nat) (hk : k ≤ 6)
    (hreach : ∀ (s : State) (Q : State → Prop), s.status = .Running →
      (P pl0 hooks0).CodeLoaded s.mem → s.pc = pl0.base + BitVec.ofNat 64 F → s.spAligned = true →
      Rd s.mem (s.regs.regs 0#5) 16 → Wr s.mem (s.regs.regs 2#5) 16 →
      Rd s.mem (s.regs.regs 3#5) 224 →
      ((runI seg s).status = .Running → (runI seg s).pc = pl0.base + BitVec.ofNat 64 G →
        (P pl0 hooks0).CodeLoaded (runI seg s).mem → (runI seg s).sp = s.sp →
        Mono s.mem (runI seg s).mem → Reach (P pl0 hooks0) (runI seg s) Q) →
      Reach (P pl0 hooks0) s Q)
    (hmem : ∀ s, (runI seg s).mem = s.mem.write128 (s.regs.regs 2#5) (s.vregs.regs 9#5))
    (h0 : ∀ s, (runI seg s).regs.regs 0#5 = s.regs.regs 0#5 + 0x10#64)
    (h2 : ∀ s, (runI seg s).regs.regs 2#5 = s.regs.regs 2#5 + 16#64)
    (h3 : ∀ s, (runI seg s).regs.regs 3#5 = s.regs.regs 3#5)
    (h10 : ∀ s, (runI seg s).regs.regs 10#5 = s.regs.regs 10#5)
    (h16 : ∀ s, (runI seg s).regs.regs 16#5 = s.regs.regs 16#5)
    (h30 : ∀ s, (runI seg s).regs.regs 30#5 = s.regs.regs 30#5)
    (s : State) (Q : State → Prop) (I : St m0 F (16 * k + 16) (16 * k) s)
    (K : ∀ s', St m0 G (16 * (k + 1) + 16) (16 * (k + 1)) s' → Reach (P pl0 hooks0) s' Q) :
    Reach (P pl0 hooks0) s Q := by
  refine hreach s Q I.run I.code I.pc I.al (rdM I.mono M.inp I.x0 (by omega))
    (wrM I.mono M.out I.x2 (by omega)) (rdM I.mono M.xi (I.x3.trans (z64 _)) (by omega))
    (fun r p c sp mo => K _ ?_)
  refine ⟨r, c, p, ?_, sp.trans I.sp, ?_, ?_, (h3 s).trans I.x3, (h10 s).trans I.x10,
    (h16 s).trans I.x16, (h30 s).trans I.x30, I.mono.trans mo, ?_⟩
  · have := I.al; unfold State.spAligned at this ⊢; rwa [sp]
  · rw [h0, I.x0, BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 * k + 16 + 16 = 16 * (k + 1) + 16 by omega]
  · rw [h2, I.x2, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 * k + 16 = 16 * (k + 1) by omega]
  · rw [hmem, I.x2, w128_cells' _ _ _ _ (outx (16 * k) (by omega))]
    exact I.keep

/-- The state at the first branch (`+0x31c`). -/
structure At31c (m0 : Memory) (s : State) : Prop where
  run : s.status = .Running
  code : (P pl0 hooks0).CodeLoaded s.mem
  pc : s.pc = pl0.base + BitVec.ofNat 64 49412
  al : s.spAligned = true
  sp : s.sp = bA
  x0 : s.regs.regs 0#5 = inpA
  x2 : s.regs.regs 2#5 = outA
  x3 : s.regs.regs 3#5 = xiA
  x4 : s.regs.regs 4#5 = 0x8000000000000050#64
  x10 : s.regs.regs 10#5 = bA + 64#64
  x16 : s.regs.regs 16#5 = ivA
  x30 : s.regs.regs 30#5 = lrA
  flags : s.pstate = (AddWithCarry64 inpA (~~~(0x8000000000000040#64)) true).2
  mono : Mono m0 s.mem
  keep : s.mem.cells (outA + 128#64) = m0.cells (outA + 128#64)

theorem to31c (m0 : Memory) (M : Mem0 m0) (s0 : State) (es : s0.status = .Running)
    (ec : (P pl0 hooks0).CodeLoaded s0.mem) (ep : s0.pc = pl0.base + BitVec.ofNat 64 48352)
    (esp : s0.sp = spA) (er : s0.regs.regs = regsC) (em : s0.mem = m0)
    (Q : State → Prop) (K : ∀ s, At31c m0 s → Reach (P pl0 hooks0) s Q) :
    Reach (P pl0 hooks0) s0 Q := by
  have hP := AesGcmDebianNonvac.placeable
  refine reach_entry hP s0 _ es ec ep
    (by rw [er]; show (1152#64 : BitVec 64) ≠ 0#64; decide) ?_
  generalize e1 : ({ s0 with pc := pl0.base + BitVec.ofNat 64 48360 } : State) = s1
  have es1 : s1.status = .Running := by rw [← e1]; exact es
  have ec1 : (P pl0 hooks0).CodeLoaded s1.mem := by rw [← e1]; exact ec
  have ep1 : s1.pc = pl0.base + BitVec.ofNat 64 48360 := by rw [← e1]
  have esp1 : s1.sp = spA := by rw [← e1]; exact esp
  have er1 : s1.regs.regs = regsC := by rw [← e1]; exact er
  have em1 : s1.mem = m0 := by rw [← e1]; exact em
  refine reach_prologue hP s1 _ es1 ec1 ep1 bA (by rw [esp1]; decide) (by decide)
    (by unfold State.spAligned; rw [esp1]; decide)
    (wrM (em1 ▸ Mono.refl _ : Mono m0 s1.mem) M.stk (z64 _) (by omega)) ?_
  intro s2 r2 p2 c2 sp2 al2 regs2 fr2 mo2
  have mo2' : Mono m0 s2.mem := em1 ▸ mo2
  rw [er1] at regs2
  have g : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 16#5 → r ≠ 8#5 → r ≠ 5#5 → s2.regs.regs r = regsC r := by
    intro r a b c d
    rw [regs2, upd_ne _ _ d, upd_ne _ _ c, upd_ne _ _ b, upd_ne _ _ a]
  have c0 : regsC 0#5 = inpA := by decide
  have c1 : regsC 1#5 = 1152#64 := by decide
  have c2' : regsC 2#5 = outA := by decide
  have c3' : regsC 3#5 = xiA := by decide
  have c4' : regsC 4#5 = ivA := by decide
  have c5' : regsC 5#5 = keyA := by decide
  have c30 : regsC 30#5 = lrA := by decide
  have g0 : s2.regs.regs 0#5 = inpA :=
    (g _ (by decide) (by decide) (by decide) (by decide)).trans c0
  have g1 : s2.regs.regs 1#5 = 1152#64 :=
    (g _ (by decide) (by decide) (by decide) (by decide)).trans c1
  have g2 : s2.regs.regs 2#5 = outA :=
    (g _ (by decide) (by decide) (by decide) (by decide)).trans c2'
  have g3 : s2.regs.regs 3#5 = xiA :=
    (g _ (by decide) (by decide) (by decide) (by decide)).trans c3'
  have g30 : s2.regs.regs 30#5 = lrA :=
    (g _ (by decide) (by decide) (by decide) (by decide)).trans c30
  have g9 : s2.regs.regs 9#5 = 144#64 := by
    rw [regs2, upd_ne _ _ (by decide : (9#5 : BitVec 5) ≠ 5#5),
      upd_ne _ _ (by decide : (9#5 : BitVec 5) ≠ 8#5),
      upd_ne _ _ (by decide : (9#5 : BitVec 5) ≠ 16#5), upd_same, c1]
    decide
  have g16 : s2.regs.regs 16#5 = ivA := by
    rw [regs2, upd_ne _ _ (by decide : (16#5 : BitVec 5) ≠ 5#5),
      upd_ne _ _ (by decide : (16#5 : BitVec 5) ≠ 8#5), upd_same, c4']
  have g8 : s2.regs.regs 8#5 = keyA := by
    rw [regs2, upd_ne _ _ (by decide : (8#5 : BitVec 5) ≠ 5#5), upd_same, c5']
  have k2 : s2.mem.cells (outA + 128#64) = m0.cells (outA + 128#64) := by
    rw [← em1]
    refine fr2 _ (fun i hi e => ?_)
    have := congrArg BitVec.toNat e
    simp only [outA, bA, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  -- 0x2c .. 0x31c
  refine reachHead hP s2 _ r2 c2 p2 al2 (rdM mo2' M.iv (g16.trans (z64 _)) (by omega))
    (rdM mo2' M.key (g8.trans (z64 _)) (by omega))
    (rdM mo2' M.xi (g3.trans (z64 _)) (by omega)) (fun r3 p3 c3 sp3 mo3 => ?_)
  have h0 := HeadSeg.out_x0 s2
  have h2 := HeadSeg.out_x2 s2
  have h3 := HeadSeg.out_x3 s2
  have h4 := HeadSeg.out_x4 s2
  have h5 := HeadSeg.out_x5 s2
  have h10 := HeadSeg.out_x10 s2
  have h16 := HeadSeg.out_x16 s2
  have h30 := HeadSeg.out_x30 s2
  have hm := HeadSeg.out_mem s2
  have hf := HeadSeg.out_flags s2
  rw [g0] at h0
  rw [g2] at h2
  rw [g3] at h3
  rw [g0, g1, show inpA + ((1152#64 : BitVec 64) >>> 3) = 0x8000000000000050#64 by decide] at h4
  rw [g9, g0, show (((144#64 : BitVec 64) - ((0x001#12).zeroExtend 64)) &&&
    (0xffffffffffffff80#64)) + inpA = 0x8000000000000040#64 by decide] at h5
  rw [sp2, show bA + ((0x040#12).zeroExtend 64) = bA + 64#64 by decide] at h10
  rw [g16] at h16
  rw [g30] at h30
  rw [g0, g9, show (((144#64 : BitVec 64) - ((0x001#12).zeroExtend 64)) &&&
    (0xffffffffffffff80#64)) + inpA = 0x8000000000000040#64 by decide] at hf
  generalize runI iHead s2 = s3 at r3 p3 c3 sp3 mo3 h0 h2 h3 h4 h5 h10 h16 h30 hm hf ⊢
  exact K s3 ⟨r3, c3, p3, by unfold State.spAligned at al2 ⊢; rwa [sp3], sp3.trans sp2, h0, h2,
    h3, h4, h10, h16, h30, hf, mo2'.trans mo3, by rw [hm]; exact k2⟩

theorem toTail (m0 : Memory) (M : Mem0 m0) (s3 : State) (I : At31c m0 s3)
    (Q : State → Prop) (K : ∀ s, St m0 52424 (16 * 0 + 16) (16 * 0) s → Reach (P pl0 hooks0) s Q) :
    Reach (P pl0 hooks0) s3 Q := by
  have hP := AesGcmDebianNonvac.placeable
  obtain ⟨r3, c3, p3, al3, sp3, h0, h2, h3, h4, h10, h16, h30, hf, mo3', k3⟩ := I
  -- the signed comparison
  refine br_31c hP s3 _ r3 c3 p3 inpA 0x8000000000000040#64 hf ?_
  rw [if_pos (by decide)]
  refine reachTStart hP { s3 with pc := pl0.base + BitVec.ofNat 64 52184 } _ r3 c3 rfl al3
    (rdM mo3' M.inp (h0.trans (z64 _)) (by omega))
    (rdM mo3' M.xi (h3.trans (z64 _)) (by omega)) (fun r4 p4 c4 sp4 mo4 => ?_)
  generalize e3 : ({ s3 with pc := pl0.base + BitVec.ofNat 64 52184 } : State) = t3 at r4 p4 c4 sp4 mo4 ⊢
  have t0 : t3.regs.regs 0#5 = inpA := by rw [← e3]; exact h0
  have t2 : t3.regs.regs 2#5 = outA := by rw [← e3]; exact h2
  have t3' : t3.regs.regs 3#5 = xiA := by rw [← e3]; exact h3
  have t4 : t3.regs.regs 4#5 = 0x8000000000000050#64 := by rw [← e3]; exact h4
  have t10 : t3.regs.regs 10#5 = bA + 64#64 := by rw [← e3]; exact h10
  have t16 : t3.regs.regs 16#5 = ivA := by rw [← e3]; exact h16
  have t30 : t3.regs.regs 30#5 = lrA := by rw [← e3]; exact h30
  have tsp : t3.sp = bA := by rw [← e3]; exact sp3
  have tm : t3.mem = s3.mem := by rw [← e3]
  have u0 := TStartSeg.out_x0 t3
  have u2 := TStartSeg.out_x2 t3
  have u3 := TStartSeg.out_x3 t3
  have u10 := TStartSeg.out_x10 t3
  have u16 := TStartSeg.out_x16 t3
  have u30 := TStartSeg.out_x30 t3
  have um := TStartSeg.out_mem t3
  have uf := TStartSeg.out_flags t3
  rw [t0] at u0
  rw [t2] at u2
  rw [t3'] at u3
  rw [t10] at u10
  rw [t16] at u16
  rw [t30] at u30
  rw [t4, t0, show (0x8000000000000050#64 : BitVec 64) - inpA = 144#64 by decide] at uf
  have mo4' : Mono m0 (runI iTStart t3).mem := (tm ▸ mo3' : Mono m0 t3.mem).trans mo4
  have sp4' : (runI iTStart t3).sp = bA := sp4.trans tsp
  generalize runI iTStart t3 = s4 at r4 p4 c4 sp4' mo4' u0 u2 u3 u10 u16 u30 um uf ⊢
  refine br_c14 hP s4 _ r4 c4 p4 144#64 ((0x070#12).zeroExtend 64) uf ?_
  rw [if_pos (by decide)]
  have I1 : St m0 52424 (16 * 0 + 16) (16 * 0)
      { s4 with pc := pl0.base + BitVec.ofNat 64 52424 } := by
    refine ⟨r4, c4, rfl, ?_, sp4', u0, u2.trans (z64 _), u3, u10, u16, u30, mo4', ?_⟩
    · show (s4.sp &&& 15#64 == 0#64) = true
      rw [sp4']; decide
    · show s4.mem.cells _ = _
      rw [um, tm]; exact k3
  exact K _ I1

theorem toRet (m0 : Memory) (M : Mem0 m0) (s : State)
    (I1 : St m0 52424 (16 * 0 + 16) (16 * 0) s) :
    Reach (P pl0 hooks0) s (fun s => s.status = .Running ∧ s.pc = lrA ∧
      s.mem.cells (outA + 128#64) = m0.cells (outA + 128#64)) := by
  have hP := AesGcmDebianNonvac.placeable
  refine stage M iStage1 52424 52472 0 (by omega)
    (fun s Q a b c d e f g h => reachStage1 hP s Q a b c d e f g h)
    Stage1Seg.out_mem Stage1Seg.out_x0 Stage1Seg.out_x2 Stage1Seg.out_x3 Stage1Seg.out_x10
    Stage1Seg.out_x16 Stage1Seg.out_x30 _ _ I1 (fun s5 I2 => ?_)
  refine stage M iStage2 52472 52528 1 (by omega)
    (fun s Q a b c d e f g h => reachStage2 hP s Q a b c d e f g h)
    Stage2Seg.out_mem Stage2Seg.out_x0 Stage2Seg.out_x2 Stage2Seg.out_x3 Stage2Seg.out_x10
    Stage2Seg.out_x16 Stage2Seg.out_x30 _ _ I2 (fun s6 I3 => ?_)
  refine stage M iStage3 52528 52588 2 (by omega)
    (fun s Q a b c d e f g h => reachStage3 hP s Q a b c d e f g h)
    Stage3Seg.out_mem Stage3Seg.out_x0 Stage3Seg.out_x2 Stage3Seg.out_x3 Stage3Seg.out_x10
    Stage3Seg.out_x16 Stage3Seg.out_x30 _ _ I3 (fun s7 I4 => ?_)
  refine stage M iStage4 52588 52644 3 (by omega)
    (fun s Q a b c d e f g h => reachStage4 hP s Q a b c d e f g h)
    Stage4Seg.out_mem Stage4Seg.out_x0 Stage4Seg.out_x2 Stage4Seg.out_x3 Stage4Seg.out_x10
    Stage4Seg.out_x16 Stage4Seg.out_x30 _ _ I4 (fun s8 I5 => ?_)
  refine stage M iStage5 52644 52716 4 (by omega)
    (fun s Q a b c d e f g h => reachStage5 hP s Q a b c d e f g h)
    Stage5Seg.out_mem Stage5Seg.out_x0 Stage5Seg.out_x2 Stage5Seg.out_x3 Stage5Seg.out_x10
    Stage5Seg.out_x16 Stage5Seg.out_x30 _ _ I5 (fun s9 I6 => ?_)
  refine stage M iStage6 52716 52780 5 (by omega)
    (fun s Q a b c d e f g h => reachStage6 hP s Q a b c d e f g h)
    Stage6Seg.out_mem Stage6Seg.out_x0 Stage6Seg.out_x2 Stage6Seg.out_x3 Stage6Seg.out_x10
    Stage6Seg.out_x16 Stage6Seg.out_x30 _ _ I6 (fun s10 I7 => ?_)
  refine stage M iStage7 52780 52852 6 (by omega)
    (fun s Q a b c d e f g h => reachStage7 hP s Q a b c d e f g h)
    Stage7Seg.out_mem Stage7Seg.out_x0 Stage7Seg.out_x2 Stage7Seg.out_x3 Stage7Seg.out_x10
    Stage7Seg.out_x16 Stage7Seg.out_x30 _ _ I7 (fun s11 I => ?_)
  -- the last block
  have x2' : s11.regs.regs 2#5 = outA + BitVec.ofNat 64 112 := I.x2
  refine reachFin hP s11 _ I.run I.code I.pc I.al
    (wrM I.mono M.iv (I.x16.trans (z64 _)) (by omega))
    (rdM I.mono M.out x2' (by omega)) (wrM I.mono M.out x2' (by omega))
    (rdM I.mono M.stk (show s11.regs.regs 10#5 = bA + BitVec.ofNat 64 64 from I.x10) (by omega))
    (rdM I.mono M.xi (I.x3.trans (z64 _)) (by omega))
    (wrM I.mono M.xi (I.x3.trans (z64 _)) (by omega)) (fun r5 p5 c5 sp5 mo5 => ?_)
  have f30 := FinSeg.out_x30 s11
  rw [I.x30] at f30
  have fk : (runI iFin s11).mem.cells (outA + 128#64) = m0.cells (outA + 128#64) := by
    have oiv : Out (outA + 128#64) (ivA + 0x0000000000000000#64) 16 := fun i hi e => by
      have := congrArg BitVec.toNat e
      simp only [outA, ivA, BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    have oxi : Out (outA + 128#64) xiA 16 := fun i hi e => by
      have := congrArg BitVec.toNat e
      simp only [outA, xiA, BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    rw [FinSeg.out_frame s11 _ (by rw [I.x3]; exact oxi) (by rw [x2']; exact outx 112 (by omega))
      (by rw [I.x16]; exact oiv)]
    exact I.keep
  have mo6 : Mono m0 (runI iFin s11).mem := I.mono.trans mo5
  have sp6 : (runI iFin s11).sp = bA := sp5.trans I.sp
  generalize runI iFin s11 = s12 at r5 p5 c5 sp6 mo6 f30 fk ⊢
  -- `ret`
  refine reach_epilogue hP s12 _ r5 c5 p5 (by
      show (s12.sp &&& 15#64 == 0#64) = true
      rw [sp6]; decide)
    (rdM mo6 M.stk (sp6.trans (z64 _)) (by omega)) (fun sf rf pf mf => ?_)
  exact Reach.done ⟨rf, pf.trans f30, by rw [mf]; exact fk⟩

theorem run (m0 : Memory) (M : Mem0 m0) (s0 : State) (es : s0.status = .Running)
    (ec : (P pl0 hooks0).CodeLoaded s0.mem) (ep : s0.pc = pl0.base + BitVec.ofNat 64 48352)
    (esp : s0.sp = spA) (er : s0.regs.regs = regsC) (em : s0.mem = m0) :
    Reach (P pl0 hooks0) s0 (fun s => s.status = .Running ∧ s.pc = lrA ∧
      s.mem.cells (outA + 128#64) = m0.cells (outA + 128#64)) :=
  to31c m0 M s0 es ec ep esp er em _ fun s3 I =>
    toTail m0 M s3 I _ fun s I1 => toRet m0 M s I1

/-! ## The contradiction -/

/-- Nothing can be executed at the (odd) return address. -/
theorem no_code_at_lr (m : Memory) :
    (P pl0 hooks0).fetchMem m lrA = none ∧ (P pl0 hooks0).externAt? lrA = none := by
  have e : (P pl0 hooks0).externAt? lrA = none := by
    have h : ∀ e ∈ opensslDebianAesGcmText.externs,
        ((pl0.ρ e - pl0.base).toNat == (lrA - pl0.base).toNat) = false := by
      rw [text_externs]; decide +kernel
    rw [prog_externAt, findSome_none, findSome_none]
    · rfl
    · intro x _; exact ite_self _
    · intro x hx
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
      simp only [h e' he', Bool.false_eq_true, if_false]
  refine ⟨?_, e⟩
  unfold Program.fetchMem
  rw [e, if_neg (by simp), if_pos (by decide)]

/-- What the postcondition says about output byte 128, over arbitrary values. -/
theorem post_byte (pl : Placement) (s0 sf : State) (key ks x o xi ivb : List (BitVec 8))
    (H : BitVec 128)
    (hpost : sf.mem ⊨ (withData pl (kernelSpec 32 true)).post
      (some false, false, false, key, ks, x, o, xi, H, ivb) s0 sf ∗ emp)
    (hy : 128 < (gctr key (blockOfBytes ivb) x).length) :
    sf.mem.read8 (s0.readReg64 .x2 + 128#64) = (gctr key (blockOfBytes ivb) x)[128] := by
  simp only [withData, kernelSpec, bulkMemPost, ioPost, if_true] at hpost
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hpost
  obtain ⟨h1, g1, d1, rfl, hh1, -⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨h2, g2, d2, rfl, hh2, -⟩ := SepProp.holds_sepConj_iff.mp hh1
  obtain ⟨g3, h3, d3, rfl, -, hh3⟩ := SepProp.holds_sepConj_iff.mp hh2
  obtain ⟨h4, g4, d4, rfl, hh4, -⟩ := SepProp.holds_sepConj_iff.mp hh3
  obtain ⟨h5, g5, d5, rfl, hh5, -⟩ := SepProp.holds_sepConj_iff.mp hh4
  obtain ⟨g6, q, d6, rfl, -, hq⟩ := SepProp.holds_sepConj_iff.mp hh5
  have mq : q.Matches sf.mem :=
    Heap.Matches.of_union_right d6 (Heap.Matches.of_union_left (Heap.Matches.of_union_left
      (Heap.Matches.of_union_right d3 (Heap.Matches.of_union_left
        (Heap.Matches.of_union_left hm)))))
  exact (mq.1 _ _ (bytes_phys hq 128 hy)).1

theorem false_of_ok (ok : publicOk "unroll8_eor3_aes_gcm_enc_256_kernel"
    (fun _ => kernelSpec 32 true)) : False := by
  -- the initial output bytes differ from the ciphertext byte at offset 128
  obtain ⟨y, hy⟩ : ∃ y, y = gctr keyC (blockOfBytes zC) xC := ⟨_, rfl⟩
  have ylen : y.length = 144 := by rw [hy]; exact y_len _
  obtain ⟨c, hcy⟩ : ∃ c : BitVec 8, c ≠ y[128]'(by omega) := by
    by_cases h : y[128]'(by omega) = 0#8
    · exact ⟨1#8, by rw [h]; decide⟩
    · exact ⟨0#8, fun e => h e.symm⟩
  obtain ⟨o, hodef⟩ : ∃ o, o = List.replicate 144 c := ⟨_, rfl⟩
  have ho : o.length = 144 := by rw [hodef, List.length_replicate]
  have haddr : opensslDebianAesGcmLib.fnAddr pl0 "unroll8_eor3_aes_gcm_enc_256_kernel" =
      pl0.base + BitVec.ofNat 64 48352 := by
    unfold PlacedLib.fnAddr
    rw [lib_text]
    rw [show lookup "unroll8_eor3_aes_gcm_enc_256_kernel" opensslDebianAesGcmText.symbols
      = some 48352 by decide +kernel]
    rfl
  have al : (sC o).spAligned = true := by
    show (spA &&& 15#64 == 0#64) = true
    decide
  obtain ⟨sf, hst, hout⟩ := ok.2.2 pl0 hooks0 envOk (gC o) emp (sC o) haddr.symm rfl
    (pre_holds o ho) al (codeLoaded0 o ho)
  obtain ⟨s1, hst1, r1, p1, k1⟩ := run (mC o) (mem0 o ho) (sC o) rfl (codeLoaded0 o ho) rfl
    rfl rfl rfl
  rcases hout with ⟨ret, _, hpost⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
  rotate_left
  · exact (sat_pure_sep.mp h).1
  · exact (sat_pure_sep.mp h).1
  · exact (sat_pure_sep.mp h).1
  have pf : sf.pc = lrA := ret.1
  have rf : sf.status = .Running := ret.2.2
  have f1 : (P pl0 hooks0).fetchMem s1.mem s1.pc = none ∧
      (P pl0 hooks0).externAt? s1.pc = none := by rw [p1]; exact no_code_at_lr _
  have ff : (P pl0 hooks0).fetchMem sf.mem sf.pc = none ∧
      (P pl0 hooks0).externAt? sf.pc = none := by rw [pf]; exact no_code_at_lr _
  have : sf = s1 := steps_unique hst1 hst r1 rf f1.1 f1.2 ff.1 ff.2
  subst this
  -- the postcondition demands the ciphertext at the output
  have hread : sf.mem.read8 (outA + 128#64) = c := by
    have h128 : (128 : Nat) < o.length := by omega
    have := has_read8 (has o ho (rOut o) (by simp [L])) 128 h128
    have e : o[128] = c := by simp only [hodef, List.getElem_replicate]
    rw [show sf.mem.read8 (outA + 128#64) = (mC o).read8 (outA + 128#64) by
      simp only [Memory.read8, k1]]
    exact this.trans e
  have := post_byte pl0 (sC o) sf keyC ksC xC o zC zC 0#128 hpost (by rw [← hy]; omega)
  have e2 : (sC o).readReg64 .x2 = outA := rfl
  rw [e2] at this
  subst hy
  exact hcy (hread.symm.trans this)

end AesGcmCe
end

theorem solution : ¬ (AesGcmDebian.publicOk "unroll8_eor3_aes_gcm_enc_256_kernel"
    (fun _ => AesGcmDebian.kernelSpec 32 true)) :=
  AesGcmCe.false_of_ok
