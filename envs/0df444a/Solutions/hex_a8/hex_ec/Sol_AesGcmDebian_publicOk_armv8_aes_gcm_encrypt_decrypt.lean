-- Prove2me | solution 1 for AesGcmDebian.publicOk_armv8_aes_gcm_encrypt_decrypt
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-11-28T23:38:45.793129+00:00
-- url     : https://prove2.me/submissions/c7c6c6b6-9c97-486f-adae-7d46c69f59df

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
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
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

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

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

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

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

namespace AesGcmKdecDis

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

theorem text_weak : opensslDebianAesGcmText.weakRefs = [] := by unfold opensslDebianAesGcmText; rfl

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

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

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

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmText.symbols = some off) :
    opensslDebianAesGcmLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmKdecDis
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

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

end AesGcmFw
end

section
/-! # Machinery for the disproofs of the decrypt kernel contracts

The block executor's `eff`/`Ok`/`Good` and `Mono` are from the encrypt batch (q487,
`Solutions/AesGcmDebianKenc/Run.lean`). The rest: a safety predicate along the (deterministic) run,
and one lemma per kind of instruction. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def stepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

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


/-! ## Stores change only the bytes written -/

theorem cells_write8_ne (m : Memory) {a b : BitVec 64} (v : BitVec 8) (h : b ≠ a) :
    (m.write8 a v).cells b = m.cells b := by
  unfold Memory.write8
  simp [h]

theorem cells_write64 (m : Memory) (a b : BitVec 64) (v : BitVec 64)
    (h : ∀ k < 8, b ≠ a + BitVec.ofNat 64 k) : (m.write64 a v).cells b = m.cells b := by
  have h0 := h 0 (by omega)
  unfold Memory.write64
  simp only []
  rw [cells_write8_ne _ _ (h 7 (by omega)), cells_write8_ne _ _ (h 6 (by omega)),
    cells_write8_ne _ _ (h 5 (by omega)), cells_write8_ne _ _ (h 4 (by omega)),
    cells_write8_ne _ _ (h 3 (by omega)), cells_write8_ne _ _ (h 2 (by omega)),
    cells_write8_ne _ _ (h 1 (by omega)), cells_write8_ne _ _ (h 0 (by omega))]

/-- The memory invariant: permissions of `m0` are kept, and only bytes in `W` differ from `m0`. -/
structure Inv (W : BitVec 64 → Prop) (m0 m : Memory) : Prop where
  mono : Mono m0 m
  frame : ∀ a, ¬ W a → m.cells a = m0.cells a

theorem Inv.refl (W : BitVec 64 → Prop) (m0 : Memory) : Inv W m0 m0 := ⟨Mono.refl _, fun _ _ => rfl⟩

theorem Inv.w64 {W : BitVec 64 → Prop} {m0 m : Memory} (h : Inv W m0 m) (a v : BitVec 64)
    (hw : ∀ k < 8, W (a + BitVec.ofNat 64 k)) : Inv W m0 (m.write64 a v) := by
  refine ⟨h.mono.trans (mono_write64 _ _ _), fun b hb => ?_⟩
  show (m.write64 a v).cells b = m0.cells b
  rw [cells_write64 _ _ _ _ (fun k hk (e : b = a + BitVec.ofNat 64 k) => hb (by rw [e]; exact hw k hk)), h.frame b hb]

theorem Inv.w128 {W : BitVec 64 → Prop} {m0 m : Memory} (h : Inv W m0 m) (a : BitVec 64)
    (v : BitVec 128) (hw : ∀ k < 16, W (a + BitVec.ofNat 64 k)) : Inv W m0 (m.write128 a v) := by
  unfold Memory.write128
  refine Inv.w64 (Inv.w64 h a _ (fun k hk => hw k (by omega))) _ _ (fun k hk => ?_)
  have := hw (8 + k) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-! ## Safety along the run -/

/-- Every state reached from `s` that is running at `lr` satisfies the memory invariant. -/
def Safe (p : Program) (W : BitVec 64 → Prop) (m0 : Memory) (lr : BitVec 64) (s : State) : Prop :=
  ∀ sf, Steps p s sf → sf.status = .Running → sf.pc = lr → Inv W m0 sf.mem

theorem step_det {p : Program} {s s' : State} {i : Instr} (hf : p.fetchMem s.mem s.pc = some i)
    (h : Step p s s') : s' = p.evalInst i s := by
  have he : p.externAt? s.pc = none := by
    unfold Program.fetchMem at hf
    cases h : p.externAt? s.pc with
    | none => rfl
    | some f => rw [h] at hf; simp at hf
  cases h with
  | exec _ h2 => rw [hf] at h2; cases h2; rfl
  | halt_unmapped _ h2 _ => rw [hf] at h2; cases h2
  | externHook _ h2 _ => rw [he] at h2; cases h2
  | extern_fault _ h2 _ => rw [he] at h2; cases h2

theorem step_running {p : Program} {s s' : State} (h : Step p s s') : s.status = .Running := by
  cases h <;> assumption

theorem safe_step {p : Program} {W : BitVec 64 → Prop} {m0 : Memory} {lr : BitVec 64} {s : State}
    {i : Instr} (hI : Inv W m0 s.mem) (hf : p.fetchMem s.mem s.pc = some i)
    (h : Safe p W m0 lr (p.evalInst i s)) : Safe p W m0 lr s := by
  intro sf hst hr hpc
  cases hst with
  | refl => exact hI
  | step h1 h2 =>
    have := step_det hf h1
    subst this
    exact h sf h2 hr hpc

theorem safe_end {p : Program} {W : BitVec 64 → Prop} {m0 : Memory} {lr : BitVec 64} {s : State}
    (hI : Inv W m0 s.mem) (hf : p.fetchMem s.mem s.pc = none) (he : p.externAt? s.pc = none) :
    Safe p W m0 lr s := by
  intro sf hst hr _
  cases hst with
  | refl => exact hI
  | step h1 h2 =>
    cases h1 with
    | exec _ h3 => rw [hf] at h3; cases h3
    | halt_unmapped _ _ _ =>
      cases h2 with
      | refl => cases hr
      | step h4 _ => cases step_running h4
    | externHook _ h3 _ => rw [he] at h3; cases h3
    | extern_fault _ h3 _ => rw [he] at h3; cases h3

/-! ## The register side of a step, computed on a closed state -/

/-- The result of `i` on a state with the given registers (its memory and vector registers are
irrelevant to the other fields). -/
def core (i : Instr) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) :
    State :=
  execInstWithSvc id i (mkS default pc r sp ps default (fun _ => 0#128))

/-! ## One lemma per kind of instruction -/

section
variable {p : Program} {W : BitVec 64 → Prop} {m0 : Memory} {lr : BitVec 64} {s0 : State}
  {pc pc' : BitVec 64} {r r' : BitVec 5 → BitVec 64} {sp sp' : BitVec 64} {ps ps' : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {i : Instr}

/-- An instruction that does not touch memory. -/
theorem pure_step (hf : p.fetchMem m pc = some i)
    (h : ∀ svc, execInstWithSvc svc i (mkS s0 pc r sp ps m v) =
      mkS s0 (core i pc r sp ps).pc (core i pc r sp ps).regs.regs (core i pc r sp ps).sp
        (core i pc r sp ps).pstate m
        (execInstWithSvc svc i (mkS s0 pc r sp ps m v)).vregs.regs)
    (e1 : (core i pc r sp ps).pc = pc') (e2 : ∀ j, (core i pc r sp ps).regs.regs j = r' j)
    (e3 : (core i pc r sp ps).sp = sp') (e4 : (core i pc r sp ps).pstate = ps')
    (hI : Inv W m0 m) (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r' sp' ps' m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  refine safe_step hI hf ?_
  unfold Program.evalInst
  rw [h, e1, funext e2, e3, e4]; exact k _

/-- A vector instruction: only `pc` and the vector registers change. -/
theorem vec_step (hf : p.fetchMem m pc = some i)
    (h : ∀ svc, execInstWithSvc svc i (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (execInstWithSvc svc i (mkS s0 pc r sp ps m v)).vregs.regs)
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  refine safe_step hI hf ?_
  unfold Program.evalInst
  rw [h, hpc]; exact k _

/-- `stp x5, xzr, [sp, #imm]`. -/
theorem stp_step {a : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.stp .W64 (.gpr a) .xzr (.Offset .sp off)))
    (h1 : m.canWrite (sp + off) 8 = true) (h2 : m.canWrite (sp + off + 8#64) 8 = true)
    (hal : (sp &&& 0b1111#64) = 0#64) (ha : a ≠ 31#5)
    (hI : Inv W m0 m)
    (hI' : Inv W m0 ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) 0#64))
    (hpc : pc' = pc + 4#64)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  refine safe_step hI hf ?_
  unfold Program.evalInst
  have : execInstWithSvc (evalSvc p.svc) (.stp .W64 (.gpr a) .xzr (.Offset .sp off))
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps
      ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) 0#64) v := by
    simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, h1, h2, ha,
      Memory.writeSized, AddrMode.baseReg]
  rw [this, ← hpc]; exact k _ _ hI'

end

end AesGcmKdecDis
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

theorem code_len : opensslDebianAesGcmText.code.length = 66656 := by decide +kernel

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
  no_wrap := by decide +kernel
  len_aligned := by decide +kernel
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
  · decide +kernel
  · decide +kernel
  · unfold Link.DataDisjoint; decide +kernel
  · decide +kernel

theorem envOk : EnvOk pl0 hooks0 :=
  ⟨placeable, gotLocalRelaxed, armcapUniform, hooksOk, linkOk⟩

end AesGcmDebianNonvac

end

section
/-! # The counterexample state

Placement and hooks: those of the non-vacuity proof (`AesGcmDebianNonvac`). Nine blocks of input at
`2^63 - 128`, so that the input straddles address `2^63`; a separate output buffer holding bytes that
differ from the expected plaintext. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Fips197 Sp80038D AesGcmDebianNonvac

def inA : BitVec 64 := 0x7fffffffffffff80#64
def outA : BitVec 64 := 0x400000#64
def keyA : BitVec 64 := 0x210000#64
def xiA : BitVec 64 := 0x230000#64
def htA : BitVec 64 := 0x230020#64
def ivA : BitVec 64 := 0x211000#64
def spA : BitVec 64 := 0x7fff0000#64
def lrA : BitVec 64 := 0x60000#64

def keyB (kl : Nat) : List (BitVec 8) := List.replicate kl 0
def ksB (kl : Nat) : List (BitVec 8) :=
  expandedKey (keyB kl) ++ List.replicate (240 - 16 * (kl / 4 + 7)) 0 ++
    leBytes 4 (BitVec.ofNat 32 (kl / 4 + 6))
def xB : List (BitVec 8) := List.replicate 144 0
def xiB : List (BitVec 8) := List.replicate 16 0
def ivB : List (BitVec 8) := List.replicate 16 0
def htB : List (BitVec 8) := htable 0
def yB (kl : Nat) : List (BitVec 8) := gctr (keyB kl) (blockOfBytes ivB) xB
/-- The initial output: every byte the complement of the expected one. -/
def oB (kl : Nat) : List (BitVec 8) := (List.range 144).map fun i => ~~~((yB kl).getD i 0)

def gB (kl : Nat) : BulkGhost :=
  (some false, false, false, keyB kl, ksB kl, xB, oB kl, xiB, 0, ivB)

/-- The bytes the stores may change: the stack frame, `ivec`, `Xi`, the first eight output blocks. -/
def Wset (a : BitVec 64) : Prop :=
  (a - (spA - 80#64)).toNat < 80 ∨ (a - ivA).toNat < 16 ∨ (a - xiA).toNat < 16 ∨
    (a - outA).toNat < 128

instance : DecidablePred Wset := fun a => by unfold Wset; infer_instance

def dataRegs : List (BitVec 64 × List (BitVec 8)) :=
  opensslDebianAesGcmLib.data.map fun d => (pl0.ρ d.sym, opensslDebianAesGcmLib.patchedData pl0 d)

def Pg : Program := P pl0 hooks0

def inR (b : BitVec 64) (n : Nat) (a : BitVec 64) : Bool := decide ((a - b).toNat < n)

def byteAt (rs : List (BitVec 64 × List (BitVec 8))) (a : BitVec 64) : BitVec 8 :=
  match rs.find? fun r => inR r.1 r.2.length a with
  | some r => r.2.getD (a - r.1).toNat 0
  | none => 0

/-- The memory of the counterexample, given the region lengths `ls`. -/
def memOf (code : List (BitVec 8)) (rs : List (BitVec 64 × List (BitVec 8)))
    (ls : List (BitVec 64 × Nat)) : Memory :=
  Memory.ofFn
    (fun a => if inR pl0.base 66656 a then code.getD (a - pl0.base).toNat 0 else byteAt rs a)
    (fun a => if inR pl0.base 66656 a then some Perm.rx
      else if ls.any (fun l => inR l.1 l.2 a) then some Perm.rw else none)

def ps0 : PState := { n := false, z := true, c := false, v := true }

end AesGcmKdecDis
end

section
/-! # The counterexample state for `armv8_aes_gcm_decrypt`

The buffers of the decrypt-kernel counterexample (`AesGcmKdecDis`): nine zero blocks of input at
`2^63 - 128`, so that the input straddles address `2^63`; an output buffer holding the complement of
the expected plaintext; a 128-bit zero key. The C wrapper is entered with its own argument order
(`in, out, len, key, ivec, Xi`), a 112-byte stack frame (its 32 bytes and the kernel's 80), and the
capability word `0x1024` (bits 2, 5 and 12: AES, PMULL, UNROLL8_EOR3) at `0x121000`, where the
placement `pl0` puts `OPENSSL_armcap_P` with every GOT access relaxed. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8Dis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Fips197 Sp80038D AesGcmDebianNonvac AesGcmKdecDis

def capA : BitVec 64 := 0x121000#64
def cap : BitVec 32 := 0x1024#32

/-- The bytes the stores may change: the 112-byte frame, `ivec`, `Xi`, the first eight output
blocks. -/
def W2 (a : BitVec 64) : Prop :=
  (a - (spA - 112#64)).toNat < 112 ∨ (a - ivA).toNat < 16 ∨ (a - xiA).toNat < 16 ∨
    (a - outA).toNat < 128

instance : DecidablePred W2 := fun a => by unfold W2; infer_instance

def regs2 : List (BitVec 64 × List (BitVec 8)) :=
  [(inA, xB), (outA, oB 16), (keyA, ksB 16), (xiA, xiB), (htA, htB), (ivA, ivB),
    (spA - 112#64, List.replicate 112 0)] ++ dataRegs ++ [(capA, leBytes 4 cap)]

def lens2 : List (BitVec 64 × Nat) :=
  [(inA, 144), (outA, 144), (keyA, 244), (xiA, 16), (htA, 192), (ivA, 16), (spA - 112#64, 112),
    (0x120000#64, 48), (0x120100#64, 25), (0x120200#64, 128), (0x120300#64, 96), (capA, 4)]

def M0 : Memory := memOf Pg.code regs2 lens2

/-- `armv8_aes_gcm_decrypt(in, out, len, key, ivec, Xi)`. -/
def R0 (k : BitVec 5) : BitVec 64 :=
  if k = 0#5 then inA else if k = 1#5 then outA else if k = 2#5 then 144#64
  else if k = 3#5 then keyA else if k = 4#5 then ivA else if k = 5#5 then xiA
  else if k = 30#5 then lrA else 0#64

def G2 : BulkGhost × BitVec 32 := (gB 16, cap)

end AesGcmArmv8Dis
end

section
/-! # The counterexample state satisfies the precondition, and the contradiction at the end -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Fips197 Sp80038D AesGcmDebianNonvac

/-! ## Ranges -/

/-- The range `[a, a + n)` misses `[b, b + len)`. -/
def Disj (a : BitVec 64) (n : Nat) (b : BitVec 64) (len : Nat) : Prop :=
  len ≤ (a - b).toNat ∧ (a - b).toNat + n ≤ 2 ^ 64

instance (a : BitVec 64) (n : Nat) (b : BitVec 64) (len : Nat) : Decidable (Disj a n b len) := by
  unfold Disj; infer_instance

theorem inR_false {a b : BitVec 64} {n len : Nat} (h : Disj a n b len) {k : Nat} (hk : k < n) :
    inR b len (a + BitVec.ofNat 64 k) = false := by
  obtain ⟨h1, h2⟩ := h
  have e : (a + BitVec.ofNat 64 k - b).toNat = (a - b).toNat + k := by
    have : a + BitVec.ofNat 64 k - b = (a - b) + BitVec.ofNat 64 k := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold inR
  rw [decide_eq_false_iff_not, e]; omega

theorem inR_true (a : BitVec 64) {n k : Nat} (hk : k < n) (h : k < 2 ^ 64) :
    inR a n (a + BitVec.ofNat 64 k) = true := by
  unfold inR
  have : a + BitVec.ofNat 64 k - a = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [decide_eq_true_iff, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; exact hk

/-! ## Reading the memory -/

theorem byteAt_split (pre post : List (BitVec 64 × List (BitVec 8))) (a : BitVec 64)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < bs.length) (h64 : bs.length < 2 ^ 64)
    (hd : ∀ r ∈ pre, Disj a bs.length r.1 r.2.length) :
    byteAt (pre ++ (a, bs) :: post) (a + BitVec.ofNat 64 k) = bs[k] := by
  have hf : (pre ++ (a, bs) :: post).find? (fun r => inR r.1 r.2.length (a + BitVec.ofNat 64 k)) =
      some (a, bs) := by
    rw [List.find?_append, List.find?_eq_none.mpr (fun r hr => by rw [inR_false (hd r hr) hk]; simp),
      Option.none_or, List.find?_cons_of_pos]
    exact inR_true a hk (by omega)
  unfold byteAt
  rw [hf]
  have : a + BitVec.ofNat 64 k - a = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

theorem readBytes_getElem (m : Memory) : ∀ (n : Nat) (a : BitVec 64) (k : Nat)
    (h : k < (m.readBytes a n).length), (m.readBytes a n)[k] = m.read8 (a + BitVec.ofNat 64 k)
  | 0, _, _, h => by simp [Memory.readBytes] at h
  | n + 1, a, 0, _ => by simp [Memory.readBytes]
  | n + 1, a, k + 1, h => by
    simp only [Memory.readBytes, List.getElem_cons_succ]
    rw [readBytes_getElem m n (a + 1#64) k, BitVec.add_assoc,
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1]

/-- A region of the counterexample memory. -/
structure Good_region (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop where
  len : bs.length < 2 ^ 64
  bytes : ∀ k (hk : k < bs.length), m.read8 (a + BitVec.ofNat 64 k) = bs[k]
  perm : ∀ k < bs.length, m.perm (a + BitVec.ofNat 64 k) = some Perm.rw
  lazy : ∀ k < bs.length, m.isLazyFree (a + BitVec.ofNat 64 k) = false

theorem region_of (code : List (BitVec 8)) (rs pre post : List (BitVec 64 × List (BitVec 8)))
    (ls : List (BitVec 64 × Nat)) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (e : rs = pre ++ (a, bs) :: post) (hn : bs.length = n) (h64 : n < 2 ^ 64)
    (hmem : (a, n) ∈ ls) (hcode : Disj a n pl0.base 66656)
    (hd : ∀ r ∈ pre, Disj a n r.1 r.2.length) : Good_region (memOf code rs ls) a bs := by
  subst hn
  have hany : ∀ k < bs.length, ls.any (fun l => inR l.1 l.2 (a + BitVec.ofNat 64 k)) = true :=
    fun k hk => List.any_eq_true.mpr ⟨_, hmem, inR_true a hk (by omega)⟩
  refine ⟨h64, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · show (if inR pl0.base 66656 (a + BitVec.ofNat 64 k) then _ else byteAt rs _) = _
    rw [inR_false hcode hk, e]
    exact byteAt_split pre post a bs k hk h64 hd
  · unfold Memory.perm memOf Memory.ofFn
    simp only [inR_false hcode hk, hany k hk, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold Memory.isLazyFree memOf Memory.ofFn
    simp only [inR_false hcode hk, hany k hk, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem Good_region.readBytes {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (g : Good_region m a bs) : m.readBytes a bs.length = bs := by
  apply List.ext_getElem (readBytes_length _ _ _)
  intro k h1 h2
  rw [readBytes_getElem, g.bytes k h2]

/-! ## The separation-logic heap -/

theorem regionHeapRO_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ᵣ m.readBytes a n).holds (regionHeapRO a n m) := by
  intro n
  induction n with
  | zero =>
    intro a m _
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeapRO, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | succ n ih =>
    intro a m hn
    have key : ∀ y : BitVec 64, (y - a).toNat < n + 1 ↔ y = a ∨ (y - (a + 1#64)).toNat < n := by
      intro y
      have e : y - (a + 1#64) = (y - a) - 1#64 := by
        rw [BitVec.sub_sub]
      have h0 : y = a ↔ (y - a).toNat = 0 := by
        constructor
        · intro h; subst h; simp
        · intro h
          have h' : y - a = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
          have := congrArg (· + a) h'
          simpa [BitVec.sub_add_cancel] using this
      have hlt := (y - a).isLt
      rw [e, h0, BitVec.toNat_sub (y - a) 1#64, BitVec.toNat_ofNat]
      omega
    have hne : ∀ y : BitVec 64, y = a → ¬ (y - (a + 1#64)).toNat < n := by
      intro y h h'
      subst h
      have : y - (y + 1#64) = -1#64 := by
        rw [← BitVec.sub_sub, BitVec.sub_self, BitVec.zero_sub]
      rw [this] at h'
      have e2 : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      omega
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singletonRO a (m.read8 a),
      regionHeapRO (a + 1#64) n m, ?_, ?_, rfl, ih _ _ (by omega)⟩
    · refine Heap.Disjoint.of_phys_left rfl rfl (fun y => ?_) rfl
      by_cases h : y = a
      · right; left
        show (if (y - (a + 1#64)).toNat < n then _ else none) = none
        rw [if_neg (hne y h)]
      · left; show (if y = a then _ else none) = none; rw [if_neg h]
    · apply Heap.ext
      · funext y
        show (if (y - a).toNat < n + 1 then some (HeapCell.ro (m.read8 y)) else none) =
          (match (if y = a then some (HeapCell.ro (m.read8 a)) else none) with
            | some b => some b
            | none => if (y - (a + 1#64)).toNat < n then some (HeapCell.ro (m.read8 y)) else none)
        by_cases h : y = a
        · rw [if_pos h, if_pos ((key y).mpr (Or.inl h)), h]
        · rw [if_neg h]
          show _ = if (y - (a + 1#64)).toNat < n then _ else none
          exact ite_congr (propext ⟨fun hh => ((key y).mp hh).resolve_left h,
            fun hh => (key y).mpr (Or.inr hh)⟩) (fun _ => rfl) (fun _ => rfl)
      · rfl
      · rfl
      · rfl

structure Piece where
  P : SepProp
  a : BitVec 64
  n : Nat
  ro : Bool

def Piece.heap (m : Memory) (p : Piece) : Heap :=
  if p.ro then regionHeapRO p.a p.n m else regionHeap p.a p.n m

def Piece.Ok (m : Memory) (p : Piece) : Prop :=
  p.P.holds (p.heap m) ∧ (p.heap m).Matches m

theorem piece_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (g : Good_region m a bs) :
    Piece.Ok m ⟨a ↦ₛ bs, a, bs.length, false⟩ := by
  refine ⟨?_, ?_⟩
  · have := regionHeap_holds_bytes bs.length a m g.len
    rwa [g.readBytes] at this
  · refine ⟨fun x c h => ?_, ⟨0, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun x h => by cases h⟩
    change (regionHeap a bs.length m).phys x = some c at h
    rw [regionHeap_phys] at h
    split at h
    · rename_i hx
      cases h
      have e : x = a + BitVec.ofNat 64 (x - a).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      refine ⟨rfl, ?_, ?_⟩
      · rw [e]; exact g.perm _ hx
      · rw [e]; exact g.lazy _ hx
    · cases h

theorem piece_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (g : Good_region m a bs) :
    Piece.Ok m ⟨a ↦ᵣ bs, a, bs.length, true⟩ := by
  refine ⟨?_, ?_⟩
  · have := regionHeapRO_holds_bytes bs.length a m g.len
    rwa [g.readBytes] at this
  · refine ⟨fun x c h => ?_, ⟨0, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun x h => by cases h⟩
    change (if (x - a).toNat < bs.length then some (HeapCell.ro (m.read8 x)) else none) = some c at h
    split at h
    · rename_i hx
      cases h
      have e : x = a + BitVec.ofNat 64 (x - a).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      refine ⟨rfl, ?_, ?_⟩
      · rw [e, g.perm _ hx]; rfl
      · rw [e]; exact g.lazy _ hx
    · cases h

theorem piece_phys {m : Memory} {p : Piece} {x : BitVec 64} (h : (p.heap m).phys x ≠ none) :
    (x - p.a).toNat < p.n := by
  unfold Piece.heap at h
  split at h
  · change (if (x - p.a).toNat < p.n then _ else none) ≠ none at h
    by_contra hc; rw [if_neg hc] at h; exact h rfl
  · rw [regionHeap_phys] at h
    by_contra hc; rw [if_neg hc] at h; exact h rfl

theorem piece_ghost (m : Memory) (p : Piece) :
    (p.heap m).auth = (fun _ _ => none) ∧ (p.heap m).frag = (fun _ _ => none) ∧
      (p.heap m).mapped = (fun _ => false) := by
  unfold Piece.heap
  split <;> exact ⟨rfl, rfl, rfl⟩

def conj (L : List Piece) : SepProp := L.foldr (fun p Q => p.P ∗ Q) SepProp.emp

theorem all_sat (m : Memory) : ∀ (L : List Piece), (∀ p ∈ L, p.Ok m) →
    L.Pairwise (fun p q => Disj p.a p.n q.a q.n) →
    ∃ h : Heap, (conj L).holds h ∧ h.Matches m ∧
      (∀ x, h.phys x ≠ none → ∃ p ∈ L, (x - p.a).toNat < p.n) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact ⟨Heap.empty, rfl, Heap.Matches.empty m, fun x h => absurd rfl h⟩
  | cons p L ih =>
    intro hok hd
    rw [List.pairwise_cons] at hd
    obtain ⟨h2, hh, hm, hdom⟩ := ih (fun q hq => hok q (List.mem_cons_of_mem _ hq)) hd.2
    obtain ⟨hp, hpm⟩ := hok p (List.mem_cons_self ..)
    have hdis : (p.heap m).Disjoint h2 := by
      obtain ⟨g1, g2, g3⟩ := piece_ghost m p
      refine Heap.Disjoint.of_phys_left g1 g2 (fun x => ?_) g3
      by_cases h1 : (p.heap m).phys x = none
      · exact Or.inl h1
      · by_cases h3 : h2.phys x = none
        · exact Or.inr (Or.inl h3)
        · exfalso
          have hx := piece_phys h1
          obtain ⟨q, hq, hxq⟩ := hdom x h3
          have e : x = p.a + BitVec.ofNat 64 (x - p.a).toNat := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have := inR_false (hd.1 q hq) hx
          rw [← e] at this
          unfold inR at this
          rw [decide_eq_false_iff_not] at this
          exact this hxq
    refine ⟨(p.heap m).union h2,
      SepProp.holds_sepConj_iff.mpr ⟨_, _, hdis, rfl, hp, hh⟩, Heap.Matches.union hpm hm,
      fun x h => ?_⟩
    by_cases h1 : (p.heap m).phys x = none
    · have h3 : h2.phys x ≠ none := by
        intro h3
        apply h
        show (match (p.heap m).phys x with | some b => some b | none => h2.phys x) = none
        rw [h1]; exact h3
      obtain ⟨q, hq, hxq⟩ := hdom x h3
      exact ⟨q, List.mem_cons_of_mem _ hq, hxq⟩
    · exact ⟨p, List.mem_cons_self .., piece_phys h1⟩

end AesGcmKdecDis
end

section
/-! # From a safe run to the disproof -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Fips197 Sp80038D AesGcmDebianNonvac

/-! ## Lengths -/

theorem len_ks (kl : Nat) (hkl : kl = 16 ∨ kl = 24 ∨ kl = 32) : (ksB kl).length = 244 := by
  rcases hkl with rfl | rfl | rfl <;> decide +kernel

theorem ksOk (kl : Nat) (hkl : kl = 16 ∨ kl = 24 ∨ kl = 32) : KeySchedOk (keyB kl) (ksB kl) := by
  rcases hkl with rfl | rfl | rfl <;>
    exact ⟨by unfold KeyLenOk keyB; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem encrypt_len {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (p : List (BitVec 8)) :
    (encrypt key p).length = 16 := by
  obtain ⟨hk, hl, ht, _⟩ := h
  have hr : rounds key.length ≤ 14 := by rcases hk with h | h | h <;> simp [rounds, h]
  have he : (expandedKey key).length = 16 * (rounds key.length + 1) := by
    rw [← ht, List.length_take, hl]; omega
  unfold encrypt cipher
  simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, he]
  have : ∀ l : List (BitVec 8), (shiftRows l).length = 16 := fun l => by simp [shiftRows]
  rw [this]; omega

theorem len_y (kl : Nat) (hkl : kl = 16 ∨ kl = 24 ∨ kl = 32) : (yB kl).length = 144 := by
  have h := ksOk kl hkl
  have gen : ∀ (L : List (List (BitVec 8))) (acc : List (BitVec 8)) (c : BitVec 128),
      (∀ b ∈ L, b.length = 16) →
      (L.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
        (acc.1 ++ Fips197.xorBytes Xi (Fips197.encrypt (keyB kl) (bytesOfBlock acc.2)),
          inc32 acc.2)) (acc, c)).1.length = acc.length + 16 * L.length := by
    intro L
    induction L with
    | nil => intro acc c _; simp
    | cons b L ih =>
      intro acc c hb
      rw [List.foldl_cons, ih _ _ (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
      simp only [List.length_append, xorBytes, List.length_zipWith, encrypt_len h,
        hb b (List.mem_cons_self ..), List.length_cons]
      omega
  have hc : chunks16 xB = List.replicate 9 (List.replicate 16 0) := by decide +kernel
  unfold yB gctr
  rw [gen _ _ _ (by rw [hc]; intro b hb; rw [(List.mem_replicate.mp hb).2]; simp), hc]
  simp

/-! ## The data objects -/

theorem data_ro : opensslDebianAesGcmLib.data.map (·.readOnly) = [true, true, true, false] := by
  decide +kernel

theorem data_places : dataRegs.map (fun r => (r.1, r.2.length)) =
    [(0x120000#64, 48), (0x120100#64, 25), (0x120200#64, 128), (0x120300#64, 96)] := by
  decide +kernel

theorem dataInit_eq : ∃ a b c d : BitVec 64 × List (BitVec 8), dataRegs = [a, b, c, d] ∧
    opensslDebianAesGcmLib.dataInit pl0 =
      ((a.1 ↦ᵣ a.2) ∗ (b.1 ↦ᵣ b.2) ∗ (c.1 ↦ᵣ c.2) ∗ (d.1 ↦ₛ d.2)) := by
  have hro := data_ro
  obtain ⟨a, b, c, d, h⟩ : ∃ a b c d, opensslDebianAesGcmLib.data = [a, b, c, d] := by
    have hl := congrArg List.length hro
    rw [List.length_map] at hl
    generalize opensslDebianAesGcmLib.data = l at hl ⊢
    match l, hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rw [h] at hro
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hro
  obtain ⟨ha, hb, hc, hd⟩ := hro
  refine ⟨_, _, _, _, by unfold dataRegs; rw [h]; rfl, ?_⟩
  unfold PlacedLib.dataInit
  rw [h]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, if_true, Bool.false_eq_true, if_false,
    sepAll]

/-! ## Regions -/

theorem code_loaded_gen (p : Program) (hb : p.base = pl0.base) (hl : p.code.length = 66656)
    (rs : List (BitVec 64 × List (BitVec 8))) (ls : List (BitVec 64 × Nat)) :
    p.CodeLoaded (memOf p.code rs ls) := by
  unfold Program.CodeLoaded
  refine ⟨by rw [hb]; decide, by rw [hb]; rw [show pl0.base.toNat = 0x100000 from rfl]; omega,
    fun i hi => ?_⟩
  have hi' : i < 66656 := by omega
  rw [hb]
  have hin : inR pl0.base 66656 (pl0.base + BitVec.ofNat 64 i) = true := inR_true _ hi' (by omega)
  have e : pl0.base + BitVec.ofNat 64 i - pl0.base = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · unfold Memory.read8 memOf Memory.ofFn
    simp only [hin, ↓reduceIte, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · unfold Memory.perm memOf Memory.ofFn
    simp only [hin, ↓reduceIte]
    rfl
  · unfold Memory.isLazyFree memOf Memory.ofFn
    simp only [hin, ↓reduceIte]
    rfl

/-! ## Fetching along the run -/

theorem code_loaded_of {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hc : ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a) : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hc _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

theorem ext_lr : Pg.externAt? lrA = none := by
  unfold Pg
  rw [prog_externAt, findSome_none, findSome_none]
  · rfl
  · have h : ∀ x ∈ opensslDebianAesGcmText.symbols,
        (x.2 == (lrA - pl0.base).toNat) = false := by decide +kernel
    intro x hx
    simp only [h x hx, Bool.false_eq_true, ↓reduceIte]
  · have h : ∀ x ∈ (opensslDebianAesGcmText.externs.map fun e' =>
        (e', (pl0.ρ e' - pl0.base).toNat)), (x.2 == (lrA - pl0.base).toNat) = false := by
      decide +kernel
    intro x hx
    simp only [h x hx, Bool.false_eq_true, ↓reduceIte]

/-! ## The disproof -/

end AesGcmKdecDis
end

section
/-! # One step lemma for each addressing shape of the loads and stores on the path -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

section
variable {p : Program} {W : BitVec 64 → Prop} {m0 : Memory} {lr : BitVec 64} {s0 : State}
  {pc pc' : BitVec 64} {r r' : BitVec 5 → BitVec 64} {sp sp' : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128}

theorem via {i : Instr} {t : State} (hf : p.fetchMem m pc = some i) (hg : Good i)
    (hok : Ok i (mkS s0 pc r sp ps m v)) (he : eff i (mkS s0 pc r sp ps m v) = t)
    (hI : Inv W m0 m) (k : Safe p W m0 lr t) : Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  refine safe_step hI hf ?_
  unfold Program.evalInst
  rw [(hg _ _ hok).1, he]; exact k

theorem al_sp (h : (sp &&& 0b1111#64) = 0#64) (off : BitVec 64) :
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.Offset .sp off) = true ∧
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.PreIndex .sp off) = true ∧
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.PostIndex .sp off) = true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [checkAddrSPAligned, checkRegSPAligned, State.spAligned, mkS, h, AddrMode.baseReg]

theorem al_gpr (n : BitVec 5) (off : BitVec 64) :
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.Offset (.gpr n) off) = true ∧
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.PostIndex (.gpr n) off) = true := by
  refine ⟨?_, ?_⟩ <;> simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]

theorem ldr_off {sz : SimdMemSize} {vt n : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldrSimd sz vt (.Offset (.gpr n) off))) (hn : n ≠ 31#5)
    (hr : m.canRead (r n + off) sz.bytes = true) (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset (.gpr n) off)).1 = r n + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_ldr _ _ _) ⟨(al_gpr n off).1, by rw [e]; exact hr⟩ (t := mkS s0 (pc + 4#64) r sp ps m
    (eff (.ldrSimd sz vt (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk]; rfl

theorem ldr_post {sz : SimdMemSize} {vt n : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldrSimd sz vt (.PostIndex (.gpr n) off))) (hn : n ≠ 31#5)
    (hr : m.canRead (r n) sz.bytes = true) (hpc : pc + 4#64 = pc')
    (hr' : ∀ j, upd r n (r n + off) j = r' j) (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r' sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.PostIndex (.gpr n) off)).1 = r n := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  obtain rfl := funext hr'
  refine via hf (good_ldr _ _ _) ⟨(al_gpr n off).2, by rw [e]; exact hr⟩ (t := mkS s0 (pc + 4#64)
    (upd r n (r n + off)) sp ps m
    (eff (.ldrSimd sz vt (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS, State.writeReg64, State.writeReg, hn]
  rfl

theorem ldp_off {a b n : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldpSimd .Q128 a b (.Offset (.gpr n) off))) (hn : n ≠ 31#5)
    (h1 : m.canRead (r n + off) 16 = true) (h2 : m.canRead (r n + off + 16#64) 16 = true)
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset (.gpr n) off)).1 = r n + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_ldp _ _ _ _) ⟨(al_gpr n off).1, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r sp ps m
    (eff (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk]; rfl

theorem ldp_sp {a b : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldpSimd .D64 a b (.Offset .sp off)))
    (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canRead (sp + off) 8 = true) (h2 : m.canRead (sp + off + 8#64) 8 = true)
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset .sp off)).1 = sp + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS]
  subst hpc
  refine via hf (good_ldp _ _ _ _) ⟨(al_sp hal off).1, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r sp ps m
    (eff (.ldpSimd .D64 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk]; rfl

theorem ldp_sp_post {a b : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldpSimd .D64 a b (.PostIndex .sp off)))
    (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canRead sp 8 = true) (h2 : m.canRead (sp + 8#64) 8 = true)
    (hpc : pc + 4#64 = pc') (hsp : sp + off = sp') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp' ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.PostIndex .sp off)).1 = sp := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS]
  subst hpc hsp
  refine via hf (good_ldp _ _ _ _) ⟨(al_sp hal off).2.2, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r (sp + off) ps m
    (eff (.ldpSimd .D64 a b (.PostIndex .sp off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS, State.writeReg64, State.writeReg]
  rfl

theorem str_off {vt n : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.strSimd .Q128 vt (.Offset (.gpr n) off))) (hn : n ≠ 31#5)
    (hw : m.canWrite (r n + off) 16 = true) (hW : ∀ k < 16, W (r n + off + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset (.gpr n) off)).1 = r n + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_str _ _ _) ⟨(al_gpr n off).1, by rw [e]; exact hw⟩
    (t := mkS s0 (pc + 4#64) r sp ps (m.write128 (r n + off) (v vt)) v) ?_ hI
    (k _ _ (hI.w128 _ _ hW))
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS, hn]; rfl

theorem stp_sp {a b : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.stpSimd .D64 a b (.Offset .sp off)))
    (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite (sp + off) 8 = true) (h2 : m.canWrite (sp + off + 8#64) 8 = true)
    (W1 : ∀ k < 8, W (sp + off + BitVec.ofNat 64 k))
    (W2 : ∀ k < 8, W (sp + off + 8#64 + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset .sp off)).1 = sp + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS]
  subst hpc
  refine via hf (good_stp _ _ _ _) ⟨(al_sp hal off).1, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r sp ps
      ((m.write64 (sp + off) ((v a).truncate 64)).write64 (sp + off + 8#64) ((v b).truncate 64)) v)
    ?_ hI (k _ _ ((hI.w64 _ _ W1).w64 _ _ W2))
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS]; rfl

theorem stp_sp_pre {a b : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.stpSimd .D64 a b (.PreIndex .sp off)))
    (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite (sp + off) 8 = true) (h2 : m.canWrite (sp + off + 8#64) 8 = true)
    (W1 : ∀ k < 8, W (sp + off + BitVec.ofNat 64 k))
    (W2 : ∀ k < 8, W (sp + off + 8#64 + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hsp : sp + off = sp') (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp' ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.PreIndex .sp off)).1 = sp + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS]
  subst hpc hsp
  refine via hf (good_stp _ _ _ _) ⟨(al_sp hal off).2.1, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r (sp + off) ps
      ((m.write64 (sp + off) ((v a).truncate 64)).write64 (sp + off + 8#64) ((v b).truncate 64)) v)
    ?_ hI (k _ _ ((hI.w64 _ _ W1).w64 _ _ W2))
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS, State.writeReg64, State.writeReg]
  rfl

theorem ld1 {sz : BitVec 2} {rm vt n : BitVec 5}
    (hf : p.fetchMem m pc = some (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt))
    (hn : n ≠ 31#5) (hr : m.canRead (r n) 16 = true) (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (mkS s0 pc r sp ps m v).readReg64 (.gpr n) = r n := by
    simp [State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_multi _ _ _ _ _ _ _ _)
    ⟨by simp [checkRegSPAligned], by rw [e]; exact hr⟩
    (t := mkS s0 (pc + 4#64) r sp ps m
    (eff (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt) (mkS s0 pc r sp ps m v)).vregs.regs)
    ?_ hI (k _)
  simp [eff, simdLoadRegs]; rfl

theorem st1 {sz : BitVec 2} {rm vt n : BitVec 5}
    (hf : p.fetchMem m pc = some (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt))
    (hn : n ≠ 31#5) (hw : m.canWrite (r n) 16 = true) (hW : ∀ k < 16, W (r n + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (mkS s0 pc r sp ps m v).readReg64 (.gpr n) = r n := by
    simp [State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_multi _ _ _ _ _ _ _ _)
    ⟨by simp [checkRegSPAligned], by rw [e]; exact hw⟩
    (t := mkS s0 (pc + 4#64) r sp ps (m.write128 (r n) (v vt)) v) ?_ hI
    (k _ _ (hI.w128 _ _ hW))
  simp [eff, simdStoreRegs, e]; rfl

theorem st1_post {sz : BitVec 2} {vt n : BitVec 5}
    (hf : p.fetchMem m pc = some (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 vt))
    (hn : n ≠ 31#5) (hw : m.canWrite (r n) 16 = true) (hW : ∀ k < 16, W (r n + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hr' : ∀ j, upd r n (r n + 16#64) j = r' j) (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r' sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (mkS s0 pc r sp ps m v).readReg64 (.gpr n) = r n := by
    simp [State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  obtain rfl := funext hr'
  refine via hf (good_multi _ _ _ _ _ _ _ _)
    ⟨by simp [checkRegSPAligned], by rw [e]; exact hw⟩
    (t := mkS s0 (pc + 4#64) (upd r n (r n + 16#64)) sp ps (m.write128 (r n) (v vt)) v) ?_ hI
    (k _ _ (hI.w128 _ _ hW))
  simp [eff, simdStoreRegs, e, State.writeReg64, State.writeReg, SimdMemSize.ofQ,
    SimdMemSize.bytes, hn]
  rfl

end

end AesGcmKdecDis
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8

open Arm64 Arm64.Obj

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_b_class (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide),
    beq_false_of_mask hK (C := 0x11000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x12000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x12800000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x13000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x13800000#32) (M := 0x7f800000#32) (by decide), hK]
  cases h : w.getLsbD 31 <;> simp [h]

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem lo_bits2 (D : BitVec 64) (h : D.toNat % 4 = 0) : ∀ i, i < 2 → D.getLsbD i = false := by
  intro i hi
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize D.toNat = n at h ⊢
  interval_cases i <;> simp <;> omega


/-- A relocated `BL` (template `0x94000000`) calls its target. -/
theorem decode_branchWord_bl {P T : BitVec 64} (hr : BranchInRange P T) :
    decode (branchWord 0x94000000#32 P T) = some (.bl (T - P)) := by
  have hm : ((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32))
      &&& 0x7c000000#32 = 0x14000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp
  have h31 : ((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32)).getLsbD 31
      = true := by simp
  have hoff : ((((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32)).extractLsb' 0 26).signExtend 64)
      <<< 2 = T - P := by
    have hlo := lo_bits2 _ hr.1
    have hhi := hi_bits27 _ hr.2.1 hr.2.2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm | rfl
  rw [branchWord, decode_b_class _ hm, h31, if_pos rfl, hoff]

/-! ## Decoding by masks -/

theorem gd_decode_adr_class (w : BitVec 32) (hK : w &&& 0x1f000000#32 = 0x10000000#32) :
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

theorem gd_decode_addimm_class (w : BitVec 32) (hK : w &&& 0x1f800000#32 = 0x11000000#32) :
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

/-- The word `ldr x2, [x2]`. -/
def GLdr (A : BitVec 32) (n : BitVec 5) : Prop :=
  A = 0xf9400042#32 ∧ n = 2#5

/-- The word `adrp x2` with its immediate cleared. -/
def GAdrp (W : BitVec 32) (n : BitVec 5) : Prop :=
  W = 0x90000002#32 ∧ n = 2#5

theorem gd_decode_ldr (w A : BitVec 32) (n : BitVec 5) (hA : GLdr A n)
    (hK : w &&& 0xffc003ff#32 = A) :
    decode w = some (.ldr .W64 .X64 false (.gpr n)
      (.Offset (.gpr n) (((w.extractLsb' 10 12).zeroExtend 64) <<< 3))) := by
  obtain ⟨rfl, hn⟩ := hA
  · rw [decode]
    simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
      beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
    have hb := fun i => (show (w.getLsbD i && (0xffc003ff#32 : BitVec 32).getLsbD i) = _ by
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
    have e0 : BitVec.extractLsb' 0 5 w = n := by
      subst hn
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := hb (0 + i)
      simp only [BitVec.getLsbD_extractLsb'] at this ⊢
      interval_cases i <;> simp_all
    have e5 : BitVec.extractLsb' 5 5 w = n := by
      subst hn
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := hb (5 + i)
      simp only [BitVec.getLsbD_extractLsb'] at this ⊢
      interval_cases i <;> simp_all
    rw [if_pos hc, e30, e22, e0, e5]
    subst hn
    rfl

/-! ## Page arithmetic -/

theorem gd_hi_bits32 (D : BitVec 64) (h1 : -(2^32:Int) ≤ D.toInt) (h2 : D.toInt < 2^32) :
    ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem gd_hi_bits20 (D : BitVec 64) (h1 : -(2^20:Int) ≤ D.toInt) (h2 : D.toInt < 2^20) :
    ∀ i, 20 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 20 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem gd_pageOf_eq (x : BitVec 64) : pageOf x = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pageOf, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem gd_pageOf_toNat (x : BitVec 64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  rw [gd_pageOf_eq]; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

theorem gd_lo_bits (a b : BitVec 64) : ∀ i, i < 12 → (pageOf a - pageOf b).getLsbD i = false := by
  intro i hi
  have h : (pageOf a - pageOf b).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub, gd_pageOf_toNat, gd_pageOf_toNat]
    have := a.isLt; have := b.isLt; omega
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize (pageOf a - pageOf b).toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

/-! ## `ADRP xN` -/

theorem gd_adrpW_mask {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) (D : BitVec 64) :
    adrpWordOff W D &&& 0x1f000000#32 = 0x10000000#32 := by
  obtain ⟨rfl, -⟩ := hW
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp

theorem gd_adrpW_31 {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) (D : BitVec 64) :
    (adrpWordOff W D).getLsbD 31 = true := by
  obtain ⟨rfl, -⟩ := hW; simp [adrpWordOff]

theorem gd_adrpW_rd {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) (D : BitVec 64) :
    (adrpWordOff W D).extractLsb' 0 5 = n := by
  obtain ⟨rfl, rfl⟩ := hW
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp

theorem gd_adrpW_off {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) (D : BitVec 64)
    (hlo : ∀ i, i < 12 → D.getLsbD i = false)
    (hhi : ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32) :
    ((adrpWordOff W D).extractLsb' 5 19 ++ (adrpWordOff W D).extractLsb' 29 2).signExtend 64 <<< 12
      = D := by
  obtain ⟨rfl, -⟩ := hW
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getMsbD]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm

theorem gd_decode_adrp {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) {P T : BitVec 64}
    (hr : AdrpInRange P T) :
    decode (adrpWord W P T) = some (.adr true (.gpr n) (pageOf T - pageOf P)) := by
  rw [adrpWord, gd_decode_adr_class _ (gd_adrpW_mask hW _), gd_adrpW_31 hW, gd_adrpW_rd hW,
    gd_adrpW_off hW _ (gd_lo_bits T P) (gd_hi_bits32 _ hr.1 hr.2)]
  obtain ⟨-, rfl⟩ := hW; rfl

/-! ## `LDR xN, [xN, :lo12:]` -/

theorem gd_lo12W_mask {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) (T : BitVec 64) :
    lo12Word 3 A T &&& 0xffc003ff#32 = A := by
  obtain ⟨rfl, -⟩ := hA
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp

theorem gd_lo12_imm (A : BitVec 32) (T : BitVec 64) (hal : T &&& 7#64 = 0#64) :
    ((lo12Word 3 A T).extractLsb' 10 12).zeroExtend 64 <<< 3 = T &&& 0xfff#64 := by
  have hb : ∀ i, i < 3 → T.getLsbD i = false := by
    intro i hi
    have := congrArg (fun x => x.getLsbD i) hal
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
    interval_cases i <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;> exact hb _ (by omega)

theorem gd_decode_ldr_lo12 {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) (T : BitVec 64)
    (hal : Lo12Aligned 3 T) :
    decode (lo12Word 3 A T) =
      some (.ldr .W64 .X64 false (.gpr n) (.Offset (.gpr n) (T &&& 0xfff#64))) := by
  rw [gd_decode_ldr _ A n hA (gd_lo12W_mask hA T), gd_lo12_imm A T hal]

/-! ## `ADD xN, xN, :lo12:` (the relaxed `LDR`) -/

theorem gd_ldrToAdd {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) :
    ldrToAddWord A = 0x91000042#32 ∧ n = 2#5 := by
  obtain ⟨rfl, rfl⟩ := hA
  exact ⟨by decide, rfl⟩

theorem gd_decode_add {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) (T : BitVec 64) :
    decode (lo12Word 0 (ldrToAddWord A) T) =
      some (.addSubImm .W64 .ADD (.gpr n) (.gpr n) (T.extractLsb' 0 12) false) := by
  obtain ⟨hB, rfl⟩ := gd_ldrToAdd hA
  rw [hB]
  have hm : lo12Word 0 (ldrToAddWord A) T &&& 0x1f800000#32 = 0x11000000#32 := by
    rw [hB]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [hB] at hm
  rw [gd_decode_addimm_class _ hm]
  have b31 : (lo12Word 0 (ldrToAddWord A) T).getLsbD 31 = true := by rw [hB]; simp [lo12Word]
  have b30 : (lo12Word 0 (ldrToAddWord A) T).getLsbD 30 = false := by rw [hB]; simp [lo12Word]
  have b29 : (lo12Word 0 (ldrToAddWord A) T).getLsbD 29 = false := by rw [hB]; simp [lo12Word]
  have b22 : (lo12Word 0 (ldrToAddWord A) T).getLsbD 22 = false := by rw [hB]; simp [lo12Word]
  rw [hB] at b31 b30 b29 b22
  rw [b31, b30, b29, b22]
  have imm : (lo12Word 0 (ldrToAddWord A) T).extractLsb' 10 12 = T.extractLsb' 0 12 := by
    rw [hB]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    interval_cases i <;> simp
  rw [hB] at imm
  rw [imm]
  have r0 : (lo12Word 0 0x91000042#32 T).extractLsb' 0 5 = 2#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 0 0x91000042#32 T).extractLsb' 5 5 = 2#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [r0, r5]; rfl

/-! ## `ADR xN` (the relaxed `LDR` after a `NOP`) -/

theorem gd_adrTmpl {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) :
    adrTemplate A = 0x10000002#32 ∧ n = 2#5 := by
  obtain ⟨rfl, rfl⟩ := hA
  exact ⟨by decide, rfl⟩

theorem gd_decode_adr {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) {P T : BitVec 64}
    (hr : AdrInRange P T) :
    decode (adrWord (adrTemplate A) P T) = some (.adr false (.gpr n) (T - P)) := by
  have hhi := gd_hi_bits20 _ hr.1 hr.2
  rw [adrWord]
  generalize T - P = D at hhi
  obtain ⟨hB, rfl⟩ := gd_adrTmpl hA
  rw [hB]
  have hm : adrWordOff (adrTemplate A) D &&& 0x1f000000#32 = 0x10000000#32 := by
    rw [hB]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [hB] at hm
  rw [gd_decode_adr_class _ hm]
  have b31 : (adrWordOff (adrTemplate A) D).getLsbD 31 = false := by rw [hB]; simp [adrWordOff]
  rw [hB] at b31
  rw [b31, if_neg (by decide)]
  have hoff : ((adrWordOff (adrTemplate A) D).extractLsb' 5 19 ++
      (adrWordOff (adrTemplate A) D).extractLsb' 29 2).signExtend 64 = D := by
    rw [hB]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | rfl | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [hB] at hoff
  rw [hoff]
  have r0 : (adrWordOff 0x10000002#32 D).extractLsb' 0 5 = 2#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [r0]; rfl

theorem gd_decode_nop : decode nopWord = some .nop := by decide

end AesGcmArmv8
end

section
/-! # Fetch at the relocated words of `armv8_aes_gcm_decrypt`, and two instruction steps

Copied from q489's proof of M15 (`Solutions/AesGcmDebianArmv8/Code.lean`, `Steps.lean`,
`Main.lean`), on `AesGcmKdecDis`'s program library instead of the framework's `Program` module,
so that the disproof imports no published theorem. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8Dis

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw AesGcmKdecDis AesGcmArmv8

/-! ## Calls -/

/-- The `BL sym` at offset `off` (a `call26` relocation to the block symbol `sym` at offset
`tgt`). -/
theorem fetch_bl {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl)
    {X : String → Option (State → State)} {m : Memory} (hCL : (P pl X).CodeLoaded m)
    {off tgt : Nat} (sym : String)
    (hal : off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = some { off := off, kind := .call26, sym := sym })
    (hw : opensslDebianAesGcmText.wordAt off = 0x94000000#32)
    (hlk : lookup sym opensslDebianAesGcmText.symbols = some tgt)
    (hb2b : opensslDebianAesGcmText.b2bNext? { off := off, kind := .call26, sym := sym } = none)
    (hrel1 : opensslDebianAesGcmText.relaxableAt off = false)
    (hrel2 : opensslDebianAesGcmText.relaxableAt (off - 4) = false) :
    (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.base + BitVec.ofNat 64 tgt - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_word hP hCL hal.1 hal.2]
  have htg : opensslDebianAesGcmText.target pl { off := off, kind := .call26, sym := sym } =
      pl.base + BitVec.ofNat 64 tgt := by
    rw [CodeBlock.target, CodeBlock.resolve]; simp only [hlk]
    simp [addSignedAddr]
  have hT : opensslDebianAesGcmText.relocTarget pl off { off := off, kind := .call26, sym := sym } =
      pl.base + BitVec.ofNat 64 tgt := by
    rw [CodeBlock.relocTarget, hb2b]
    split <;> simp_all
  have hpl : opensslDebianAesGcmText.Placeable pl := textPlaceable hP
  have hmem : ({ off := off, kind := .call26, sym := sym } : RelocEntry) ∈
      opensslDebianAesGcmText.relocs := List.mem_of_find?_eq_some hr
  have hrange : BranchInRange (pl.base + BitVec.ofNat 64 off) (pl.base + BitVec.ofNat 64 tgt) := by
    have h := (hpl.relocs_ok _ hmem).2.2
    rw [hT] at h
    exact h
  have hpw : opensslDebianAesGcmText.patchedWord pl off =
      branchWord 0x94000000#32 (pl.base + BitVec.ofNat 64 off) (pl.base + BitVec.ofNat 64 tgt) := by
    have hr1 : opensslDebianAesGcmText.relaxedAt pl off = false := by
      simp [CodeBlock.relaxedAt, hrel1]
    have hr2 : (decide (4 ≤ off) && opensslDebianAesGcmText.relaxedAt pl (off - 4)) = false := by
      simp [CodeBlock.relaxedAt, hrel2]
    have hu : opensslDebianAesGcmText.undefWeakBranch pl
        { off := off, kind := .call26, sym := sym } = false := by
      simp [CodeBlock.undefWeakBranch, text_weak]
    rw [CodeBlock.patchedWord]
    simp only [hr, hr1, hr2, hw, hu, hT, Bool.false_eq_true, if_false]
    simp [RelocKind.isGotOrTlsIe, patchRelocWord]
  rw [hpw, decode_branchWord_bl hrange]

/-! ## The GOT load of `OPENSSL_armcap_P` -/

abbrev cSym : String := "OPENSSL_armcap_P"

theorem c_lookup : lookup cSym opensslDebianAesGcmText.symbols = none := by decide +kernel

/-- The facts about a GOT load of `OPENSSL_armcap_P` into `x2` at text offset `o`. -/
structure Site (o : Nat) : Prop where
  al : o % 4 = 0 ∧ o + 4 + 4 ≤ 66656 ∧ 4 ≤ o
  r1 : opensslDebianAesGcmText.relocAt? o = some { off := o, kind := .adrGotPage, sym := cSym }
  r2 : opensslDebianAesGcmText.relocAt? (o + 4) =
    some { off := o + 4, kind := .ld64GotLo12Nc, sym := cSym }
  r0 : opensslDebianAesGcmText.relocAt? (o - 4) = none
  w1 : opensslDebianAesGcmText.wordAt o = 0x90000002#32
  w2 : opensslDebianAesGcmText.wordAt (o + 4) = 0xf9400042#32
  mem : o ∈ armcapSites

theorem c_target (pl : Placement) (o : Nat) (k : RelocKind) :
    opensslDebianAesGcmText.target pl { off := o, kind := k, sym := cSym } = pl.ρ cSym := by
  simp [CodeBlock.target, CodeBlock.resolve, c_lookup, addSignedAddr]

theorem c_relocTarget (pl : Placement) (o : Nat) (k : RelocKind)
    (hk : (k == .call26 || k == .jump26) = false) :
    opensslDebianAesGcmText.relocTarget pl o { off := o, kind := k, sym := cSym } = pl.ρ cSym := by
  have hb : opensslDebianAesGcmText.b2bNext? { off := o, kind := k, sym := cSym } = none := by
    simp [CodeBlock.b2bNext?, hk]
  simp only [CodeBlock.relocTarget, hb, ite_self, c_target]

theorem site_gotPair {o : Nat} (s : Site o) : opensslDebianAesGcmText.gotPairAt o = true := by
  unfold CodeBlock.gotPairAt
  rw [s.r1, s.r2]
  simp only [s.w1, s.w2]
  decide

theorem site_pw1 (pl : Placement) {o : Nat} (s : Site o) :
    opensslDebianAesGcmText.patchedWord pl o =
      if pl.relax o then nopWord
      else adrpWord 0x90000002#32 (pl.base + BitVec.ofNat 64 o) (pl.ρ cSym) := by
  have h1 : opensslDebianAesGcmText.relaxableAt o = false := by
    unfold CodeBlock.relaxableAt; rw [s.r1, s.r2]; simp
  have h2 : opensslDebianAesGcmText.relaxableAt (o - 4) = false := by
    unfold CodeBlock.relaxableAt; rw [s.r0]
  have g0 : opensslDebianAesGcmText.gotPairAt (o - 4) = false := by
    unfold CodeBlock.gotPairAt; rw [s.r0]
  have g1 := site_gotPair s
  have ht := c_relocTarget pl o .adrGotPage rfl
  cases h : pl.relax o <;>
    simp [CodeBlock.patchedWord, CodeBlock.relaxedAt, h, s.r1, s.w1, h1, h2, g0, g1, ht,
      CodeBlock.undefWeakBranch, patchRelocWord, RelocKind.isGotOrTlsIe,
      CodeBlock.patchGotOrTlsIeRelaxed]

theorem site_pw2 (pl : Placement) {o : Nat} (s : Site o) :
    opensslDebianAesGcmText.patchedWord pl (o + 4) =
      if pl.relax o then
        adrWord (adrTemplate 0xf9400042#32) (pl.base + BitVec.ofNat 64 (o + 4)) (pl.ρ cSym)
      else if pl.relax (o + 4) then lo12Word 0 (ldrToAddWord 0xf9400042#32) (pl.ρ cSym)
      else lo12Word 3 0xf9400042#32 (pl.ρ cSym) := by
  have h1 : opensslDebianAesGcmText.relaxableAt o = false := by
    unfold CodeBlock.relaxableAt; rw [s.r1, s.r2]; simp
  have h2 : opensslDebianAesGcmText.relaxableAt (o + 4) = false := by
    unfold CodeBlock.relaxableAt; rw [s.r2]
    cases opensslDebianAesGcmText.relocAt? (o + 4 + 4) <;> rfl
  have g1 := site_gotPair s
  have ht := c_relocTarget pl (o + 4) .ld64GotLo12Nc rfl
  have e4 : o + 4 - 4 = o := by omega
  cases h : pl.relax o <;> cases h' : pl.relax (o + 4) <;>
    simp [CodeBlock.patchedWord, CodeBlock.relaxedAt, h, h', s.r2, s.w2, h1, h2, g1, ht, e4,
      CodeBlock.undefWeakBranch, c_target, patchRelocWord, RelocKind.isGotOrTlsIe,
      CodeBlock.patchGotOrTlsIeRelaxed]

section ranges
variable {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) {o : Nat} (s : Site o)
include hP s

theorem site_range_adrp (hrel : pl.relax o = false) :
    AdrpInRange (pl.base + BitVec.ofNat 64 o) (pl.ρ cSym) := by
  have hmem := List.mem_of_find?_eq_some s.r1
  have h := ((textPlaceable hP).relocs_ok _ hmem).2.2
  rw [c_relocTarget pl o .adrGotPage rfl] at h
  simpa [CodeBlock.relocInRange, hrel] using h

theorem site_range_adr (hrel : pl.relax o = true) :
    AdrInRange (pl.base + BitVec.ofNat 64 (o + 4)) (pl.ρ cSym) := by
  have hmem := List.mem_of_find?_eq_some s.r2
  have hg := site_gotPair s
  have h := ((textPlaceable hP).relocs_ok _ hmem).2.2
  rw [c_relocTarget pl (o + 4) .ld64GotLo12Nc rfl] at h
  have e4 : o + 4 - 4 = o := by omega
  simpa [CodeBlock.relocInRange, hrel, hg, e4, s.al.2.2] using h

theorem site_range_lo12 (h1 : pl.relax o = false) (h2 : pl.relax (o + 4) = false) :
    Lo12Aligned 3 (pl.ρ cSym) := by
  have hmem := List.mem_of_find?_eq_some s.r2
  have h := ((textPlaceable hP).relocs_ok _ hmem).2.2
  rw [c_relocTarget pl (o + 4) .ld64GotLo12Nc rfl] at h
  have e4 : o + 4 - 4 = o := by omega
  simpa [CodeBlock.relocInRange, h1, h2, e4] using h

end ranges

/-- The two fetched instructions at a site, in each of the linker's three shapes. -/
theorem site_fetch {pl : Placement} {X : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl X).CodeLoaded m)
    {o : Nat} (s : Site o) :
    (pl.relax o = true →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 o) = some .nop ∧
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 (o + 4)) =
        some (.adr false (.gpr 2#5) (pl.ρ cSym - (pl.base + BitVec.ofNat 64 (o + 4))))) ∧
    (pl.relax o = false →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 o) =
        some (.adr true (.gpr 2#5) (pageOf (pl.ρ cSym) - pageOf (pl.base + BitVec.ofNat 64 o)))) ∧
    (pl.relax o = false → pl.relax (o + 4) = true →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 (o + 4)) =
        some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) ((pl.ρ cSym).extractLsb' 0 12) false)) ∧
    (pl.relax o = false → pl.relax (o + 4) = false →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 (o + 4)) =
        some (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 2#5) (pl.ρ cSym &&& 0xfff#64)))) := by
  have hW : GAdrp 0x90000002#32 2#5 := ⟨rfl, rfl⟩
  have hA : GLdr 0xf9400042#32 2#5 := ⟨rfl, rfl⟩
  have hf1 := fetch_word hP hCL (off := o) s.al.1 (by have := s.al.2.1; omega)
  have hf2 := fetch_word hP hCL (off := o + 4) (by have := s.al.1; omega) s.al.2.1
  rw [site_pw1 pl s] at hf1
  rw [site_pw2 pl s] at hf2
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · simp only [h1, if_true] at hf1 hf2
    rw [gd_decode_nop] at hf1
    rw [gd_decode_adr hA (site_range_adr hP s h1)] at hf2
    exact ⟨hf1, hf2⟩
  · simp only [h1, Bool.false_eq_true, if_false] at hf1
    rw [hf1, gd_decode_adrp hW (site_range_adrp hP s h1)]
  · simp only [h1, h2, Bool.false_eq_true, if_false, if_true] at hf2
    rw [hf2, gd_decode_add hA]
  · simp only [h1, h2, Bool.false_eq_true, if_false] at hf2
    rw [hf2, gd_decode_ldr_lo12 hA _ (site_range_lo12 hP s h1 h2)]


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

theorem ex_tbz_set {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) (h : (r t).getLsbD 12 = true) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) 12 off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc, State.readReg, ht, h]

end AesGcmArmv8Dis
end

section
/-! # The two code slices of the run: the whole 128-bit decrypt kernel (text offset 35808, 975
words) and `armv8_aes_gcm_decrypt` up to its second dispatch (64812, 38 words, unpatched). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8Dis

open Arm64 Arm64.Obj AesGcmDebian AesGcmKdecDis

def wK : List (BitVec 32) := [0xd503245f#32, 0xb40079c1#32, 0x6dbb27e8#32, 0xd343fc29#32, 0xaa0403f0#32, 0xaa0503e8#32, 0x6d012fea#32, 0x6d0237ec#32, 0x6d033fee#32, 0xd2f84005#32, 0xa9047fe5#32, 0x910103ea#32, 0xaa0903e5#32, 0x4c407200#32, 0xad406d1a#32, 0xd10004a5#32, 0xd2c0002f#32, 0x4f00e41f#32, 0x4e181dff#32, 0x4c407073#32, 0x6e134273#32, 0x4e200a73#32, 0x6e20081e#32, 0x4e284b40#32, 0x4e286800#32, 0x4ebf87de#32, 0x6e200bc1#32, 0x4ebf87de#32, 0x9279e0a5#32, 0x6e200bc2#32, 0x4ebf87de#32, 0x4e284b41#32, 0x4e286821#32, 0x6e200bc3#32, 0x4ebf87de#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b61#32, 0x4e286821#32, 0x6e200bc4#32, 0x4ebf87de#32, 0x6e200bc5#32, 0x4ebf87de#32, 0x4e284b42#32, 0x4e286842#32, 0x6e200bc6#32, 0x4ebf87de#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b44#32, 0x4e286884#32, 0x6e200bc7#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b47#32, 0x4e2868e7#32, 0xad41691c#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b42#32, 0x4e286842#32, 0xad42711b#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b62#32, 0x4e286842#32, 0xad436d1a#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b65#32, 0x4e2868a5#32, 0xad44691c#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b60#32, 0x4e286800#32, 0x8b0000a5#32, 0x4ebf87de#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b40#32, 0x4e284b41#32, 0x4e284b46#32, 0x3dc0291b#32, 0x4e284b44#32, 0x4e284b43#32, 0x4e284b42#32, 0x4e284b45#32, 0x4e284b47#32, 0x8b410c04#32, 0xeb05001f#32, 0x5400462a#32, 0xacc12408#32, 0xce006d00#32, 0xce016d21#32, 0xac810440#32, 0x6e200bc0#32, 0x4ebf87de#32, 0xacc12c0a#32, 0xacc1340c#32, 0x6e200bc1#32, 0x4ebf87de#32, 0xacc13c0e#32, 0xce036d63#32, 0xce026d42#32, 0xac810c42#32, 0x6e200bc2#32, 0x4ebf87de#32, 0xce066dc6#32, 0x6e200bc3#32, 0x4ebf87de#32, 0xce046d84#32, 0xce056da5#32, 0xac811444#32, 0xce076de7#32, 0xac811c46#32, 0x6e200bc4#32, 0xeb05001f#32, 0x4ebf87de#32, 0x5400236a#32, 0x3dc02c77#32, 0x6e1742f7#32, 0x3dc03479#32, 0x6e194339#32, 0x4e200929#32, 0x4e200908#32, 0x6e134273#32, 0x4e2009ce#32, 0x3dc02074#32, 0x6e144294#32, 0x3dc02876#32, 0x6e1642d6#32, 0x6e331d08#32, 0x6e200bc5#32, 0x4ebf87de#32, 0x4e20094a#32, 0x4e20098c#32, 0xad406d1a#32, 0x6e200bc6#32, 0x4ebf87de#32, 0x3dc02475#32, 0x3dc03078#32, 0x4ef7e130#32, 0x4ef9e111#32, 0x4e20096b#32, 0x6e200bc7#32, 0x4ec82932#32, 0x4e2009ad#32, 0x0ef7e137#32, 0x0ef9e113#32, 0x4ec86928#32, 0x4ef6e15d#32, 0x4e284b44#32, 0x4e286884#32, 0x4ef4e169#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b42#32, 0x4e286842#32, 0x6e301e31#32, 0x4e284b41#32, 0x4e286821#32, 0x6e321d08#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b62#32, 0x4e286842#32, 0x6e371e73#32, 0xce1d2631#32, 0xad41691c#32, 0x4eca297d#32, 0x4e284b67#32, 0x4e2868e7#32, 0x0ef6e156#32, 0x4eca696a#32, 0x4ef8e112#32, 0x3dc01477#32, 0x6e1742f7#32, 0x3dc01c79#32, 0x6e194339#32, 0x0ef8e118#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b65#32, 0x4e2868a5#32, 0x0ef4e174#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b82#32, 0x4e286842#32, 0xce165273#32, 0x4e284b84#32, 0x4e286884#32, 0x6e3d1d4a#32, 0x3dc00874#32, 0x6e144294#32, 0x3dc01076#32, 0x6e1642d6#32, 0x6e381e52#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b83#32, 0x4e286863#32, 0x4ecc29b0#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4ef5e15d#32, 0x0ef5e155#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e2009ef#32, 0x4ef9e188#32, 0xad42711b#32, 0x0ef9e199#32, 0xce157652#32, 0x3dc00c75#32, 0x3dc01878#32, 0x4e284b42#32, 0x4e286842#32, 0x4ecc69ac#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4ef7e1aa#32, 0x0ef7e1b7#32, 0x4ef6e1cb#32, 0x0ef6e1d6#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b67#32, 0x4e2868e7#32, 0x6e301d8c#32, 0x4ece29ed#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b64#32, 0x4e286884#32, 0x4ece69ee#32, 0xad436d1a#32, 0x4e284b80#32, 0x4e286800#32, 0x4ef8e190#32, 0x4e284b82#32, 0x4e286842#32, 0x6e2d1dce#32, 0x4e284b81#32, 0x4e286821#32, 0x0ef8e198#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b84#32, 0x4e286884#32, 0x4ef4e1ec#32, 0xce184252#32, 0xce195e73#32, 0x4e284b43#32, 0x4e286863#32, 0xce082a31#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b41#32, 0x4e286821#32, 0x4ef5e1cd#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b45#32, 0x4e2868a5#32, 0x0ef4e1f4#32, 0x0ef5e1d5#32, 0x4e284b40#32, 0x4e286800#32, 0x4ebf87de#32, 0xce0b3231#32, 0x4e284b44#32, 0x4e286884#32, 0xad44691c#32, 0xfd400150#32, 0xce165273#32, 0x4e284b65#32, 0x4e2868a5#32, 0x6e200bd4#32, 0xce153652#32, 0x4ebf87de#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b61#32, 0x4e286821#32, 0x6e200bd6#32, 0x4e284b64#32, 0x4e286884#32, 0x6e114235#32, 0x0ef0e23d#32, 0xce114e52#32, 0x4e284b60#32, 0x4e286800#32, 0x4ebf87de#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b81#32, 0x4e286821#32, 0xacc12408#32, 0xacc12c0a#32, 0x4e284b80#32, 0x4e286800#32, 0x6e200bd7#32, 0xacc1340c#32, 0x4e284b84#32, 0x4e286884#32, 0xce1d5652#32, 0xacc13c0e#32, 0x4e284b83#32, 0x4e286863#32, 0x4ebf87de#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b40#32, 0x4e284b41#32, 0x3dc0291b#32, 0x4e284b46#32, 0x0ef0e251#32, 0x4e284b42#32, 0x4e284b47#32, 0x4e284b44#32, 0x6e124255#32, 0x6e200bd9#32, 0x4ebf87de#32, 0x4e284b43#32, 0x4e284b45#32, 0xce016d21#32, 0xce006d00#32, 0xce076de7#32, 0xce066dc6#32, 0xce026d42#32, 0xac810440#32, 0x4eb61ec1#32, 0xce046d84#32, 0xce115673#32, 0x4eb41e80#32, 0xce036d63#32, 0xeb05001f#32, 0xac810c42#32, 0xce056da5#32, 0x4eb71ee2#32, 0xac811444#32, 0x6e200bc4#32, 0x4ebf87de#32, 0xac811c46#32, 0x4eb91f23#32, 0x54ffdceb#32, 0x4e20096b#32, 0x6e134273#32, 0x4e200908#32, 0x4e20094a#32, 0x6e200bc5#32, 0xad406d1a#32, 0x3dc02c77#32, 0x6e1742f7#32, 0x3dc03479#32, 0x6e194339#32, 0x6e331d08#32, 0x4e200929#32, 0x4ebf87de#32, 0x3dc02074#32, 0x6e144294#32, 0x3dc02876#32, 0x6e1642d6#32, 0x4e2009ad#32, 0x4e20098c#32, 0x4e2009ce#32, 0x3dc02475#32, 0x3dc03078#32, 0x6e200bc6#32, 0x4ebf87de#32, 0x4ef7e130#32, 0x0ef9e113#32, 0x4ef9e111#32, 0x4ec82932#32, 0x4ec86928#32, 0x4ef6e15d#32, 0x0ef7e137#32, 0x4ef4e169#32, 0x4e284b40#32, 0x4e286800#32, 0x6e301e31#32, 0x4e284b44#32, 0x4e286884#32, 0x6e321d08#32, 0x0ef6e156#32, 0x6e200bc7#32, 0x4e284b43#32, 0x4e286863#32, 0xce1d2631#32, 0x4eca297d#32, 0x4eca696a#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4ef8e112#32, 0x0ef8e118#32, 0x0ef4e174#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b46#32, 0x4e2868c6#32, 0x6e371e73#32, 0x6e3d1d4a#32, 0x6e381e52#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b65#32, 0x4e2868a5#32, 0xad41691c#32, 0xce165273#32, 0x4ef5e15d#32, 0x3dc01477#32, 0x6e1742f7#32, 0x3dc01c79#32, 0x6e194339#32, 0x4e284b61#32, 0x4e286821#32, 0x0ef5e155#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b60#32, 0x4e286800#32, 0x3dc00874#32, 0x6e144294#32, 0x3dc01076#32, 0x6e1642d6#32, 0xce157652#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b84#32, 0x4e286884#32, 0x4ecc29b0#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b83#32, 0x4e286863#32, 0x4ef9e188#32, 0x0ef9e199#32, 0x4ecc69ac#32, 0xad42711b#32, 0x4e2009ef#32, 0x4e284b46#32, 0x4e2868c6#32, 0x3dc00c75#32, 0x3dc01878#32, 0x4ef7e1aa#32, 0x0ef7e1b7#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b40#32, 0x4e286800#32, 0x4ece29ed#32, 0x4ef6e1cb#32, 0x0ef6e1d6#32, 0x4ece69ee#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b45#32, 0x4e2868a5#32, 0x6e301d8c#32, 0xce082a31#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b62#32, 0x4e286842#32, 0x6e2d1dce#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4ef8e190#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b63#32, 0x4e286863#32, 0x0ef8e198#32, 0x4ef4e1ec#32, 0x4ef5e1cd#32, 0x0ef5e1d5#32, 0xad436d1a#32, 0xce184252#32, 0x4e284b86#32, 0x4e2868c6#32, 0xfd400150#32, 0x0ef4e1f4#32, 0xce195e73#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b87#32, 0x4e2868e7#32, 0xce153652#32, 0xce165273#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b42#32, 0x4e286842#32, 0xce0b3231#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b64#32, 0x4e286884#32, 0xce114e52#32, 0xad44691c#32, 0x0ef0e23d#32, 0x4e284b63#32, 0x4e286863#32, 0x6e114235#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b62#32, 0x4e286842#32, 0xce1d5652#32, 0x3dc0291b#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b80#32, 0x4e286800#32, 0x0ef0e251#32, 0x4e284b86#32, 0x4e2868c6#32, 0x6e124255#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b46#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b84#32, 0x4e286884#32, 0xce115673#32, 0x4ebf87de#32, 0x4e284b42#32, 0x4e284b43#32, 0x4e284b45#32, 0x4e284b40#32, 0x4e284b44#32, 0x4e284b41#32, 0x4e284b47#32, 0x4ebb1f7d#32, 0xcb000085#32, 0xf101c0bf#32, 0xad466478#32, 0x6e194339#32, 0x3cc10409#32, 0xad445474#32, 0x6e144294#32, 0x6e134270#32, 0xad455c76#32, 0x6e1642d6#32, 0x6e1742f7#32, 0xce00752c#32, 0x540005ec#32, 0xf10180bf#32, 0x4ea61cc7#32, 0x0f00e413#32, 0x0f00e411#32, 0x4ea51ca6#32, 0x4ea41c85#32, 0x4ea31c64#32, 0x4ea21c43#32, 0x4ea11c22#32, 0x0f00e412#32, 0x6ebf87de#32, 0x540005ec#32, 0xf10140bf#32, 0x6ebf87de#32, 0x4ea61cc7#32, 0x4ea51ca6#32, 0x4ea41c85#32, 0x4ea31c64#32, 0x4ea11c23#32, 0x540006ac#32, 0xf10100bf#32, 0x4ea61cc7#32, 0x4ea51ca6#32, 0x4ea41c85#32, 0x4ea11c24#32, 0x6ebf87de#32, 0x540007ac#32, 0x6ebf87de#32, 0x4ea61cc7#32, 0x4ea51ca6#32, 0x4ea11c25#32, 0xf100c0bf#32, 0x540008ac#32, 0x6ebf87de#32, 0x4ea61cc7#32, 0xf10080bf#32, 0x3dc01878#32, 0x4ea11c26#32, 0x54000a2c#32, 0xf10040bf#32, 0x4ea11c27#32, 0x6ebf87de#32, 0x54000bac#32, 0x6ebf87de#32, 0x3dc00c75#32, 0x1400006c#32, 0x4e200928#32, 0x6e301d08#32, 0x6e084712#32, 0x0ef9e113#32, 0x6e08451b#32, 0x0f00e410#32, 0x3cc10409#32, 0x2e281f7b#32, 0x4ef9e111#32, 0x4c9f704c#32, 0xce01752c#32, 0x0ef2e372#32, 0x4e200928#32, 0x6e301d08#32, 0x6e08451b#32, 0x2e281f7b#32, 0x0ef7e11a#32, 0x3cc10409#32, 0x0f00e410#32, 0x0ef8e37b#32, 0x4c9f704c#32, 0x4ef7e11c#32, 0x6e3a1e73#32, 0x6e3c1e31#32, 0x6e3b1e52#32, 0xce02752c#32, 0x4e200928#32, 0x3cc10409#32, 0x4c9f704c#32, 0x6e301d08#32, 0x6e08451b#32, 0xce03752c#32, 0x2e281f7b#32, 0x6e18077b#32, 0x0ef6e11a#32, 0x0f00e410#32, 0x4ef5e37b#32, 0x4ef6e11c#32, 0x6e3a1e73#32, 0x6e3b1e52#32, 0x6e3c1e31#32, 0x4e200928#32, 0x6e301d08#32, 0x3cc10409#32, 0x6e08451b#32, 0x0f00e410#32, 0x4ef4e11c#32, 0x0ef4e11a#32, 0x6e3c1e31#32, 0x4c9f704c#32, 0x2e281f7b#32, 0xce04752c#32, 0x6e3a1e73#32, 0x0ef5e37b#32, 0x6e3b1e52#32, 0x4c9f704c#32, 0x4e200928#32, 0x6e301d08#32, 0x6e08451b#32, 0x3dc01c79#32, 0x6e194339#32, 0x3dc01878#32, 0x2e281f7b#32, 0x3cc10409#32, 0x6e18077b#32, 0x0ef9e11a#32, 0x4ef9e11c#32, 0x0f00e410#32, 0xce05752c#32, 0x6e3a1e73#32, 0x4ef8e37b#32, 0x6e3c1e31#32, 0x6e3b1e52#32, 0x4e200928#32, 0x4c9f704c#32, 0x6e301d08#32, 0x3dc01477#32, 0x6e1742f7#32, 0x0f00e410#32, 0x6e08451b#32, 0x2e281f7b#32, 0x0ef7e11a#32, 0x4ef7e11c#32, 0x0ef8e37b#32, 0x3cc10409#32, 0x6e3b1e52#32, 0x6e3a1e73#32, 0xce06752c#32, 0x6e3c1e31#32, 0x4c9f704c#32, 0x4e200928#32, 0x3dc01076#32, 0x6e1642d6#32, 0x6e301d08#32, 0x0f00e410#32, 0x6e08451b#32, 0x3cc10409#32, 0x4ef6e11c#32, 0x2e281f7b#32, 0x6e3c1e31#32, 0x3dc00c75#32, 0x6e18077b#32, 0xce07752c#32, 0x0ef6e11a#32, 0x4ef5e37b#32, 0x6e3a1e73#32, 0x6e3b1e52#32, 0x92401821#32, 0xd1020021#32, 0xcb0103e1#32, 0xaa3f03e6#32, 0x92401821#32, 0x9ac124c6#32, 0xf101003f#32, 0xaa3f03e7#32, 0x9a86b0ed#32, 0x9a9fb0ce#32, 0x4e181dc0#32, 0x4e081da0#32, 0x3dc00874#32, 0x6e144294#32, 0x4c40705a#32, 0x4e201d29#32, 0x4e200928#32, 0x6e301d08#32, 0x4ef4e11c#32, 0x6e084510#32, 0x6e3c1e31#32, 0x2e281e10#32, 0x6ee01f4c#32, 0x0ef5e210#32, 0x4c00704c#32, 0x0ef4e11a#32, 0x6e301e52#32, 0xfd400150#32, 0x6e3a1e73#32, 0x6e331e2e#32, 0x0ef0e235#32, 0x6e114231#32, 0x6e2e1e52#32, 0xce115652#32, 0x0ef0e251#32, 0x6e124252#32, 0xce124673#32, 0x6e134273#32, 0x4e200a73#32, 0x4c007073#32, 0x6e200bde#32, 0x3d80021e#32, 0xaa0903e0#32, 0x6d412fea#32, 0x6d4237ec#32, 0x6d433fee#32, 0x6cc527e8#32, 0xd65f03c0#32]

theorem slK : AesGcmKdecDis.Slice 35808 wK := by unfold AesGcmKdecDis.Slice wK; decide +kernel

theorem rlK : (opensslDebianAesGcmText.relocs.all fun r =>
    decide (r.off < 35808 ∨ 35808 + 4 * wK.length ≤ r.off)) = true := by
  unfold wK; decide +kernel

def wW : List (BitVec 32) := [0xd503245f#32, 0xaa0303e6#32, 0xd503233f#32, 0xa9be7bfd#32, 0xaa0103e7#32, 0x910003fd#32, 0xaa0503e3#32, 0xb940f0c1#32, 0xf9000bf3#32, 0x927cec53#32, 0x7100303f#32, 0x54000620#32, 0x7100383f#32, 0x54000320#32, 0x7100283f#32, 0x54000121#32, 0x90000002#32, 0xf9400042#32, 0xd37df261#32, 0xaa0603e5#32, 0xb9400042#32, 0x36600ba2#32, 0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32]

theorem slW : AesGcmKdecDis.Slice 64812 wW := by unfold AesGcmKdecDis.Slice wW; decide +kernel

end AesGcmArmv8Dis
end

section
/-! # Safety along the run of `armv8_aes_gcm_decrypt`: the pieces the generator does not emit

The run has two parts. The wrapper's prologue (9 instructions, up to and including `str x19`) is
followed on concrete memory, from `M0` to `m1`, under the invariant `Inv W2 M0`. From there on the
invariant is `Inv Wk m1`: `Wk` leaves out the 32 bytes where the wrapper saved `x29`, `x30` and
`x19`, so the epilogue reads back the values it stored. `safe_switch` turns the second into the
first. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8Dis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Fips197 Sp80038D AesGcmDebianNonvac AesGcmKdecDis

/-- The kernel's 80-byte frame below the wrapper's 32 bytes, `ivec`, `Xi`, eight output blocks. -/
def Wk (a : BitVec 64) : Prop :=
  (a - (spA - 112#64)).toNat < 80 ∨ (a - ivA).toNat < 16 ∨ (a - xiA).toNat < 16 ∨
    (a - outA).toNat < 128

instance : DecidablePred Wk := fun a => by unfold Wk; infer_instance

theorem wk_w2 (a : BitVec 64) (h : Wk a) : W2 a := by
  unfold Wk at h; unfold W2
  rcases h with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- After `stp x29, x30, [sp, #-32]!`. -/
def MA : Memory := (M0.write64 0x7ffeffe0#64 0#64).write64 0x7ffeffe8#64 lrA

/-- After `str x19, [sp, #16]`. -/
def m1 : Memory := MA.write64 0x7ffefff0#64 0#64

theorem inv_MA : Inv W2 M0 MA :=
  (Inv.refl W2 M0).w64 _ _ (by decide) |>.w64 _ _ (by decide)

theorem inv_m1 : Inv W2 M0 m1 := inv_MA.w64 _ _ (by decide)

theorem inv_trans {W W' : BitVec 64 → Prop} {a b c : Memory} (h1 : Inv W a b) (h2 : Inv W' b c)
    (hs : ∀ x, W' x → W x) : Inv W a c :=
  ⟨h1.mono.trans h2.mono, fun x hx => by rw [h2.frame x (fun h => hx (hs x h)), h1.frame x hx]⟩

theorem safe_switch {s : State} (h : Safe Pg Wk m1 lrA s) : Safe Pg W2 M0 lrA s :=
  fun sf hst hr hpc => inv_trans inv_m1 (h sf hst hr hpc) wk_w2

theorem toW2 {m : Memory} (hI : Inv Wk m1 m) : Inv W2 M0 m := inv_trans inv_m1 hI wk_w2

/-! ## Reads through the invariant -/

theorem read8_eq {W : BitVec 64 → Prop} {m0 m : Memory} (hI : Inv W m0 m) {a : BitVec 64}
    (h : ¬ W a) : m.read8 a = m0.read8 a := by
  unfold Memory.read8; rw [hI.frame a h]

theorem read32_eq {W : BitVec 64 → Prop} {m0 m : Memory} (hI : Inv W m0 m) {a : BitVec 64}
    (h0 : ¬ W (a + 0#64)) (h1 : ¬ W (a + 1#64)) (h2 : ¬ W (a + 2#64)) (h3 : ¬ W (a + 3#64)) :
    m.read32 a = m0.read32 a := by
  simp only [Memory.read32, read8_eq hI h0, read8_eq hI h1, read8_eq hI h2, read8_eq hI h3]

theorem read64_eq {W : BitVec 64 → Prop} {m0 m : Memory} (hI : Inv W m0 m) {a : BitVec 64}
    (h0 : ¬ W (a + 0#64)) (h1 : ¬ W (a + 1#64)) (h2 : ¬ W (a + 2#64)) (h3 : ¬ W (a + 3#64))
    (h4 : ¬ W (a + 4#64)) (h5 : ¬ W (a + 5#64)) (h6 : ¬ W (a + 6#64)) (h7 : ¬ W (a + 7#64)) :
    m.read64 a = m0.read64 a := by
  simp only [Memory.read64, read8_eq hI h0, read8_eq hI h1, read8_eq hI h2, read8_eq hI h3,
    read8_eq hI h4, read8_eq hI h5, read8_eq hI h6, read8_eq hI h7]

/-! ## Code and fetch -/

theorem code_loaded2 : Pg.CodeLoaded M0 :=
  code_loaded_gen Pg rfl (by unfold Pg; rw [AesGcmKdecDis.prog_code, AesGcmKdecDis.patched_length]) regs2 lens2

theorem cl2 {m : Memory} (hI : Inv W2 M0 m) : Pg.CodeLoaded m := by
  refine code_loaded_of code_loaded2 (fun a ha => hI.frame a (fun hw => ?_))
  have hin : inR pl0.base 66656 a = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    unfold Memory.perm M0 memOf Memory.ofFn at ha
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at ha
    cases h : lens2.any (fun l => inR l.1 l.2 a) <;> rw [h] at ha
    · exact nomatch ha
    · have : (some Perm.rw.rwx : Option Perm) = some Perm.rx := ha
      exact absurd this (by decide)
  unfold inR at hin
  rw [decide_eq_true_iff, BitVec.toNat_sub] at hin
  unfold W2 at hw
  have e1 : pl0.base.toNat = 0x100000 := rfl
  have e2 : spA.toNat = 0x7fff0000 := rfl
  have e2' : (112#64 : BitVec 64).toNat = 112 := rfl
  have e3 : ivA.toNat = 0x211000 := rfl
  have e4 : xiA.toNat = 0x230000 := rfl
  have e5 : outA.toNat = 0x400000 := rfl
  have := a.isLt
  rw [e1] at hin
  simp only [BitVec.toNat_sub, e2, e2', e3, e4, e5] at hw
  omega

/-- Fetch of a plain (relocation-free) instruction, on any memory of the run. -/
theorem fet2 {m : Memory} (hI : Inv W2 M0 m) {F : Nat} {W : List (BitVec 32)}
    (S : AesGcmKdecDis.Slice F W)
    (R : (opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) =
      true) (i off : Nat) (w : BitVec 32) (ins : Instr) (pc : BitVec 64) (hw : W[i]? = some w)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656) (hd : decode w = some ins)
    (hpc : pc = pl0.base + BitVec.ofNat 64 off) : Pg.fetchMem m pc = some ins := by
  have hi : i < W.length := (List.getElem?_eq_some_iff.mp hw).1
  subst hpc
  exact AesGcmKdecDis.fetch_slice AesGcmDebianNonvac.placeable (cl2 hI) S i off hw hoff
    (AesGcmKdecDis.relocAt_none_of_range (len := 4 * W.length) R (by omega) (by omega)) hd

/-- Fetch of an instruction with no relocation, from a slice that may hold relocated words. -/
theorem fetR {m : Memory} (hI : Inv W2 M0 m) {F : Nat} {W : List (BitVec 32)}
    (S : AesGcmKdecDis.Slice F W) (i off : Nat) (w : BitVec 32) (ins : Instr) (pc : BitVec 64)
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hd : decode w = some ins) (hpc : pc = pl0.base + BitVec.ofNat 64 off)
    (hr : opensslDebianAesGcmText.relocAt? off = none) : Pg.fetchMem m pc = some ins := by
  subst hpc
  exact AesGcmKdecDis.fetch_slice AesGcmDebianNonvac.placeable (cl2 hI) S i off hw hoff hr hd

theorem fetK {m : Memory} (hI : Inv Wk m1 m) {F : Nat} {W : List (BitVec 32)}
    (S : AesGcmKdecDis.Slice F W)
    (R : (opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) =
      true) (i off : Nat) (w : BitVec 32) (ins : Instr) (pc : BitVec 64) (hw : W[i]? = some w)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656) (hd : decode w = some ins)
    (hpc : pc = pl0.base + BitVec.ofNat 64 off) : Pg.fetchMem m pc = some ins :=
  fet2 (toW2 hI) S R i off w ins pc hw hoff hd hpc

/-- The GOT load of `OPENSSL_armcap_P` at text offset 64876 (`armv8_aes_gcm_decrypt + 0x40`). -/
theorem site : Site 64876 where
  al := by decide
  r1 := by decide +kernel
  r2 := by decide +kernel
  r0 := by decide +kernel
  w1 := wordAt_of_slice slW 16 (by decide)
  w2 := wordAt_of_slice slW 17 (by decide)
  mem := by decide +kernel

theorem relax_site : pl0.relax 64876 = true := by decide +kernel

theorem fNop {m : Memory} (hI : Inv Wk m1 m) :
    Pg.fetchMem m 0x10fd6c#64 = some .nop :=
  ((site_fetch AesGcmDebianNonvac.placeable (cl2 (toW2 hI)) site).1 relax_site).1

theorem fAdr {m : Memory} (hI : Inv Wk m1 m) :
    Pg.fetchMem m 0x10fd70#64 = some (.adr false (.gpr 2#5) 0x11290#64) := by
  have h := ((site_fetch AesGcmDebianNonvac.placeable (cl2 (toW2 hI)) site).1
    relax_site).2
  have e : pl0.ρ cSym - (pl0.base + BitVec.ofNat 64 (64876 + 4)) = 0x11290#64 := by
    decide +kernel
  rw [e] at h
  exact h

theorem fBl {m : Memory} (hI : Inv Wk m1 m) :
    Pg.fetchMem m 0x10fd88#64 = some (.bl 0xffffffffffff8e58#64) := by
  have h := fetch_bl AesGcmDebianNonvac.placeable (cl2 (toW2 hI))
    (off := 64904) (tgt := 35808) "unroll8_eor3_aes_gcm_dec_128_kernel" (by decide)
    (by decide +kernel) (wordAt_of_slice slW 23 (by decide)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have e : pl0.base + BitVec.ofNat 64 35808 - (pl0.base + BitVec.ofNat 64 64904) =
      0xffffffffffff8e58#64 := by decide
  rw [e] at h
  exact h

/-! ## Steps with a known effect -/

section
variable {p : Program} {W : BitVec 64 → Prop} {mb : Memory} {lr : BitVec 64} {s0 : State}
  {pc pc' : BitVec 64} {r r' : BitVec 5 → BitVec 64} {sp sp' : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {i : Instr}

/-- One step whose result is given. -/
theorem ex_step {t : State} (hf : p.fetchMem m pc = some i) (hI : Inv W mb m)
    (hex : ∀ svc, execInstWithSvc svc i (mkS s0 pc r sp ps m v) = t) (k : Safe p W mb lr t) :
    Safe p W mb lr (mkS s0 pc r sp ps m v) := by
  refine safe_step hI hf ?_
  unfold Program.evalInst
  rw [hex]; exact k

end

/-- `ldr w2, [x2]`: the capability word. -/
theorem ld_cap {s0 : State} {pc pc' : BitVec 64} {r r' : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hf : Pg.fetchMem m pc = some (.ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 2#5) 0#64)))
    (h2 : r 2#5 = capA) (hr' : ∀ j, upd r 2#5 0x1024#64 j = r' j) (hpc : pc + 4#64 = pc')
    (hI : Inv Wk m1 m) (k : ∀ v', Safe Pg Wk m1 lrA (mkS s0 pc' r' sp ps m v')) :
    Safe Pg Wk m1 lrA (mkS s0 pc r sp ps m v) := by
  have ha : r 2#5 + 0#64 = capA := by rw [h2]; rfl
  have hc : m.canRead (r 2#5 + 0#64) 4 = true := by
    rw [ha]; exact (hI.mono capA 4).1 (by decide +kernel)
  have hv : m.read32 (r 2#5 + 0#64) = 0x1024#32 := by
    rw [ha, read32_eq hI (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  refine ex_step hf hI (fun svc => ex_ldr32_gpr 2#5 2#5 (by decide) (by decide) 0#64 hc) ?_
  rw [hv, show (0x1024#32 : BitVec 32).zeroExtend 64 = 0x1024#64 from rfl, funext hr', hpc]
  exact k _

/-- `ldr x19, [sp, #16]` with `sp = spA - 32`: the saved `x19 = 0`. -/
theorem ld_x19 {s0 : State} {pc pc' : BitVec 64} {r r' : BitVec 5 → BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hf : Pg.fetchMem m pc = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 0x10#64)))
    (hr' : ∀ j, upd r 19#5 0#64 j = r' j) (hpc : pc + 4#64 = pc')
    (hI : Inv Wk m1 m) (k : ∀ v', Safe Pg Wk m1 lrA (mkS s0 pc' r' 0x7ffeffe0#64 ps m v')) :
    Safe Pg Wk m1 lrA (mkS s0 pc r 0x7ffeffe0#64 ps m v) := by
  have ha : (0x7ffeffe0#64 : BitVec 64) + 0x10#64 = 0x7ffefff0#64 := rfl
  have hc : m.canRead ((0x7ffeffe0#64 : BitVec 64) + 0x10#64) 8 = true := by
    rw [ha]; exact (hI.mono _ 8).1 (by decide +kernel)
  have hv : m.read64 ((0x7ffeffe0#64 : BitVec 64) + 0x10#64) = 0#64 := by
    rw [ha, read64_eq hI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    decide +kernel
  refine ex_step hf hI (fun svc => ex_ldr64_sp 19#5 (by decide) 0x10#64 (by decide) hc) ?_
  rw [hv, funext hr', hpc]
  exact k _

/-- `ldp x29, x30, [sp], #32` with `sp = spA - 32`: the saved `x29 = 0` and `x30 = lrA`. -/
theorem ld_fplr {s0 : State} {pc pc' : BitVec 64} {r r' : BitVec 5 → BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hf : Pg.fetchMem m pc = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)))
    (hr' : ∀ j, upd (upd r 29#5 0#64) 30#5 lrA j = r' j) (hpc : pc + 4#64 = pc')
    (hI : Inv Wk m1 m) (k : ∀ v', Safe Pg Wk m1 lrA (mkS s0 pc' r' 0x7fff0000#64 ps m v')) :
    Safe Pg Wk m1 lrA (mkS s0 pc r 0x7ffeffe0#64 ps m v) := by
  have ha : (0x7ffeffe0#64 : BitVec 64) + 8#64 = 0x7ffeffe8#64 := rfl
  have hc1 : m.canRead (0x7ffeffe0#64 : BitVec 64) 8 = true := (hI.mono _ 8).1 (by decide +kernel)
  have hc2 : m.canRead ((0x7ffeffe0#64 : BitVec 64) + 8#64) 8 = true := by
    rw [ha]; exact (hI.mono _ 8).1 (by decide +kernel)
  have hv1 : m.read64 (0x7ffeffe0#64 : BitVec 64) = 0#64 := by
    rw [read64_eq hI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    decide +kernel
  have hv2 : m.read64 ((0x7ffeffe0#64 : BitVec 64) + 8#64) = lrA := by
    rw [ha, read64_eq hI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    decide +kernel
  refine ex_step hf hI
    (fun svc => ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x20#64 (by decide) hc1 hc2) ?_
  rw [hv1, hv2, funext hr', hpc, show (0x7ffeffe0#64 : BitVec 64) + 0x20#64 = 0x7fff0000#64 from rfl]
  exact k _

/-! ## The end of the run -/

theorem fetch_lr2 {m : Memory} (hI : Inv Wk m1 m) : Pg.fetchMem m lrA = none := by
  have hI2 := toW2 hI
  have hp : m.perm lrA = none := by
    have h1 : m.cells lrA = M0.cells lrA := hI2.frame _ (by decide +kernel)
    have h2 : M0.perm lrA = none := by
      unfold Memory.perm M0 memOf Memory.ofFn
      have a : inR pl0.base 66656 lrA = false := by decide
      have b : (lens2.any fun l => inR l.1 l.2 lrA) = false := by decide
      simp only [a, b, Bool.false_eq_true, ↓reduceIte]
    unfold Memory.perm at h2 ⊢
    rw [h1]; exact h2
  have hx : m.canExec lrA 4 = false := by
    simp only [Memory.canExec, Memory.allPerm, hp]
    rfl
  unfold Program.fetchMem
  simp [ext_lr, hx]

theorem finishK {s : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hI : Inv Wk m1 m) :
    Safe Pg Wk m1 lrA (mkS s lrA r sp ps m v) :=
  safe_end hI (fetch_lr2 hI) ext_lr

end AesGcmArmv8Dis
end

section
/-! # `armv8_aes_gcm_decrypt` on the straddling input: safety along the run
(generated by `gen_armv8_dis.py` from the execution trace)

The wrapper dispatches on `rounds = 10` to the 128-bit unroll8 decrypt kernel, whose signed
branch at `+0x31c` sends the nine-block input at `2^63 - 128` straight to the tail: eight blocks
are processed, and the wrapper returns 144. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace AesGcmArmv8Dis.Gen

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdecDis AesGcmDebianNonvac AesGcmArmv8Dis


def r1 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x400000#64 else if j = 2#5 then 0x90#64 else if j = 3#5 then 0x210000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x230000#64 else if j = 6#5 then 0x210000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r2 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x400000#64 else if j = 2#5 then 0x90#64 else if j = 3#5 then 0x210000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x230000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r3 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x400000#64 else if j = 2#5 then 0x90#64 else if j = 3#5 then 0x210000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x230000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r4 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x400000#64 else if j = 2#5 then 0x90#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x230000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r5 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0xa#64 else if j = 2#5 then 0x90#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x230000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r6 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0xa#64 else if j = 2#5 then 0x90#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x230000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r7 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0xa#64 else if j = 2#5 then 0x121000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x230000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r8 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x121000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x230000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r9 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x121000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r10 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x1024#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r11 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r12 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r13 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 9#5 then 0x90#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r14 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 9#5 then 0x90#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r15 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r16 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0xc200000000000000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r17 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0xc200000000000000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r18 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r19 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x8f#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r20 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x8f#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r21 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x80#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r22 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x8000000000000000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r23 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x8000000000000000#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r24 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r25 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff90#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r26 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffa0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r27 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffa0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400010#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r28 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffb0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400010#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r29 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffb0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400020#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r30 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffc0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400020#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r31 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffc0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400030#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r32 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffd0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400030#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r33 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffd0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400040#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r34 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffd0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400050#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r35 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffe0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400050#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r36 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffe0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400060#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r37 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7ffffffffffffff0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400060#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r38 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7ffffffffffffff0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r39 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r40 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r41 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0xffffffffffffff80#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r42 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x80#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0x210000#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r43 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x80#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r44 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0x400000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r45 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r46 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r47 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r48 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x90#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r49 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x0#64 else if j = 29#5 then 0x7ffeffe0#64 else if j = 30#5 then 0x10fd8c#64 else 0#64
def r50 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x0#64 else if j = 29#5 then 0x0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r51 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x0#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x0#64 else if j = 29#5 then 0x0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r52 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x0#64 else if j = 3#5 then 0x0#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x0#64 else if j = 29#5 then 0x0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r53 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x0#64 else if j = 3#5 then 0x0#64 else if j = 4#5 then 0x0#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x0#64 else if j = 29#5 then 0x0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r54 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x0#64 else if j = 3#5 then 0x0#64 else if j = 4#5 then 0x0#64 else if j = 5#5 then 0x0#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x0#64 else if j = 29#5 then 0x0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r55 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x0#64 else if j = 3#5 then 0x0#64 else if j = 4#5 then 0x0#64 else if j = 5#5 then 0x0#64 else if j = 6#5 then 0x0#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x0#64 else if j = 29#5 then 0x0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r56 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x0#64 else if j = 3#5 then 0x0#64 else if j = 4#5 then 0x0#64 else if j = 5#5 then 0x0#64 else if j = 6#5 then 0x0#64 else if j = 7#5 then 0x0#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 19#5 then 0x0#64 else if j = 29#5 then 0x0#64 else if j = 30#5 then 0x60000#64 else 0#64
def r57 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x0#64 else if j = 3#5 then 0x0#64 else if j = 4#5 then 0x0#64 else if j = 5#5 then 0x0#64 else if j = 6#5 then 0x0#64 else if j = 7#5 then 0x0#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffeffd0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x0#64 else if j = 19#5 then 0x0#64 else if j = 29#5 then 0x0#64 else if j = 30#5 then 0x60000#64 else 0#64

theorem pre (s : State) (hs : s.status = .Running)
    (next : ∀ v, Safe Pg W2 M0 lrA (mkS s 0x10fd50#64 r5 0x7ffeffe0#64 ⟨false, true, false, true⟩ m1 v)) :
    ∀ v, Safe Pg W2 M0 lrA (mkS s 0x10fd2c#64 R0 0x7fff0000#64 ⟨false, true, false, true⟩ M0 v) := by
  intro v
  refine vec_step (pc' := 0x10fd30#64)
    (fetR (Inv.refl _ _) slW 0 64812 0xd503245f#32
      (Arm64.Instr.hint 0x22#7)
      0x10fd2c#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide) (Inv.refl _ _) (fun v => ?_)
  refine pure_step (pc' := 0x10fd34#64) (r' := r1) (sp' := 0x7fff0000#64) (ps' := ⟨false, true, false, true⟩)
    (fetR (Inv.refl _ _) slW 1 64816 0xaa0303e6#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0)
      0x10fd30#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Inv.refl _ _) (fun v => ?_)
  refine vec_step (pc' := 0x10fd38#64)
    (fetR (Inv.refl _ _) slW 2 64820 0xd503233f#32
      (Arm64.Instr.hint 0x19#7)
      0x10fd34#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide) (Inv.refl _ _) (fun v => ?_)
  refine ex_step (t := (mkS s 0x10fd3c#64 r1 0x7ffeffe0#64 ⟨false, true, false, true⟩ MA v)) (fetR (Inv.refl _ _) slW 3 64824 0xa9be7bfd#32
      (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64))
      0x10fd38#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel)) (Inv.refl _ _)
    (fun svc => by rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)]; rfl) ?_
  refine pure_step (pc' := 0x10fd40#64) (r' := r2) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, false, true⟩)
    (fetR inv_MA slW 4 64828 0xaa0103e7#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0)
      0x10fd3c#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) inv_MA (fun v => ?_)
  refine pure_step (pc' := 0x10fd44#64) (r' := r3) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, false, true⟩)
    (fetR inv_MA slW 5 64832 0x910003fd#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false)
      0x10fd40#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) inv_MA (fun v => ?_)
  refine pure_step (pc' := 0x10fd48#64) (r' := r4) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, false, true⟩)
    (fetR inv_MA slW 6 64836 0xaa0503e3#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0)
      0x10fd44#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) inv_MA (fun v => ?_)
  refine ex_step (t := (mkS s 0x10fd4c#64 r5 0x7ffeffe0#64 ⟨false, true, false, true⟩ MA v)) (fetR inv_MA slW 7 64840 0xb940f0c1#32
      (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x01#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x06#5) 0x00000000000000f0#64))
      0x10fd48#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel)) inv_MA
    (fun svc => by rw [ex_ldr32_gpr 1#5 6#5 (by decide) (by decide) _ (by decide +kernel),
      (show MA.read32 (r4 6#5 + 0xf0#64) = 10#32 by decide +kernel),
      funext (show ∀ j, upd r4 1#5 ((10#32 : BitVec 32).zeroExtend 64) j = r5 j by decide +kernel)]; try rfl) ?_
  refine ex_step (t := (mkS s 0x10fd50#64 r5 0x7ffeffe0#64 ⟨false, true, false, true⟩ m1 v)) (fetR inv_MA slW 8 64844 0xf9000bf3#32
      (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64))
      0x10fd4c#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel)) inv_MA
    (fun svc => by rw [ex_str64_sp 19#5 (by decide) 0x10#64 (by decide) (by decide +kernel)]; rfl) ?_
  exact next v

theorem seg0 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108c1c#64 r18 0x7ffeff90#64 ⟨false, true, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x10fd50#64 r5 0x7ffeffe0#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine pure_step (pc' := 0x10fd54#64) (r' := r6) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, false, true⟩)
    (fetR (toW2 hI) slW 9 64848 0x927cec53#32
      (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x02#5) 0xfffffffffffffff0#64)
      0x10fd50#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd58#64) (r' := r6) (sp' := 0x7ffeffe0#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 10 64852 0x7100303f#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x00c#12 false)
      0x10fd54#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd5c#64) (r' := r6) (sp' := 0x7ffeffe0#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 11 64856 0x54000620#32
      (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000000c4#64)
      0x10fd58#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd60#64) (r' := r6) (sp' := 0x7ffeffe0#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 12 64860 0x7100383f#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x00e#12 false)
      0x10fd5c#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd64#64) (r' := r6) (sp' := 0x7ffeffe0#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 13 64864 0x54000320#32
      (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000064#64)
      0x10fd60#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd68#64) (r' := r6) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, true, false⟩)
    (fetR (toW2 hI) slW 14 64868 0x7100283f#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x00a#12 false)
      0x10fd64#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd6c#64) (r' := r6) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, true, false⟩)
    (fetR (toW2 hI) slW 15 64872 0x54000121#32
      (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000024#64)
      0x10fd68#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10fd70#64)
    (fNop hI)
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd74#64) (r' := r7) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, true, false⟩)
    (fAdr hI)
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd78#64) (r' := r8) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, true, false⟩)
    (fetR (toW2 hI) slW 18 64884 0xd37df261#32
      (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x13#5) 61 60)
      0x10fd74#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd7c#64) (r' := r9) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, true, false⟩)
    (fetR (toW2 hI) slW 19 64888 0xaa0603e5#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0)
      0x10fd78#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine ld_cap (pc' := 0x10fd80#64) (r' := r10) (fetR (toW2 hI) slW 20 64892 0xb9400042#32
      (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64))
      0x10fd7c#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel)) (by decide) (by decide +kernel) (by decide) hI (fun v => ?_)
  refine ex_step (t := (mkS s 0x10fd84#64 r10 0x7ffeffe0#64 ⟨false, true, true, false⟩ m v)) (fetR (toW2 hI) slW 21 64896 0x36600ba2#32
      (Arm64.Instr.tbz (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x02#5) 12 0x0000000000000174#64)
      0x10fd80#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel)) hI
    (fun svc => ex_tbz_set 2#5 (by decide) _ (by decide)) ?_
  refine pure_step (pc' := 0x10fd88#64) (r' := r11) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, true, false⟩)
    (fetR (toW2 hI) slW 22 64900 0xaa0703e2#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0)
      0x10fd84#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x108be0#64) (r' := r12) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, true, false⟩)
    (fBl hI)
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x108be4#64)
    (fetK hI slK rlK 0 35808 0xd503245f#32
      (Arm64.Instr.hint 0x22#7)
      0x108be0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x108be8#64) (r' := r12) (sp' := 0x7ffeffe0#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 1 35812 0xb40079c1#32
      (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x01#5) 0x0000000000000f38#64)
      0x108be4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine stp_sp_pre (pc' := 0x108bec#64) (sp' := 0x7ffeff90#64)
    (fetK hI slK rlK 2 35816 0x6dbb27e8#32
      (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64))
      0x108be8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeff90#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeff90#64 8 = true)) ((hI.mono 0x7ffeff98#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeff98#64 8 = true)) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hI (fun m v hI => ?_)
  refine pure_step (pc' := 0x108bf0#64) (r' := r13) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 3 35820 0xd343fc29#32
      (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) 3 63)
      0x108bec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x108bf4#64) (r' := r14) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 4 35824 0xaa0403f0#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0)
      0x108bf0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x108bf8#64) (r' := r15) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 5 35828 0xaa0503e8#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0)
      0x108bf4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine stp_sp (pc' := 0x108bfc#64)
    (fetK hI slK rlK 6 35832 0x6d012fea#32
      (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64))
      0x108bf8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffa0#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeffa0#64 8 = true)) ((hI.mono 0x7ffeffa8#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeffa8#64 8 = true)) (by decide +kernel) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine stp_sp (pc' := 0x108c00#64)
    (fetK hI slK rlK 7 35836 0x6d0237ec#32
      (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64))
      0x108bfc#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffb0#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeffb0#64 8 = true)) ((hI.mono 0x7ffeffb8#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeffb8#64 8 = true)) (by decide +kernel) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine stp_sp (pc' := 0x108c04#64)
    (fetK hI slK rlK 8 35840 0x6d033fee#32
      (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64))
      0x108c00#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffc0#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeffc0#64 8 = true)) ((hI.mono 0x7ffeffc8#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeffc8#64 8 = true)) (by decide +kernel) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine pure_step (pc' := 0x108c08#64) (r' := r16) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 9 35844 0xd2f84005#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0xc200#16 48)
      0x108c04#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine stp_step (pc' := 0x108c0c#64)
    (fetK hI slK rlK 10 35848 0xa9047fe5#32
      (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64))
      0x108c08#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    ((hI.mono 0x7ffeffd0#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeffd0#64 8 = true)) ((hI.mono 0x7ffeffd8#64 8).2 (by decide +kernel : m1.canWrite 0x7ffeffd8#64 8 = true)) (by decide) (by decide) hI
    ((hI.w64 0x7ffeffd0#64 (r16 5#5) (by decide +kernel)).w64 0x7ffeffd8#64 0#64 (by decide +kernel)) (by decide) (fun m v hI => ?_)
  refine pure_step (pc' := 0x108c10#64) (r' := r17) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 11 35852 0x910103ea#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.sp) 0x040#12 false)
      0x108c0c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x108c14#64) (r' := r18) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 12 35856 0xaa0903e5#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0)
      0x108c10#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine ld1 (pc' := 0x108c18#64)
    (fetK hI slK rlK 13 35860 0x4c407200#32
      (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5)
      0x108c14#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x211000#64 16).1 (by decide +kernel : m1.canRead 0x211000#64 16 = true)) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x108c1c#64)
    (fetK hI slK rlK 14 35864 0xad406d1a#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64))
      0x108c18#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210000#64 16).1 (by decide +kernel : m1.canRead 0x210000#64 16 = true)) ((hI.mono 0x210010#64 16).1 (by decide +kernel : m1.canRead 0x210010#64 16 = true)) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg1 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108c94#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108c1c#64 r18 0x7ffeff90#64 ⟨false, true, true, false⟩ m v) := by
  intro m v hI
  refine pure_step (pc' := 0x108c20#64) (r' := r19) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 15 35868 0xd10004a5#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false)
      0x108c1c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x108c24#64) (r' := r20) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 16 35872 0xd2c0002f#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 32)
      0x108c20#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c28#64)
    (fetK hI slK rlK 17 35876 0x4f00e41f#32
      (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x00#5 0x1f#5)
      0x108c24#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c2c#64)
    (fetK hI slK rlK 18 35880 0x4e181dff#32
      (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0f#5 0x1f#5)
      0x108c28#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ld1 (pc' := 0x108c30#64)
    (fetK hI slK rlK 19 35884 0x4c407073#32
      (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5)
      0x108c2c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230000#64 16).1 (by decide +kernel : m1.canRead 0x230000#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c34#64)
    (fetK hI slK rlK 20 35888 0x6e134273#32
      (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5)
      0x108c30#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c38#64)
    (fetK hI slK rlK 21 35892 0x4e200a73#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5)
      0x108c34#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c3c#64)
    (fetK hI slK rlK 22 35896 0x6e20081e#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x00#5 0x1e#5)
      0x108c38#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c40#64)
    (fetK hI slK rlK 23 35900 0x4e284b40#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5)
      0x108c3c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c44#64)
    (fetK hI slK rlK 24 35904 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x108c40#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c48#64)
    (fetK hI slK rlK 25 35908 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x108c44#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c4c#64)
    (fetK hI slK rlK 26 35912 0x6e200bc1#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5)
      0x108c48#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c50#64)
    (fetK hI slK rlK 27 35916 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x108c4c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x108c54#64) (r' := r21) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 28 35920 0x9279e0a5#32
      (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffff80#64)
      0x108c50#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c58#64)
    (fetK hI slK rlK 29 35924 0x6e200bc2#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5)
      0x108c54#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c5c#64)
    (fetK hI slK rlK 30 35928 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x108c58#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c60#64)
    (fetK hI slK rlK 31 35932 0x4e284b41#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5)
      0x108c5c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c64#64)
    (fetK hI slK rlK 32 35936 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x108c60#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c68#64)
    (fetK hI slK rlK 33 35940 0x6e200bc3#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5)
      0x108c64#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c6c#64)
    (fetK hI slK rlK 34 35944 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x108c68#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c70#64)
    (fetK hI slK rlK 35 35948 0x4e284b60#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5)
      0x108c6c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c74#64)
    (fetK hI slK rlK 36 35952 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x108c70#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c78#64)
    (fetK hI slK rlK 37 35956 0x4e284b61#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5)
      0x108c74#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c7c#64)
    (fetK hI slK rlK 38 35960 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x108c78#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c80#64)
    (fetK hI slK rlK 39 35964 0x6e200bc4#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5)
      0x108c7c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c84#64)
    (fetK hI slK rlK 40 35968 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x108c80#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c88#64)
    (fetK hI slK rlK 41 35972 0x6e200bc5#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5)
      0x108c84#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c8c#64)
    (fetK hI slK rlK 42 35976 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x108c88#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c90#64)
    (fetK hI slK rlK 43 35980 0x4e284b42#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5)
      0x108c8c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c94#64)
    (fetK hI slK rlK 44 35984 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x108c90#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg2 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108d0c#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108c94#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x108c98#64)
    (fetK hI slK rlK 45 35988 0x6e200bc6#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5)
      0x108c94#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108c9c#64)
    (fetK hI slK rlK 46 35992 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x108c98#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ca0#64)
    (fetK hI slK rlK 47 35996 0x4e284b45#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5)
      0x108c9c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ca4#64)
    (fetK hI slK rlK 48 36000 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x108ca0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ca8#64)
    (fetK hI slK rlK 49 36004 0x4e284b43#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5)
      0x108ca4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cac#64)
    (fetK hI slK rlK 50 36008 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x108ca8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cb0#64)
    (fetK hI slK rlK 51 36012 0x4e284b44#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5)
      0x108cac#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cb4#64)
    (fetK hI slK rlK 52 36016 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x108cb0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cb8#64)
    (fetK hI slK rlK 53 36020 0x6e200bc7#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5)
      0x108cb4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cbc#64)
    (fetK hI slK rlK 54 36024 0x4e284b46#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5)
      0x108cb8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cc0#64)
    (fetK hI slK rlK 55 36028 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x108cbc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cc4#64)
    (fetK hI slK rlK 56 36032 0x4e284b62#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5)
      0x108cc0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cc8#64)
    (fetK hI slK rlK 57 36036 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x108cc4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ccc#64)
    (fetK hI slK rlK 58 36040 0x4e284b47#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5)
      0x108cc8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cd0#64)
    (fetK hI slK rlK 59 36044 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x108ccc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x108cd4#64)
    (fetK hI slK rlK 60 36048 0xad41691c#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64))
      0x108cd0#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210020#64 16).1 (by decide +kernel : m1.canRead 0x210020#64 16 = true)) ((hI.mono 0x210030#64 16).1 (by decide +kernel : m1.canRead 0x210030#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cd8#64)
    (fetK hI slK rlK 61 36052 0x4e284b66#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5)
      0x108cd4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cdc#64)
    (fetK hI slK rlK 62 36056 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x108cd8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ce0#64)
    (fetK hI slK rlK 63 36060 0x4e284b65#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5)
      0x108cdc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ce4#64)
    (fetK hI slK rlK 64 36064 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x108ce0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ce8#64)
    (fetK hI slK rlK 65 36068 0x4e284b64#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5)
      0x108ce4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cec#64)
    (fetK hI slK rlK 66 36072 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x108ce8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cf0#64)
    (fetK hI slK rlK 67 36076 0x4e284b67#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5)
      0x108cec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cf4#64)
    (fetK hI slK rlK 68 36080 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x108cf0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cf8#64)
    (fetK hI slK rlK 69 36084 0x4e284b87#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5)
      0x108cf4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108cfc#64)
    (fetK hI slK rlK 70 36088 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x108cf8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d00#64)
    (fetK hI slK rlK 71 36092 0x4e284b80#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5)
      0x108cfc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d04#64)
    (fetK hI slK rlK 72 36096 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x108d00#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d08#64)
    (fetK hI slK rlK 73 36100 0x4e284b63#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5)
      0x108d04#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d0c#64)
    (fetK hI slK rlK 74 36104 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x108d08#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg3 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108d84#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108d0c#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x108d10#64)
    (fetK hI slK rlK 75 36108 0x4e284b86#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5)
      0x108d0c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d14#64)
    (fetK hI slK rlK 76 36112 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x108d10#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d18#64)
    (fetK hI slK rlK 77 36116 0x4e284b82#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5)
      0x108d14#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d1c#64)
    (fetK hI slK rlK 78 36120 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x108d18#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d20#64)
    (fetK hI slK rlK 79 36124 0x4e284b85#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5)
      0x108d1c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d24#64)
    (fetK hI slK rlK 80 36128 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x108d20#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d28#64)
    (fetK hI slK rlK 81 36132 0x4e284b84#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5)
      0x108d24#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d2c#64)
    (fetK hI slK rlK 82 36136 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x108d28#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d30#64)
    (fetK hI slK rlK 83 36140 0x4e284b83#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5)
      0x108d2c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d34#64)
    (fetK hI slK rlK 84 36144 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x108d30#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d38#64)
    (fetK hI slK rlK 85 36148 0x4e284b81#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5)
      0x108d34#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d3c#64)
    (fetK hI slK rlK 86 36152 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x108d38#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d40#64)
    (fetK hI slK rlK 87 36156 0x4e284b46#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5)
      0x108d3c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d44#64)
    (fetK hI slK rlK 88 36160 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x108d40#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d48#64)
    (fetK hI slK rlK 89 36164 0x4e284b42#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5)
      0x108d44#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d4c#64)
    (fetK hI slK rlK 90 36168 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x108d48#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x108d50#64)
    (fetK hI slK rlK 91 36172 0xad42711b#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64))
      0x108d4c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210040#64 16).1 (by decide +kernel : m1.canRead 0x210040#64 16 = true)) ((hI.mono 0x210050#64 16).1 (by decide +kernel : m1.canRead 0x210050#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d54#64)
    (fetK hI slK rlK 92 36176 0x4e284b45#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5)
      0x108d50#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d58#64)
    (fetK hI slK rlK 93 36180 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x108d54#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d5c#64)
    (fetK hI slK rlK 94 36184 0x4e284b40#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5)
      0x108d58#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d60#64)
    (fetK hI slK rlK 95 36188 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x108d5c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d64#64)
    (fetK hI slK rlK 96 36192 0x4e284b47#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5)
      0x108d60#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d68#64)
    (fetK hI slK rlK 97 36196 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x108d64#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d6c#64)
    (fetK hI slK rlK 98 36200 0x4e284b43#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5)
      0x108d68#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d70#64)
    (fetK hI slK rlK 99 36204 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x108d6c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d74#64)
    (fetK hI slK rlK 100 36208 0x4e284b41#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5)
      0x108d70#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d78#64)
    (fetK hI slK rlK 101 36212 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x108d74#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d7c#64)
    (fetK hI slK rlK 102 36216 0x4e284b60#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5)
      0x108d78#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d80#64)
    (fetK hI slK rlK 103 36220 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x108d7c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d84#64)
    (fetK hI slK rlK 104 36224 0x4e284b67#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5)
      0x108d80#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg4 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108dfc#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108d84#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x108d88#64)
    (fetK hI slK rlK 105 36228 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x108d84#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d8c#64)
    (fetK hI slK rlK 106 36232 0x4e284b44#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5)
      0x108d88#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d90#64)
    (fetK hI slK rlK 107 36236 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x108d8c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d94#64)
    (fetK hI slK rlK 108 36240 0x4e284b66#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5)
      0x108d90#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d98#64)
    (fetK hI slK rlK 109 36244 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x108d94#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108d9c#64)
    (fetK hI slK rlK 110 36248 0x4e284b61#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5)
      0x108d98#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108da0#64)
    (fetK hI slK rlK 111 36252 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x108d9c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108da4#64)
    (fetK hI slK rlK 112 36256 0x4e284b63#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5)
      0x108da0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108da8#64)
    (fetK hI slK rlK 113 36260 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x108da4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dac#64)
    (fetK hI slK rlK 114 36264 0x4e284b65#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5)
      0x108da8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108db0#64)
    (fetK hI slK rlK 115 36268 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x108dac#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108db4#64)
    (fetK hI slK rlK 116 36272 0x4e284b64#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5)
      0x108db0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108db8#64)
    (fetK hI slK rlK 117 36276 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x108db4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dbc#64)
    (fetK hI slK rlK 118 36280 0x4e284b62#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5)
      0x108db8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dc0#64)
    (fetK hI slK rlK 119 36284 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x108dbc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x108dc4#64)
    (fetK hI slK rlK 120 36288 0xad436d1a#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64))
      0x108dc0#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210060#64 16).1 (by decide +kernel : m1.canRead 0x210060#64 16 = true)) ((hI.mono 0x210070#64 16).1 (by decide +kernel : m1.canRead 0x210070#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dc8#64)
    (fetK hI slK rlK 121 36292 0x4e284b82#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5)
      0x108dc4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dcc#64)
    (fetK hI slK rlK 122 36296 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x108dc8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dd0#64)
    (fetK hI slK rlK 123 36300 0x4e284b83#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5)
      0x108dcc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dd4#64)
    (fetK hI slK rlK 124 36304 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x108dd0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dd8#64)
    (fetK hI slK rlK 125 36308 0x4e284b86#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5)
      0x108dd4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ddc#64)
    (fetK hI slK rlK 126 36312 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x108dd8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108de0#64)
    (fetK hI slK rlK 127 36316 0x4e284b81#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5)
      0x108ddc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108de4#64)
    (fetK hI slK rlK 128 36320 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x108de0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108de8#64)
    (fetK hI slK rlK 129 36324 0x4e284b87#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5)
      0x108de4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dec#64)
    (fetK hI slK rlK 130 36328 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x108de8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108df0#64)
    (fetK hI slK rlK 131 36332 0x4e284b85#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5)
      0x108dec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108df4#64)
    (fetK hI slK rlK 132 36336 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x108df0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108df8#64)
    (fetK hI slK rlK 133 36340 0x4e284b84#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5)
      0x108df4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108dfc#64)
    (fetK hI slK rlK 134 36344 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x108df8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg5 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108e74#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108dfc#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x108e00#64)
    (fetK hI slK rlK 135 36348 0x4e284b43#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5)
      0x108dfc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e04#64)
    (fetK hI slK rlK 136 36352 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x108e00#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e08#64)
    (fetK hI slK rlK 137 36356 0x4e284b42#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5)
      0x108e04#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e0c#64)
    (fetK hI slK rlK 138 36360 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x108e08#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e10#64)
    (fetK hI slK rlK 139 36364 0x4e284b80#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5)
      0x108e0c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e14#64)
    (fetK hI slK rlK 140 36368 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x108e10#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e18#64)
    (fetK hI slK rlK 141 36372 0x4e284b45#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5)
      0x108e14#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e1c#64)
    (fetK hI slK rlK 142 36376 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x108e18#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e20#64)
    (fetK hI slK rlK 143 36380 0x4e284b44#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5)
      0x108e1c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e24#64)
    (fetK hI slK rlK 144 36384 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x108e20#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e28#64)
    (fetK hI slK rlK 145 36388 0x4e284b41#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5)
      0x108e24#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e2c#64)
    (fetK hI slK rlK 146 36392 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x108e28#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e30#64)
    (fetK hI slK rlK 147 36396 0x4e284b40#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5)
      0x108e2c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e34#64)
    (fetK hI slK rlK 148 36400 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x108e30#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e38#64)
    (fetK hI slK rlK 149 36404 0x4e284b47#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5)
      0x108e34#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e3c#64)
    (fetK hI slK rlK 150 36408 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x108e38#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e40#64)
    (fetK hI slK rlK 151 36412 0x4e284b46#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5)
      0x108e3c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e44#64)
    (fetK hI slK rlK 152 36416 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x108e40#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e48#64)
    (fetK hI slK rlK 153 36420 0x4e284b63#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5)
      0x108e44#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e4c#64)
    (fetK hI slK rlK 154 36424 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x108e48#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e50#64)
    (fetK hI slK rlK 155 36428 0x4e284b64#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5)
      0x108e4c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e54#64)
    (fetK hI slK rlK 156 36432 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x108e50#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e58#64)
    (fetK hI slK rlK 157 36436 0x4e284b61#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5)
      0x108e54#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e5c#64)
    (fetK hI slK rlK 158 36440 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x108e58#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e60#64)
    (fetK hI slK rlK 159 36444 0x4e284b67#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5)
      0x108e5c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e64#64)
    (fetK hI slK rlK 160 36448 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x108e60#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e68#64)
    (fetK hI slK rlK 161 36452 0x4e284b65#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5)
      0x108e64#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e6c#64)
    (fetK hI slK rlK 162 36456 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x108e68#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x108e70#64)
    (fetK hI slK rlK 163 36460 0xad44691c#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64))
      0x108e6c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210080#64 16).1 (by decide +kernel : m1.canRead 0x210080#64 16 = true)) ((hI.mono 0x210090#64 16).1 (by decide +kernel : m1.canRead 0x210090#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e74#64)
    (fetK hI slK rlK 164 36464 0x4e284b66#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5)
      0x108e70#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg6 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108eec#64 r22 0x7ffeff90#64 ⟨false, true, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108e74#64 r21 0x7ffeff90#64 ⟨false, true, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x108e78#64)
    (fetK hI slK rlK 165 36468 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x108e74#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e7c#64)
    (fetK hI slK rlK 166 36472 0x4e284b62#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5)
      0x108e78#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e80#64)
    (fetK hI slK rlK 167 36476 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x108e7c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e84#64)
    (fetK hI slK rlK 168 36480 0x4e284b60#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5)
      0x108e80#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e88#64)
    (fetK hI slK rlK 169 36484 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x108e84#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x108e8c#64) (r' := r22) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 170 36488 0x8b0000a5#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0)
      0x108e88#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e90#64)
    (fetK hI slK rlK 171 36492 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x108e8c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e94#64)
    (fetK hI slK rlK 172 36496 0x4e284b86#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5)
      0x108e90#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e98#64)
    (fetK hI slK rlK 173 36500 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x108e94#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108e9c#64)
    (fetK hI slK rlK 174 36504 0x4e284b80#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5)
      0x108e98#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ea0#64)
    (fetK hI slK rlK 175 36508 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x108e9c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ea4#64)
    (fetK hI slK rlK 176 36512 0x4e284b81#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5)
      0x108ea0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ea8#64)
    (fetK hI slK rlK 177 36516 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x108ea4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108eac#64)
    (fetK hI slK rlK 178 36520 0x4e284b87#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5)
      0x108ea8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108eb0#64)
    (fetK hI slK rlK 179 36524 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x108eac#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108eb4#64)
    (fetK hI slK rlK 180 36528 0x4e284b83#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5)
      0x108eb0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108eb8#64)
    (fetK hI slK rlK 181 36532 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x108eb4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ebc#64)
    (fetK hI slK rlK 182 36536 0x4e284b85#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5)
      0x108eb8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ec0#64)
    (fetK hI slK rlK 183 36540 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x108ebc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ec4#64)
    (fetK hI slK rlK 184 36544 0x4e284b82#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5)
      0x108ec0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ec8#64)
    (fetK hI slK rlK 185 36548 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x108ec4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ecc#64)
    (fetK hI slK rlK 186 36552 0x4e284b84#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5)
      0x108ec8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ed0#64)
    (fetK hI slK rlK 187 36556 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x108ecc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ed4#64)
    (fetK hI slK rlK 188 36560 0x4e284b40#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5)
      0x108ed0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ed8#64)
    (fetK hI slK rlK 189 36564 0x4e284b41#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5)
      0x108ed4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108edc#64)
    (fetK hI slK rlK 190 36568 0x4e284b46#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5)
      0x108ed8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x108ee0#64)
    (fetK hI slK rlK 191 36572 0x3dc0291b#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64))
      0x108edc#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x2100a0#64 16).1 (by decide +kernel : m1.canRead 0x2100a0#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ee4#64)
    (fetK hI slK rlK 192 36576 0x4e284b44#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5)
      0x108ee0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ee8#64)
    (fetK hI slK rlK 193 36580 0x4e284b43#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5)
      0x108ee4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108eec#64)
    (fetK hI slK rlK 194 36584 0x4e284b42#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5)
      0x108ee8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg7 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x1098dc#64 r27 0x7ffeff90#64 ⟨false, false, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x108eec#64 r22 0x7ffeff90#64 ⟨false, true, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x108ef0#64)
    (fetK hI slK rlK 195 36588 0x4e284b45#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5)
      0x108eec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x108ef4#64)
    (fetK hI slK rlK 196 36592 0x4e284b47#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5)
      0x108ef0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x108ef8#64) (r' := r23) (sp' := 0x7ffeff90#64) (ps' := ⟨false, true, true, false⟩)
    (fetK hI slK rlK 197 36596 0x8b410c04#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3)
      0x108ef4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x108efc#64) (r' := r23) (sp' := 0x7ffeff90#64) (ps' := ⟨true, false, false, true⟩)
    (fetK hI slK rlK 198 36600 0xeb05001f#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0)
      0x108ef8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x1097c0#64) (r' := r23) (sp' := 0x7ffeff90#64) (ps' := ⟨true, false, false, true⟩)
    (fetK hI slK rlK 199 36604 0x5400462a#32
      (Arm64.Instr.bCond (Arm64.CondCode.GE) 0x00000000000008c4#64)
      0x108efc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x1097c4#64)
    (fetK hI slK rlK 760 38848 0x4ebb1f7d#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1b#5 0x03#5 0x1b#5 0x1d#5)
      0x1097c0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x1097c8#64) (r' := r24) (sp' := 0x7ffeff90#64) (ps' := ⟨true, false, false, true⟩)
    (fetK hI slK rlK 761 38852 0xcb000085#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0)
      0x1097c4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x1097cc#64) (r' := r24) (sp' := 0x7ffeff90#64) (ps' := ⟨false, false, true, false⟩)
    (fetK hI slK rlK 762 38856 0xf101c0bf#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x070#12 false)
      0x1097c8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine ldp_off (pc' := 0x1097d0#64)
    (fetK hI slK rlK 763 38860 0xad466478#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x18#5 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64))
      0x1097cc#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x2300c0#64 16).1 (by decide +kernel : m1.canRead 0x2300c0#64 16 = true)) ((hI.mono 0x2300d0#64 16).1 (by decide +kernel : m1.canRead 0x2300d0#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1097d4#64)
    (fetK hI slK rlK 764 38864 0x6e194339#32
      (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5)
      0x1097d0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x1097d8#64) (r' := r25)
    (fetK hI slK rlK 765 38868 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x1097d4#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffff80#64 16).1 (by decide +kernel : m1.canRead 0x7fffffffffffff80#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine ldp_off (pc' := 0x1097dc#64)
    (fetK hI slK rlK 766 38872 0xad445474#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x14#5 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64))
      0x1097d8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230080#64 16).1 (by decide +kernel : m1.canRead 0x230080#64 16 = true)) ((hI.mono 0x230090#64 16).1 (by decide +kernel : m1.canRead 0x230090#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1097e0#64)
    (fetK hI slK rlK 767 38876 0x6e144294#32
      (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5)
      0x1097dc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1097e4#64)
    (fetK hI slK rlK 768 38880 0x6e134270#32
      (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x10#5)
      0x1097e0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x1097e8#64)
    (fetK hI slK rlK 769 38884 0xad455c76#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x16#5 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64))
      0x1097e4#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x2300a0#64 16).1 (by decide +kernel : m1.canRead 0x2300a0#64 16 = true)) ((hI.mono 0x2300b0#64 16).1 (by decide +kernel : m1.canRead 0x2300b0#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1097ec#64)
    (fetK hI slK rlK 770 38888 0x6e1642d6#32
      (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5)
      0x1097e8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1097f0#64)
    (fetK hI slK rlK 771 38892 0x6e1742f7#32
      (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5)
      0x1097ec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1097f4#64)
    (fetK hI slK rlK 772 38896 0xce00752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1d#5 0x09#5 0x0c#5)
      0x1097f0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x1098b0#64) (r' := r25) (sp' := 0x7ffeff90#64) (ps' := ⟨false, false, true, false⟩)
    (fetK hI slK rlK 773 38900 0x540005ec#32
      (Arm64.Instr.bCond (Arm64.CondCode.GT) 0x00000000000000bc#64)
      0x1097f4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098b4#64)
    (fetK hI slK rlK 820 39088 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x1098b0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098b8#64)
    (fetK hI slK rlK 821 39092 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x1098b4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098bc#64)
    (fetK hI slK rlK 822 39096 0x6e084712#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5)
      0x1098b8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098c0#64)
    (fetK hI slK rlK 823 39100 0x0ef9e113#32
      (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5)
      0x1098bc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098c4#64)
    (fetK hI slK rlK 824 39104 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x1098c0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098c8#64)
    (fetK hI slK rlK 825 39108 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x1098c4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x1098cc#64) (r' := r26)
    (fetK hI slK rlK 826 39112 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x1098c8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffff90#64 16).1 (by decide +kernel : m1.canRead 0x7fffffffffffff90#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098d0#64)
    (fetK hI slK rlK 827 39116 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x1098cc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098d4#64)
    (fetK hI slK rlK 828 39120 0x4ef9e111#32
      (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5)
      0x1098d0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x1098d8#64) (r' := r27)
    (fetK hI slK rlK 829 39124 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x1098d4#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400000#64 16).2 (by decide +kernel : m1.canWrite 0x400000#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x1098dc#64)
    (fetK hI slK rlK 830 39128 0xce01752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x0c#5)
      0x1098d8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg8 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x109954#64 r31 0x7ffeff90#64 ⟨false, false, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x1098dc#64 r27 0x7ffeff90#64 ⟨false, false, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x1098e0#64)
    (fetK hI slK rlK 831 39132 0x0ef2e372#32
      (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5)
      0x1098dc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098e4#64)
    (fetK hI slK rlK 832 39136 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x1098e0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098e8#64)
    (fetK hI slK rlK 833 39140 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x1098e4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098ec#64)
    (fetK hI slK rlK 834 39144 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x1098e8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098f0#64)
    (fetK hI slK rlK 835 39148 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x1098ec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098f4#64)
    (fetK hI slK rlK 836 39152 0x0ef7e11a#32
      (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5)
      0x1098f0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x1098f8#64) (r' := r28)
    (fetK hI slK rlK 837 39156 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x1098f4#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffa0#64 16).1 (by decide +kernel : m1.canRead 0x7fffffffffffffa0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x1098fc#64)
    (fetK hI slK rlK 838 39160 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x1098f8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109900#64)
    (fetK hI slK rlK 839 39164 0x0ef8e37b#32
      (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5)
      0x1098fc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x109904#64) (r' := r29)
    (fetK hI slK rlK 840 39168 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x109900#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400010#64 16).2 (by decide +kernel : m1.canWrite 0x400010#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x109908#64)
    (fetK hI slK rlK 841 39172 0x4ef7e11c#32
      (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5)
      0x109904#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10990c#64)
    (fetK hI slK rlK 842 39176 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x109908#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109910#64)
    (fetK hI slK rlK 843 39180 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x10990c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109914#64)
    (fetK hI slK rlK 844 39184 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x109910#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109918#64)
    (fetK hI slK rlK 845 39188 0xce02752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x0c#5)
      0x109914#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10991c#64)
    (fetK hI slK rlK 846 39192 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x109918#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x109920#64) (r' := r30)
    (fetK hI slK rlK 847 39196 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10991c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffb0#64 16).1 (by decide +kernel : m1.canRead 0x7fffffffffffffb0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine st1_post (pc' := 0x109924#64) (r' := r31)
    (fetK hI slK rlK 848 39200 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x109920#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400020#64 16).2 (by decide +kernel : m1.canWrite 0x400020#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x109928#64)
    (fetK hI slK rlK 849 39204 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x109924#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10992c#64)
    (fetK hI slK rlK 850 39208 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x109928#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109930#64)
    (fetK hI slK rlK 851 39212 0xce03752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x0c#5)
      0x10992c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109934#64)
    (fetK hI slK rlK 852 39216 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x109930#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109938#64)
    (fetK hI slK rlK 853 39220 0x6e18077b#32
      (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5)
      0x109934#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10993c#64)
    (fetK hI slK rlK 854 39224 0x0ef6e11a#32
      (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5)
      0x109938#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109940#64)
    (fetK hI slK rlK 855 39228 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x10993c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109944#64)
    (fetK hI slK rlK 856 39232 0x4ef5e37b#32
      (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5)
      0x109940#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109948#64)
    (fetK hI slK rlK 857 39236 0x4ef6e11c#32
      (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5)
      0x109944#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10994c#64)
    (fetK hI slK rlK 858 39240 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x109948#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109950#64)
    (fetK hI slK rlK 859 39244 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x10994c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109954#64)
    (fetK hI slK rlK 860 39248 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x109950#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg9 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x1099cc#64 r35 0x7ffeff90#64 ⟨false, false, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x109954#64 r31 0x7ffeff90#64 ⟨false, false, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x109958#64)
    (fetK hI slK rlK 861 39252 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x109954#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10995c#64)
    (fetK hI slK rlK 862 39256 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x109958#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x109960#64) (r' := r32)
    (fetK hI slK rlK 863 39260 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10995c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffc0#64 16).1 (by decide +kernel : m1.canRead 0x7fffffffffffffc0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x109964#64)
    (fetK hI slK rlK 864 39264 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x109960#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109968#64)
    (fetK hI slK rlK 865 39268 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x109964#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10996c#64)
    (fetK hI slK rlK 866 39272 0x4ef4e11c#32
      (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5)
      0x109968#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109970#64)
    (fetK hI slK rlK 867 39276 0x0ef4e11a#32
      (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5)
      0x10996c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109974#64)
    (fetK hI slK rlK 868 39280 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x109970#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x109978#64) (r' := r33)
    (fetK hI slK rlK 869 39284 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x109974#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400030#64 16).2 (by decide +kernel : m1.canWrite 0x400030#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x10997c#64)
    (fetK hI slK rlK 870 39288 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x109978#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109980#64)
    (fetK hI slK rlK 871 39292 0xce04752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x0c#5)
      0x10997c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109984#64)
    (fetK hI slK rlK 872 39296 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x109980#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109988#64)
    (fetK hI slK rlK 873 39300 0x0ef5e37b#32
      (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5)
      0x109984#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10998c#64)
    (fetK hI slK rlK 874 39304 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x109988#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x109990#64) (r' := r34)
    (fetK hI slK rlK 875 39308 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x10998c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400040#64 16).2 (by decide +kernel : m1.canWrite 0x400040#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x109994#64)
    (fetK hI slK rlK 876 39312 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x109990#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109998#64)
    (fetK hI slK rlK 877 39316 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x109994#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10999c#64)
    (fetK hI slK rlK 878 39320 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x109998#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x1099a0#64)
    (fetK hI slK rlK 879 39324 0x3dc01c79#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64))
      0x10999c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230070#64 16).1 (by decide +kernel : m1.canRead 0x230070#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099a4#64)
    (fetK hI slK rlK 880 39328 0x6e194339#32
      (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5)
      0x1099a0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x1099a8#64)
    (fetK hI slK rlK 881 39332 0x3dc01878#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64))
      0x1099a4#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230060#64 16).1 (by decide +kernel : m1.canRead 0x230060#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099ac#64)
    (fetK hI slK rlK 882 39336 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x1099a8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x1099b0#64) (r' := r35)
    (fetK hI slK rlK 883 39340 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x1099ac#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffd0#64 16).1 (by decide +kernel : m1.canRead 0x7fffffffffffffd0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099b4#64)
    (fetK hI slK rlK 884 39344 0x6e18077b#32
      (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5)
      0x1099b0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099b8#64)
    (fetK hI slK rlK 885 39348 0x0ef9e11a#32
      (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5)
      0x1099b4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099bc#64)
    (fetK hI slK rlK 886 39352 0x4ef9e11c#32
      (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5)
      0x1099b8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099c0#64)
    (fetK hI slK rlK 887 39356 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x1099bc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099c4#64)
    (fetK hI slK rlK 888 39360 0xce05752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x0c#5)
      0x1099c0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099c8#64)
    (fetK hI slK rlK 889 39364 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x1099c4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099cc#64)
    (fetK hI slK rlK 890 39368 0x4ef8e37b#32
      (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5)
      0x1099c8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg10 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x109a44#64 r39 0x7ffeff90#64 ⟨false, false, true, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x1099cc#64 r35 0x7ffeff90#64 ⟨false, false, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x1099d0#64)
    (fetK hI slK rlK 891 39372 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x1099cc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099d4#64)
    (fetK hI slK rlK 892 39376 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x1099d0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099d8#64)
    (fetK hI slK rlK 893 39380 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x1099d4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x1099dc#64) (r' := r36)
    (fetK hI slK rlK 894 39384 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x1099d8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400050#64 16).2 (by decide +kernel : m1.canWrite 0x400050#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x1099e0#64)
    (fetK hI slK rlK 895 39388 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x1099dc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x1099e4#64)
    (fetK hI slK rlK 896 39392 0x3dc01477#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64))
      0x1099e0#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230050#64 16).1 (by decide +kernel : m1.canRead 0x230050#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099e8#64)
    (fetK hI slK rlK 897 39396 0x6e1742f7#32
      (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5)
      0x1099e4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099ec#64)
    (fetK hI slK rlK 898 39400 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x1099e8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099f0#64)
    (fetK hI slK rlK 899 39404 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x1099ec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099f4#64)
    (fetK hI slK rlK 900 39408 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x1099f0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099f8#64)
    (fetK hI slK rlK 901 39412 0x0ef7e11a#32
      (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5)
      0x1099f4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x1099fc#64)
    (fetK hI slK rlK 902 39416 0x4ef7e11c#32
      (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5)
      0x1099f8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a00#64)
    (fetK hI slK rlK 903 39420 0x0ef8e37b#32
      (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5)
      0x1099fc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x109a04#64) (r' := r37)
    (fetK hI slK rlK 904 39424 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x109a00#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffe0#64 16).1 (by decide +kernel : m1.canRead 0x7fffffffffffffe0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a08#64)
    (fetK hI slK rlK 905 39428 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x109a04#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a0c#64)
    (fetK hI slK rlK 906 39432 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x109a08#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a10#64)
    (fetK hI slK rlK 907 39436 0xce06752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x0c#5)
      0x109a0c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a14#64)
    (fetK hI slK rlK 908 39440 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x109a10#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x109a18#64) (r' := r38)
    (fetK hI slK rlK 909 39444 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x109a14#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400060#64 16).2 (by decide +kernel : m1.canWrite 0x400060#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x109a1c#64)
    (fetK hI slK rlK 910 39448 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x109a18#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x109a20#64)
    (fetK hI slK rlK 911 39452 0x3dc01076#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64))
      0x109a1c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230040#64 16).1 (by decide +kernel : m1.canRead 0x230040#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a24#64)
    (fetK hI slK rlK 912 39456 0x6e1642d6#32
      (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5)
      0x109a20#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a28#64)
    (fetK hI slK rlK 913 39460 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x109a24#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a2c#64)
    (fetK hI slK rlK 914 39464 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x109a28#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a30#64)
    (fetK hI slK rlK 915 39468 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x109a2c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x109a34#64) (r' := r39)
    (fetK hI slK rlK 916 39472 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x109a30#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffffffffffffff0#64 16).1 (by decide +kernel : m1.canRead 0x7ffffffffffffff0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a38#64)
    (fetK hI slK rlK 917 39476 0x4ef6e11c#32
      (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5)
      0x109a34#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a3c#64)
    (fetK hI slK rlK 918 39480 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x109a38#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a40#64)
    (fetK hI slK rlK 919 39484 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x109a3c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x109a44#64)
    (fetK hI slK rlK 920 39488 0x3dc00c75#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64))
      0x109a40#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230030#64 16).1 (by decide +kernel : m1.canRead 0x230030#64 16 = true)) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg11 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x109abc#64 r47 0x7ffeff90#64 ⟨true, false, false, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x109a44#64 r39 0x7ffeff90#64 ⟨false, false, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x109a48#64)
    (fetK hI slK rlK 921 39492 0x6e18077b#32
      (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5)
      0x109a44#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a4c#64)
    (fetK hI slK rlK 922 39496 0xce07752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x0c#5)
      0x109a48#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a50#64)
    (fetK hI slK rlK 923 39500 0x0ef6e11a#32
      (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5)
      0x109a4c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a54#64)
    (fetK hI slK rlK 924 39504 0x4ef5e37b#32
      (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5)
      0x109a50#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a58#64)
    (fetK hI slK rlK 925 39508 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x109a54#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a5c#64)
    (fetK hI slK rlK 926 39512 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x109a58#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a60#64) (r' := r40) (sp' := 0x7ffeff90#64) (ps' := ⟨false, false, true, false⟩)
    (fetK hI slK rlK 927 39516 0x92401821#32
      (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64)
      0x109a5c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a64#64) (r' := r41) (sp' := 0x7ffeff90#64) (ps' := ⟨false, false, true, false⟩)
    (fetK hI slK rlK 928 39520 0xd1020021#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false)
      0x109a60#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a68#64) (r' := r42) (sp' := 0x7ffeff90#64) (ps' := ⟨false, false, true, false⟩)
    (fetK hI slK rlK 929 39524 0xcb0103e1#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0)
      0x109a64#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a6c#64) (r' := r43) (sp' := 0x7ffeff90#64) (ps' := ⟨false, false, true, false⟩)
    (fetK hI slK rlK 930 39528 0xaa3f03e6#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0)
      0x109a68#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a70#64) (r' := r44) (sp' := 0x7ffeff90#64) (ps' := ⟨false, false, true, false⟩)
    (fetK hI slK rlK 931 39532 0x92401821#32
      (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64)
      0x109a6c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a74#64) (r' := r44) (sp' := 0x7ffeff90#64) (ps' := ⟨false, false, true, false⟩)
    (fetK hI slK rlK 932 39536 0x9ac124c6#32
      (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x01#5))
      0x109a70#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a78#64) (r' := r44) (sp' := 0x7ffeff90#64) (ps' := ⟨true, false, false, false⟩)
    (fetK hI slK rlK 933 39540 0xf101003f#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false)
      0x109a74#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a7c#64) (r' := r45) (sp' := 0x7ffeff90#64) (ps' := ⟨true, false, false, false⟩)
    (fetK hI slK rlK 934 39544 0xaa3f03e7#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0)
      0x109a78#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a80#64) (r' := r46) (sp' := 0x7ffeff90#64) (ps' := ⟨true, false, false, false⟩)
    (fetK hI slK rlK 935 39548 0x9a86b0ed#32
      (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.LT))
      0x109a7c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x109a84#64) (r' := r47) (sp' := 0x7ffeff90#64) (ps' := ⟨true, false, false, false⟩)
    (fetK hI slK rlK 936 39552 0x9a9fb0ce#32
      (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT))
      0x109a80#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a88#64)
    (fetK hI slK rlK 937 39556 0x4e181dc0#32
      (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0e#5 0x00#5)
      0x109a84#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a8c#64)
    (fetK hI slK rlK 938 39560 0x4e081da0#32
      (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0d#5 0x00#5)
      0x109a88#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x109a90#64)
    (fetK hI slK rlK 939 39564 0x3dc00874#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64))
      0x109a8c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230020#64 16).1 (by decide +kernel : m1.canRead 0x230020#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a94#64)
    (fetK hI slK rlK 940 39568 0x6e144294#32
      (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5)
      0x109a90#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ld1 (pc' := 0x109a98#64)
    (fetK hI slK rlK 941 39572 0x4c40705a#32
      (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x1a#5)
      0x109a94#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400070#64 16).1 (by decide +kernel : m1.canRead 0x400070#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109a9c#64)
    (fetK hI slK rlK 942 39576 0x4e201d29#32
      (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x09#5 0x09#5)
      0x109a98#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109aa0#64)
    (fetK hI slK rlK 943 39580 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x109a9c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109aa4#64)
    (fetK hI slK rlK 944 39584 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x109aa0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109aa8#64)
    (fetK hI slK rlK 945 39588 0x4ef4e11c#32
      (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5)
      0x109aa4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109aac#64)
    (fetK hI slK rlK 946 39592 0x6e084510#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x10#5)
      0x109aa8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ab0#64)
    (fetK hI slK rlK 947 39596 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x109aac#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ab4#64)
    (fetK hI slK rlK 948 39600 0x2e281e10#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5)
      0x109ab0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ab8#64)
    (fetK hI slK rlK 949 39604 0x6ee01f4c#32
      (Arm64.Instr.simdThreeSame true true 0x3#2 0x00#5 0x03#5 0x1a#5 0x0c#5)
      0x109ab4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109abc#64)
    (fetK hI slK rlK 950 39608 0x0ef5e210#32
      (Arm64.Instr.simdPmull false true 0x15#5 0x10#5 0x10#5)
      0x109ab8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg12 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x10fda4#64 r51 0x7fff0000#64 ⟨true, false, false, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x109abc#64 r47 0x7ffeff90#64 ⟨true, false, false, false⟩ m v) := by
  intro m v hI
  refine st1 (pc' := 0x109ac0#64)
    (fetK hI slK rlK 951 39612 0x4c00704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x0c#5)
      0x109abc#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400070#64 16).2 (by decide +kernel : m1.canWrite 0x400070#64 16 = true)) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x109ac4#64)
    (fetK hI slK rlK 952 39616 0x0ef4e11a#32
      (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5)
      0x109ac0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ac8#64)
    (fetK hI slK rlK 953 39620 0x6e301e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5)
      0x109ac4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x109acc#64)
    (fetK hI slK rlK 954 39624 0xfd400150#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64))
      0x109ac8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffd0#64 8).1 (by decide +kernel : m1.canRead 0x7ffeffd0#64 8 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ad0#64)
    (fetK hI slK rlK 955 39628 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x109acc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ad4#64)
    (fetK hI slK rlK 956 39632 0x6e331e2e#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x11#5 0x0e#5)
      0x109ad0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ad8#64)
    (fetK hI slK rlK 957 39636 0x0ef0e235#32
      (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x15#5)
      0x109ad4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109adc#64)
    (fetK hI slK rlK 958 39640 0x6e114231#32
      (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x11#5)
      0x109ad8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ae0#64)
    (fetK hI slK rlK 959 39644 0x6e2e1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x12#5 0x12#5)
      0x109adc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ae4#64)
    (fetK hI slK rlK 960 39648 0xce115652#32
      (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x12#5 0x12#5)
      0x109ae0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109ae8#64)
    (fetK hI slK rlK 961 39652 0x0ef0e251#32
      (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5)
      0x109ae4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109aec#64)
    (fetK hI slK rlK 962 39656 0x6e124252#32
      (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5)
      0x109ae8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109af0#64)
    (fetK hI slK rlK 963 39660 0xce124673#32
      (Arm64.Instr.cryptoSha3FourReg false 0x12#5 0x11#5 0x13#5 0x13#5)
      0x109aec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109af4#64)
    (fetK hI slK rlK 964 39664 0x6e134273#32
      (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5)
      0x109af0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x109af8#64)
    (fetK hI slK rlK 965 39668 0x4e200a73#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5)
      0x109af4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1 (pc' := 0x109afc#64)
    (fetK hI slK rlK 966 39672 0x4c007073#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5)
      0x109af8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230000#64 16).2 (by decide +kernel : m1.canWrite 0x230000#64 16 = true)) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x109b00#64)
    (fetK hI slK rlK 967 39676 0x6e200bde#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x1e#5)
      0x109afc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine str_off (pc' := 0x109b04#64)
    (fetK hI slK rlK 968 39680 0x3d80021e#32
      (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x1e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64))
      0x109b00#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x211000#64 16).2 (by decide +kernel : m1.canWrite 0x211000#64 16 = true)) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine pure_step (pc' := 0x109b08#64) (r' := r48) (sp' := 0x7ffeff90#64) (ps' := ⟨true, false, false, false⟩)
    (fetK hI slK rlK 969 39684 0xaa0903e0#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0)
      0x109b04#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine ldp_sp (pc' := 0x109b0c#64)
    (fetK hI slK rlK 970 39688 0x6d412fea#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64))
      0x109b08#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffa0#64 8).1 (by decide +kernel : m1.canRead 0x7ffeffa0#64 8 = true)) ((hI.mono 0x7ffeffa8#64 8).1 (by decide +kernel : m1.canRead 0x7ffeffa8#64 8 = true)) (by decide) hI (fun v => ?_)
  refine ldp_sp (pc' := 0x109b10#64)
    (fetK hI slK rlK 971 39692 0x6d4237ec#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64))
      0x109b0c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffb0#64 8).1 (by decide +kernel : m1.canRead 0x7ffeffb0#64 8 = true)) ((hI.mono 0x7ffeffb8#64 8).1 (by decide +kernel : m1.canRead 0x7ffeffb8#64 8 = true)) (by decide) hI (fun v => ?_)
  refine ldp_sp (pc' := 0x109b14#64)
    (fetK hI slK rlK 972 39696 0x6d433fee#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64))
      0x109b10#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffc0#64 8).1 (by decide +kernel : m1.canRead 0x7ffeffc0#64 8 = true)) ((hI.mono 0x7ffeffc8#64 8).1 (by decide +kernel : m1.canRead 0x7ffeffc8#64 8 = true)) (by decide) hI (fun v => ?_)
  refine ldp_sp_post (pc' := 0x109b18#64) (sp' := 0x7ffeffe0#64)
    (fetK hI slK rlK 973 39700 0x6cc527e8#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000050#64))
      0x109b14#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeff90#64 8).1 (by decide +kernel : m1.canRead 0x7ffeff90#64 8 = true)) ((hI.mono 0x7ffeff98#64 8).1 (by decide +kernel : m1.canRead 0x7ffeff98#64 8 = true)) (by decide) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd8c#64) (r' := r48) (sp' := 0x7ffeffe0#64) (ps' := ⟨true, false, false, false⟩)
    (fetK hI slK rlK 974 39704 0xd65f03c0#32
      (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5))
      0x109b18#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fd90#64) (r' := r48) (sp' := 0x7ffeffe0#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 24 64908 0xaa1303e0#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0)
      0x10fd8c#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine ld_x19 (pc' := 0x10fd94#64) (r' := r49) (fetR (toW2 hI) slW 25 64912 0xf9400bf3#32
      (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64))
      0x10fd90#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel)) (by decide +kernel) (by decide) hI (fun v => ?_)
  refine ld_fplr (pc' := 0x10fd98#64) (r' := r50) (fetR (toW2 hI) slW 26 64916 0xa8c27bfd#32
      (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64))
      0x10fd94#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel)) (by decide +kernel) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10fd9c#64)
    (fetR (toW2 hI) slW 27 64920 0xd50323bf#32
      (Arm64.Instr.hint 0x1d#7)
      0x10fd98#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fda0#64) (r' := r50) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 28 64924 0xd2800001#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0000#16 0)
      0x10fd9c#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fda4#64) (r' := r51) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 29 64928 0xd2800002#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x02#5) 0x0000#16 0)
      0x10fda0#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  exact next _ _ hI

theorem seg13 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x60000#64 r57 0x7fff0000#64 ⟨true, false, false, false⟩ m v)) :
    ∀ m v, Inv Wk m1 m → Safe Pg Wk m1 lrA
      (mkS s 0x10fda4#64 r51 0x7fff0000#64 ⟨true, false, false, false⟩ m v) := by
  intro m v hI
  refine pure_step (pc' := 0x10fda8#64) (r' := r52) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 30 64932 0xd2800003#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0000#16 0)
      0x10fda4#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fdac#64) (r' := r53) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 31 64936 0xd2800004#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x04#5) 0x0000#16 0)
      0x10fda8#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fdb0#64) (r' := r54) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 32 64940 0xd2800005#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0x0000#16 0)
      0x10fdac#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fdb4#64) (r' := r55) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 33 64944 0xd2800006#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x0000#16 0)
      0x10fdb0#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fdb8#64) (r' := r56) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 34 64948 0xd2800007#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x07#5) 0x0000#16 0)
      0x10fdb4#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fdbc#64) (r' := r57) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 35 64952 0xd2800010#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x10#5) 0x0000#16 0)
      0x10fdb8#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10fdc0#64) (r' := r57) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 36 64956 0xd2800011#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0000#16 0)
      0x10fdbc#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x60000#64) (r' := r57) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fetR (toW2 hI) slW 37 64960 0xd65f03c0#32
      (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5))
      0x10fdc0#64 (by rfl) (by decide) (by decide +kernel) (by decide) (by decide +kernel))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  exact next _ _ hI

theorem safe (s : State) (hs : s.status = .Running) :
    Safe Pg W2 M0 lrA (mkS s (pl0.base + BitVec.ofNat 64 64812) R0 spA ps0 M0 (fun _ => 0)) :=
  pre s hs (fun v => safe_switch (seg0 s hs (seg1 s hs (seg2 s hs (seg3 s hs (seg4 s hs (seg5 s hs (seg6 s hs (seg7 s hs (seg8 s hs (seg9 s hs (seg10 s hs (seg11 s hs (seg12 s hs (seg13 s hs (fun m v hI => finishK hI)))))))))))))) m1 v (Inv.refl _ _))) (fun _ => 0)

end AesGcmArmv8Dis.Gen
end

section
/-! # From the safe run to the disproof of M15 (v1)

The decrypt half of `publicOk_armv8_aes_gcm_encrypt_decrypt` is false: in the counterexample state
the contract's precondition holds, so it promises the whole GCTR output, but the run (`Gen.safe`)
returns without writing output byte 128, which still holds the complement of the expected byte. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8Dis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Fips197 Sp80038D AesGcmDebianNonvac AesGcmKdecDis

theorem region2 (i : Nat) (a : BitVec 64) (n : Nat)
    (bs : List (BitVec 8)) (hr : regs2[i]? = some (a, bs)) (hn : bs.length = n)
    (hl : lens2[i]? = some (a, n)) (h64 : n < 2 ^ 64) (hcode : Disj a n pl0.base 66656)
    (hd : ∀ r ∈ lens2.take i, Disj a n r.1 r.2) : Good_region M0 a bs := by
  have hlen : regs2.map (fun r => (r.1, r.2.length)) = lens2 := by
    unfold regs2 lens2
    rw [List.map_append, List.map_append, data_places]
    simp only [List.map_cons, List.map_nil, len_ks 16 (by omega),
      show (oB 16).length = 144 by simp [oB], show (leBytes 4 cap).length = 4 by simp [leBytes]]
    rfl
  obtain ⟨hi, hr'⟩ := List.getElem?_eq_some_iff.mp hr
  refine region_of Pg.code regs2 (regs2.take i) (regs2.drop (i + 1)) lens2 a bs n
    ?_ hn h64 (List.mem_of_getElem? hl) hcode (fun r hr2 => ?_)
  · rw [← hr', List.getElem_cons_drop, List.take_append_drop]
  · have : (r.1, r.2.length) ∈ lens2.take i := by
      rw [← hlen, ← List.map_take]; exact List.mem_map_of_mem hr2
    exact hd _ this

theorem stack_of2 (s : State) (hs : s.sp = spA) :
    ((spA - 112#64) ↦ₛ List.replicate 112 0) ⊢ stackFrame s 112 := by
  have h := bytes_entails_memRegion (spA - 112#64) (List.replicate 112 0)
  rw [List.length_replicate] at h
  unfold stackFrame
  rw [hs]
  exact h

theorem armcapRes_pl0 : armcapRes pl0 cap = (capA ↦ᵣ leBytes 4 cap) := by
  have h : gotDirect pl0 (armcapSites.headD 0) = true := by decide +kernel
  have e : pl0.ρ "OPENSSL_armcap_P" = capA := by decide +kernel
  unfold armcapRes
  rw [h, e]
  rfl

theorem disproof_dec : ¬ publicOk "armv8_aes_gcm_decrypt" (armv8GcmSpec false) := by
  intro h
  let sb : State := { (default : State) with status := .Running }
  let s0 : State := mkS sb (pl0.base + BitVec.ofNat 64 64812) R0 spA ps0 M0 (fun _ => 0)
  obtain ⟨a, b, c, d, hdr, hdi⟩ := dataInit_eq
  have hpl := data_places
  rw [hdr] at hpl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hpl
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hpl
  have reg7 : ∀ (i : Nat) (x : BitVec 64 × List (BitVec 8)), dataRegs[i]? = some x →
      regs2[7 + i]? = some x := by
    intro i x hx
    have hi : i < 4 := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      rw [hdr] at this; simpa using this
    unfold regs2
    rw [List.append_assoc, List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, show 7 + i - 7 = i by omega]
    rw [List.getElem?_append_left (by rw [hdr]; simpa using hi)]
    exact hx
  have Ra : Good_region M0 a.1 a.2 :=
    region2 7 a.1 48 a.2 (reg7 0 a (by rw [hdr]; rfl)) a2 (by rw [a1]; rfl) (by omega)
      (by rw [a1]; decide +kernel) (by rw [a1]; decide +kernel)
  have Rb : Good_region M0 b.1 b.2 :=
    region2 8 b.1 25 b.2 (reg7 1 b (by rw [hdr]; rfl)) b2 (by rw [b1]; rfl) (by omega)
      (by rw [b1]; decide +kernel) (by rw [b1]; decide +kernel)
  have Rc : Good_region M0 c.1 c.2 :=
    region2 9 c.1 128 c.2 (reg7 2 c (by rw [hdr]; rfl)) c2 (by rw [c1]; rfl) (by omega)
      (by rw [c1]; decide +kernel) (by rw [c1]; decide +kernel)
  have Rd : Good_region M0 d.1 d.2 :=
    region2 10 d.1 96 d.2 (reg7 3 d (by rw [hdr]; rfl)) d2 (by rw [d1]; rfl) (by omega)
      (by rw [d1]; decide +kernel) (by rw [d1]; decide +kernel)
  have hox : (oB 16).length = 144 := by simp [oB]
  have hxx : xB.length = 144 := by simp [xB]
  have hcl : (leBytes 4 cap).length = 4 := by simp [leBytes]
  have R0' : Good_region M0 inA xB :=
    region2 0 inA 144 xB rfl hxx rfl (by omega) (by decide +kernel) (by decide +kernel)
  have R1 : Good_region M0 outA (oB 16) :=
    region2 1 outA 144 (oB 16) rfl hox rfl (by omega) (by decide +kernel) (by decide +kernel)
  have R2 : Good_region M0 keyA (ksB 16) :=
    region2 2 keyA 244 (ksB 16) rfl (len_ks 16 (by omega)) rfl (by omega) (by decide +kernel)
      (by decide +kernel)
  have R3 : Good_region M0 xiA xiB :=
    region2 3 xiA 16 xiB rfl (by decide) rfl (by omega) (by decide +kernel) (by decide +kernel)
  have R4 : Good_region M0 htA htB :=
    region2 4 htA 192 htB rfl (by decide +kernel) rfl (by omega) (by decide +kernel)
      (by decide +kernel)
  have R5 : Good_region M0 ivA ivB :=
    region2 5 ivA 16 ivB rfl (by decide) rfl (by omega) (by decide +kernel) (by decide +kernel)
  have R6 : Good_region M0 (spA - 112#64) (List.replicate 112 0) :=
    region2 6 (spA - 112#64) 112 _ rfl (by simp) rfl (by omega) (by decide +kernel)
      (by decide +kernel)
  have hcapr : regs2[11]? = some (capA, leBytes 4 cap) := by
    have hl : ([(inA, xB), (outA, oB 16), (keyA, ksB 16), (xiA, xiB), (htA, htB), (ivA, ivB),
        (spA - 112#64, List.replicate 112 0)] ++ dataRegs).length = 11 := by
      rw [List.length_append, hdr]; rfl
    unfold regs2
    rw [List.getElem?_append_right (by rw [hl]), hl]
    rfl
  have R11 : Good_region M0 capA (leBytes 4 cap) :=
    region2 11 capA 4 _ hcapr hcl rfl (by omega) (by decide +kernel) (by decide +kernel)
  let L : List Piece :=
    [⟨inA ↦ₛ xB, inA, 144, false⟩, ⟨outA ↦ₛ oB 16, outA, 144, false⟩,
     ⟨keyA ↦ₛ ksB 16, keyA, 244, false⟩, ⟨xiA ↦ₛ xiB, xiA, 16, false⟩,
     ⟨htA ↦ₛ htB, htA, 192, false⟩, ⟨ivA ↦ₛ ivB, ivA, 16, false⟩,
     ⟨stackFrame s0 112, spA - 112#64, 112, false⟩,
     ⟨a.1 ↦ᵣ a.2, a.1, 48, true⟩, ⟨b.1 ↦ᵣ b.2, b.1, 25, true⟩, ⟨c.1 ↦ᵣ c.2, c.1, 128, true⟩,
     ⟨d.1 ↦ₛ d.2, d.1, 96, false⟩, ⟨capA ↦ᵣ leBytes 4 cap, capA, 4, true⟩]
  have prw : ∀ (x : BitVec 64) (bs : List (BitVec 8)) (n : Nat), Good_region M0 x bs →
      bs.length = n → Piece.Ok M0 ⟨x ↦ₛ bs, x, n, false⟩ := by
    intro x bs n g e; subst e; exact piece_rw g
  have pro : ∀ (x : BitVec 64) (bs : List (BitVec 8)) (n : Nat), Good_region M0 x bs →
      bs.length = n → Piece.Ok M0 ⟨x ↦ᵣ bs, x, n, true⟩ := by
    intro x bs n g e; subst e; exact piece_ro g
  have hstk : Piece.Ok M0 ⟨stackFrame s0 112, spA - 112#64, 112, false⟩ := by
    obtain ⟨h1, h2⟩ := prw _ _ 112 R6 (by simp)
    exact ⟨SepProp.entails_iff.mp (stack_of2 s0 rfl) _ h1, h2⟩
  have hok : ∀ p ∈ L, p.Ok M0 := by
    intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prw _ _ _ R0' hxx
    · exact prw _ _ _ R1 hox
    · exact prw _ _ _ R2 (len_ks 16 (by omega))
    · exact prw _ _ _ R3 (by decide)
    · exact prw _ _ _ R4 (by decide +kernel)
    · exact prw _ _ _ R5 (by decide)
    · exact hstk
    · exact pro _ _ _ Ra a2
    · exact pro _ _ _ Rb b2
    · exact pro _ _ _ Rc c2
    · exact prw _ _ _ Rd d2
    · exact pro _ _ _ R11 hcl
  have hpw : L.Pairwise (fun p q => Disj p.a p.n q.a q.n) := by
    have : (L.map fun p => (p.a, p.n)) = lens2 := by
      simp only [L, List.map_cons, List.map_nil, a1, b1, c1, d1, lens2]
    have h2 : lens2.Pairwise (fun p q => Disj p.1 p.2 q.1 q.2) := by decide +kernel
    rw [← this, List.pairwise_map] at h2
    exact h2
  obtain ⟨hp, hh, hm, _⟩ := all_sat M0 L hok hpw
  have hsat : M0 ⊨ conj L := SepProp.satisfies_iff.mpr ⟨hp, hh, hm⟩
  have hbulk : BulkOk 0 (gB 16) := by
    refine ⟨ksOk 16 (by omega), Or.inl rfl, by simp [xB], by simp [xB], by simp [oB, xB],
      by simp [xiB], by simp [ivB]⟩
  have hcap : CapOk cap := by unfold CapOk cap; decide
  have hpre : s0.mem ⊨ (withData pl0 (armv8GcmSpec false pl0)).pre G2 s0 ∗ SepProp.emp := by
    have e : (withData pl0 (armv8GcmSpec false pl0)).pre G2 s0 ∗ SepProp.emp =
        (⌜BulkOk 0 (gB 16) ∧ (gB 16).input.length = 16 * ((s0.readReg64 .x2).toNat / 16) ∧
          CapOk cap⌝ ∗ conj L) := by
      have x0 : s0.readReg64 .x0 = inA := rfl
      have x1 : s0.readReg64 .x1 = outA := rfl
      have x3 : s0.readReg64 .x3 = keyA := rfl
      have x4 : s0.readReg64 .x4 = ivA := rfl
      have x5 : s0.readReg64 .x5 = xiA := rfl
      have x32 : xiA + 32#64 = htA := by decide
      have eh : htable 0 = htB := rfl
      simp only [withData, armv8GcmSpec, bulkMem, G2, gB, ioPre, bytesIn, Bool.false_eq_true,
        if_false, x0, x1, x3, x4, x5, x32, eh, hdi, armcapRes_pl0, conj, L, List.foldr_cons,
        List.foldr_nil, sepConj_emp, sepConj_assoc]
      ac_rfl
    rw [e]
    refine sat_pure_sep.mpr ⟨⟨hbulk, ?_, hcap⟩, hsat⟩
    show xB.length = 16 * ((144#64 : BitVec 64).toNat / 16)
    rw [hxx]; rfl
  have hsym : lookup "armv8_aes_gcm_decrypt" opensslDebianAesGcmText.symbols = some 64812 := by
    unfold opensslDebianAesGcmText; decide +kernel
  have hrun := h.2.2 pl0 hooks0 envOk G2 SepProp.emp s0
    (by rw [AesGcmKdecDis.fnAddr_of hsym]; rfl) rfl hpre (show ((spA &&& 0b1111#64) == 0#64) = true by decide)
  obtain ⟨sf, hst, hout⟩ := hrun code_loaded2
  rcases hout with ⟨hret, _, hpost⟩ | ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩
  rotate_left
  · exact (sat_pure_sep.mp hf).1
  · exact (sat_pure_sep.mp hf).1
  · exact (sat_pure_sep.mp hf).1
  obtain ⟨hpc, _, hr⟩ := hret
  have hI : Inv W2 M0 sf.mem := Gen.safe sb rfl sf hst hr (by rw [hpc]; rfl)
  obtain ⟨F, hF⟩ : ∃ F : SepProp, sf.mem ⊨ (outA ↦ₛ yB 16) ∗ F := by
    have e : ∃ F : SepProp, (withData pl0 (armv8GcmSpec false pl0)).post G2 s0 sf ∗ SepProp.emp =
        ((outA ↦ₛ yB 16) ∗ F) := by
      refine ⟨⌜(sf.readReg64 .x0).toNat = (gB 16).input.length⌝ ∗ (inA ↦ₛ xB) ∗
        (xiA ↦ₛ ghashFrom 0 xiB xB) ∗ (htA ↦ₛ htB) ∗
        (ivA ↦ₛ bytesOfBlock (incN (xB.length / 16) (blockOfBytes ivB))) ∗ (keyA ↦ₛ ksB 16) ∗
        armcapRes pl0 cap ∗ stackFrame s0 112 ∗ opensslDebianAesGcmLib.dataInit pl0, ?_⟩
      have ey : gctr (keyB 16) (blockOfBytes ivB) xB = yB 16 := rfl
      have x0 : s0.readReg64 .x0 = inA := rfl
      have x1 : s0.readReg64 .x1 = outA := rfl
      have x3 : s0.readReg64 .x3 = keyA := rfl
      have x4 : s0.readReg64 .x4 = ivA := rfl
      have x5 : s0.readReg64 .x5 = xiA := rfl
      have x32 : xiA + 32#64 = htA := by decide
      have eh : htable 0 = htB := rfl
      simp only [withData, armv8GcmSpec, bulkMemPost, G2, gB, ioPost, bytesIn, Bool.false_eq_true,
        if_false, ey, sepConj_emp, sepConj_assoc, BulkGhost.input, x0, x1, x3, x4, x5, x32, eh]
      ac_rfl
    obtain ⟨F, e⟩ := e
    exact ⟨F, e ▸ hpost⟩
  have hy := len_y 16 (by omega)
  have h1 := (sat_bytes_read hF 128 (by omega)).1
  have h2 : sf.mem.read8 (outA + BitVec.ofNat 64 128) =
      M0.read8 (outA + BitVec.ofNat 64 128) := by
    unfold Memory.read8
    rw [hI.frame _ (by decide +kernel)]
  rw [h2, R1.bytes 128 (by omega)] at h1
  have h3 : (oB 16)[128]'(by omega) = ~~~((yB 16)[128]'(by omega)) := by
    simp only [oB, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [h3] at h1
  have ne : ∀ z : BitVec 8, ~~~z ≠ z := by decide +kernel
  exact ne _ h1

/-- M15 (v1) is false. -/
theorem disproof :
    ¬ (publicOk "armv8_aes_gcm_encrypt" (armv8GcmSpec true) ∧
      publicOk "armv8_aes_gcm_decrypt" (armv8GcmSpec false)) :=
  fun h => disproof_dec h.2

end AesGcmArmv8Dis
end

open AesGcmDebian in
theorem solution :
    ¬ (publicOk "armv8_aes_gcm_encrypt" (armv8GcmSpec true) ∧
      publicOk "armv8_aes_gcm_decrypt" (armv8GcmSpec false)) :=
  AesGcmArmv8Dis.disproof
