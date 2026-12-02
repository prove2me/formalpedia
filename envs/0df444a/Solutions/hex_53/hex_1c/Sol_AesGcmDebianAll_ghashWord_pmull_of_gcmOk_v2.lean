-- Prove2me | solution 1 for AesGcmDebianAll.ghashWord_pmull_of_gcmOk_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T10:52:13.372998+00:00
-- url     : https://prove2.me/submissions/657c62a5-0c4c-4f1f-b4e8-5050eeed32ed

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns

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

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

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
end

section
section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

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
/-! # The negative-run kit

`Bad cpu p s`: no run of `p` on `cpu` from `s` reaches a `Good` state, i.e. a running state at a
misaligned program counter with `w0 = 0`. The return address of the hypothetical call is chosen
misaligned, so every outcome of the contract is `Good`. -/

set_option autoImplicit false

namespace AesGcmPmullV2

open Arm64 Arm64.Obj AesGcmAllFw

/-- A running state at a misaligned pc with `w0 = 0`. -/
def Good (s : State) : Prop :=
  s.status = .Running ∧ s.pc.toNat % 4 ≠ 0 ∧ s.readReg32 .x0 = 0#32

/-- No run from `s` reaches a `Good` state. -/
def Bad (cpu : V2.Cpu) (p : Program) (s : State) : Prop :=
  ∀ sf, V2.Steps V2.isa cpu p s sf → ¬ Good sf

variable {cpu : V2.Cpu} {p : Program}

theorem step_running {s t : State} (h : V2.Step V2.isa cpu p s t) : s.status = .Running := by
  cases h <;> assumption

theorem bad_of_status {s : State} (h : s.status ≠ .Running) : Bad cpu p s := by
  intro sf hs
  cases hs with
  | refl => exact fun hg => h hg.1
  | step h1 _ => exact absurd (step_running h1) h

theorem bad_intro {s : State} (hg : ¬ Good s) (h : ∀ t, V2.Step V2.isa cpu p s t → Bad cpu p t) :
    Bad cpu p s := by
  intro sf hs
  cases hs with
  | refl => exact hg
  | step h1 h2 => exact h _ h1 _ h2

theorem fetch_aligned {m : Memory} {pc : BitVec 64} {i : Instr} (h : p.fetchMem m pc = some i) :
    pc.toNat % 4 = 0 := by
  unfold Program.fetchMem at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i h2; exact Classical.not_not.mp h2

theorem fetch_noext {m : Memory} {pc : BitVec 64} {i : Instr} (h : p.fetchMem m pc = some i) :
    p.externAt? pc = none := by
  unfold Program.fetchMem at h
  split at h
  · simp at h
  · rename_i h1; simpa using h1

theorem not_good_of_fetch {s : State} {i : Instr} (h : p.fetchMem s.mem s.pc = some i) : ¬ Good s :=
  fun hg => hg.2.1 (fetch_aligned h)

/-- One instruction that is not gated off. -/
theorem bad_exec {s : State} {i : Instr} (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Bad cpu p (execInstWithSvc (evalSvc p.svc) i s)) : Bad cpu p s := by
  refine bad_intro (not_good_of_fetch hf) fun t ht => ?_
  have hf2 := fetchMem_of_v1' hf
  have hx := fetch_noext hf
  cases ht with
  | exec hrun h_fetch =>
    rw [hf2] at h_fetch
    cases h_fetch
    have e : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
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
    rw [e]; exact h
  | halt_unmapped _ h_fetch _ => rw [hf2] at h_fetch; cases h_fetch
  | externHook _ h_ext _ _ => rw [hx] at h_ext; cases h_ext
  | extern_fault _ h_ext _ => rw [hx] at h_ext; cases h_ext

/-- An instruction the CPU lacks: `SIGILL`. -/
theorem bad_sigill {s : State} {i : Instr} (hf : p.fetchMem s.mem s.pc = some i)
    (hreq : cpu.hasAll (V2.baseReqs i) = false) : Bad cpu p s := by
  refine bad_intro (not_good_of_fetch hf) fun t ht => ?_
  have hf2 := fetchMem_of_v1' hf
  have hx := fetch_noext hf
  cases ht with
  | exec hrun h_fetch =>
    rw [hf2] at h_fetch
    cases h_fetch
    have e : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = V2.sigill s := by
      have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = false := hreq
      simp only [V2.execDecoded, hall]
      rfl
    rw [e]
    exact bad_of_status (by simp [V2.sigill])
  | halt_unmapped _ h_fetch _ => rw [hf2] at h_fetch; cases h_fetch
  | externHook _ h_ext _ _ => rw [hx] at h_ext; cases h_ext
  | extern_fault _ h_ext _ => rw [hx] at h_ext; cases h_ext

/-- Nothing to fetch and no hook: the run halts. -/
theorem bad_halt {s : State} (hg : ¬ Good s) (hx : p.externAt? s.pc = none)
    (hal : s.pc.toNat % 4 ≠ 0) : Bad cpu p s := by
  have hf : V2.fetchMem V2.isa p s.mem s.pc = none := by
    simp [V2.fetchMem, hx, hal]
  refine bad_intro hg fun t ht => ?_
  cases ht with
  | exec hrun h_fetch => rw [hf] at h_fetch; cases h_fetch
  | halt_unmapped _ _ _ => exact bad_of_status (by simp)
  | externHook _ h_ext _ _ => rw [hx] at h_ext; cases h_ext
  | extern_fault _ h_ext _ => rw [hx] at h_ext; cases h_ext

/-! ## On abstract states `mkS` -/

section
variable {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128}

/-- One instruction on `mkS …`; the code stays loaded. -/
theorem Bad.mk {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Bad cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)))
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Bad cpu p (mkS s0 pc r sp ps m v) := by
  have hst : Step p (mkS s0 pc r sp ps m v)
      (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) := Step.exec hrun hf
  exact bad_exec hf hg (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

/-- A faulting instruction. -/
theorem Bad.fault {i : Instr} (hf : p.fetchMem m pc = some i)
    (hs : (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).status ≠ .Running)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Bad cpu p (mkS s0 pc r sp ps m v) :=
  bad_exec hf hg (bad_of_status hs)

theorem Bad.sigill {i : Instr} (hf : p.fetchMem m pc = some i)
    (hreq : cpu.hasAll (V2.baseReqs i) = false) : Bad cpu p (mkS s0 pc r sp ps m v) :=
  bad_sigill (s := mkS s0 pc r sp ps m v) hf hreq

end

end AesGcmPmullV2

end
end

section
section
/-! The capabilities this proof assumes of the CPU, as an instance. -/

set_option autoImplicit false

namespace AesGcmGhAllX

open Arm64 AesGcmAllFw

class HasBits (cpu : Arm64.V2.Cpu) : Prop where
  h : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu

end AesGcmGhAllX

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
/-! # The instruction at each address of `gcm_init_v8` and `gcm_ghash_v8` (generated) -/

set_option maxRecDepth 100000
set_option autoImplicit false

namespace AesGcmGhAllX

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

end

theorem sl_ghash : Slice 0x3820 [0xd503245f#32, 0xf101007f#32, 0x54000b42#32, 0x4c407c00#32, 0xf1008063#32, 0xd280020c#32, 0x4cdfac34#32, 0x4f07e433#32, 0x4c407c36#32, 0x9a8c03ec#32, 0x6e004000#32, 0x4cdf7c50#32, 0x4f795673#32, 0x4e200a10#32, 0x4e200800#32, 0x6e104203#32, 0x54000683#32, 0x4ccc7c51#32, 0x4e200a31#32, 0x6e114227#32, 0x6e201c63#32, 0x0ee7e284#32, 0x6e271e31#32, 0x4ee7e286#32, 0x14000004#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0x6e034072#32, 0xf1008063#32, 0x0ee3e2c0#32, 0x9a8c33ec#32, 0x0ef1e2a5#32, 0x6e231e52#32, 0x4ee3e2c2#32, 0x6e241c00#32, 0x4ef2e2a1#32, 0x4ccc7c50#32, 0x6e261c42#32, 0x9a8c03ec#32, 0x6e251c21#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x4ccc7c51#32, 0x4e200a10#32, 0x6e321c21#32, 0x0ef3e012#32, 0x4e200a31#32, 0x6e084422#32, 0x6e180401#32, 0x6e114227#32, 0x6e104203#32, 0x6e321c20#32, 0x0ee7e284#32, 0x6e221c63#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e321c63#32, 0x6e271e31#32, 0x6e201c63#32, 0x4ee7e286#32, 0x54fffbc2#32, 0x6e321c42#32, 0x6e104203#32, 0xb1008063#32, 0x6e221c00#32, 0x54000280#32, 0x6e004012#32, 0x6e201c63#32, 0x6e321e11#32, 0x0ee3e280#32, 0x6e231e31#32, 0x4ee3e282#32, 0x0ef1e2a1#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x6e321c21#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x4e200800#32, 0x6e004000#32, 0x4c007c00#32, 0xd65f03c0#32, 0xd503201f#32, 0x4c407c00#32, 0x4cdf6c34#32, 0x4f07e433#32, 0x4c406c3a#32, 0x4f795673#32, 0x4cdf2c44#32, 0x4e200800#32, 0x4e2008a5#32, 0x4e2008c6#32, 0x4e2008e7#32, 0x4e200884#32, 0x6e0740f9#32, 0x6e0640d8#32, 0x6e0540b7#32, 0x0ef9e29d#32, 0x6e391ce7#32, 0x4ef9e29f#32, 0x0ee7e2be#32, 0x0ef8e2d0#32, 0x6e381cc6#32, 0x4ef8e2d8#32, 0x4ee6e2a6#32, 0x6e301fbd#32, 0x6e381fff#32, 0x6e261fde#32, 0x0ef7e347#32, 0x6e371ca5#32, 0x4ef7e357#32, 0x0ee5e365#32, 0x6e271fbd#32, 0x6e371fff#32, 0x6e251fde#32, 0xf1020063#32, 0x540006a3#32, 0x14000002#32, 0xd503201f#32, 0x6e201c90#32, 0x4cdf2c44#32, 0x6e104203#32, 0x4e2008a5#32, 0x4e2008c6#32, 0x4e2008e7#32, 0x4e200884#32, 0x0ee3e380#32, 0x6e231e10#32, 0x4ee3e382#32, 0x6e0740f9#32, 0x4ef0e361#32, 0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e0640d8#32, 0x6e3e1c21#32, 0x6e0540b7#32, 0x6e024011#32, 0x6e221c12#32, 0x0ef9e29d#32, 0x6e391ce7#32, 0x6e311c21#32, 0x4ef9e29f#32, 0x6e321c21#32, 0x0ee7e2be#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x0ef8e2d0#32, 0x6e381cc6#32, 0x4ef8e2d8#32, 0x6e321c20#32, 0x4ee6e2a6#32, 0x6e301fbd#32, 0x6e381fff#32, 0x6e261fde#32, 0x6e004012#32, 0x0ef3e000#32, 0x0ef7e347#32, 0x6e371ca5#32, 0x6e221e52#32, 0x4ef7e357#32, 0x0ee5e365#32, 0x6e321c00#32, 0x6e271fbd#32, 0x6e371fff#32, 0x6e004000#32, 0x6e251fde#32, 0xf1010063#32, 0x54fff9e2#32, 0x6e201c90#32, 0x6e104203#32, 0x0ee3e380#32, 0x6e231e10#32, 0x4ee3e382#32, 0x4ef0e361#32, 0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e3e1c21#32, 0xb1010063#32, 0x54000c20#32, 0xf100807f#32, 0x54000943#32, 0x54000520#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x4c406c44#32, 0x6e321c21#32, 0x4e2008a5#32, 0x4e2008c6#32, 0x4e200884#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e0640d8#32, 0x6e0540b7#32, 0x6e321c20#32, 0x0ef8e29d#32, 0x6e381cc6#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x4ef8e29f#32, 0x0ee6e2be#32, 0x6e321c00#32, 0x0ef7e2c7#32, 0x6e371ca5#32, 0x6e004000#32, 0x4ef7e2d7#32, 0x6e201c90#32, 0x4ee5e2a5#32, 0x6e104203#32, 0x6e271fbd#32, 0x6e371fff#32, 0x6e251fde#32, 0x0ee3e340#32, 0x6e231e10#32, 0x4ee3e342#32, 0x0ef0e361#32, 0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e3e1c21#32, 0x14000036#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x4c40ac44#32, 0x6e321c21#32, 0x4e2008a5#32, 0x4e200884#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e0540b7#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x6e004000#32, 0x0ef7e29d#32, 0x6e371ca5#32, 0x6e201c90#32, 0x6e104203#32, 0x4ef7e29f#32, 0x0ee5e2be#32, 0x0ee3e2c0#32, 0x6e231e10#32, 0x4ee3e2c2#32, 0x4ef0e2a1#32, 0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e3e1c21#32, 0x14000017#32, 0xd503201f#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x4c407c44#32, 0x6e321c21#32, 0x4e200884#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x6e004000#32, 0x6e201c90#32, 0x6e104203#32, 0x0ee3e280#32, 0x6e231e10#32, 0x4ee3e282#32, 0x0ef0e2a1#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x6e321c21#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x6e004000#32, 0x4e200800#32, 0x4c007c00#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem nr_ghash : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < 0x3820 ∨ 0x3820 + 1204 ≤ r.off)) = true := by
  unfold opensslDebianAesGcmAllText; decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

theorem f_3820 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3820) =
    some (Arm64.Instr.hint 0x22#7) :=
  fetch_slice hP hCL sl_ghash 0 0x3820 (w := 0xd503245f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3824 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3824) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) 0x040#12 false) :=
  fetch_slice hP hCL sl_ghash 1 0x3824 (w := 0xf101007f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3828 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3828) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000168#64) :=
  fetch_slice hP hCL sl_ghash 2 0x3828 (w := 0x54000b42#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_382c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x382c) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 3 0x382c (w := 0x4c407c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3830 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3830) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 0x020#12 false) :=
  fetch_slice hP hCL sl_ghash 4 0x3830 (w := 0xf1008063#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3834 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3834) =
    some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x0010#16 0) :=
  fetch_slice hP hCL sl_ghash 5 0x3834 (w := 0xd280020c#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3838 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3838) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 2 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) :=
  fetch_slice hP hCL sl_ghash 6 0x3838 (w := 0x4cdfac34#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_383c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x383c) =
    some (Arm64.Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5) :=
  fetch_slice hP hCL sl_ghash 7 0x383c (w := 0x4f07e433#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3840 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3840) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x01#5) false 0x00#5 0x16#5) :=
  fetch_slice hP hCL sl_ghash 8 0x3840 (w := 0x4c407c36#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3844 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3844) =
    some (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0c#5) (Arm64.CondCode.EQ)) :=
  fetch_slice hP hCL sl_ghash 9 0x3844 (w := 0x9a8c03ec#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3848 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3848) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 10 0x3848 (w := 0x6e004000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_384c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x384c) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 11 0x384c (w := 0x4cdf7c50#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3850 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3850) =
    some (Arm64.Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl_ghash 12 0x3850 (w := 0x4f795673#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3854 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3854) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 13 0x3854 (w := 0x4e200a10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3858 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3858) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 14 0x3858 (w := 0x4e200800#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_385c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x385c) =
    some (Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 15 0x385c (w := 0x6e104203#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3860 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3860) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x00000000000000d0#64) :=
  fetch_slice hP hCL sl_ghash 16 0x3860 (w := 0x54000683#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3864 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3864) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x0c#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 17 0x3864 (w := 0x4ccc7c51#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3868 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3868) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 18 0x3868 (w := 0x4e200a31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_386c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x386c) =
    some (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 19 0x386c (w := 0x6e114227#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3870 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3870) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 20 0x3870 (w := 0x6e201c63#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3874 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3874) =
    some (Arm64.Instr.simdPmull false true 0x07#5 0x14#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 21 0x3874 (w := 0x0ee7e284#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3930 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3930) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 68 0x3930 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3934 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3934) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 69 0x3934 (w := 0x6e201c63#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3938 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3938) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x10#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 70 0x3938 (w := 0x6e321e11#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_393c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x393c) =
    some (Arm64.Instr.simdPmull false true 0x03#5 0x14#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 71 0x393c (w := 0x0ee3e280#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3990 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3990) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 92 0x3990 (w := 0x4c407c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3994 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3994) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 3 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) :=
  fetch_slice hP hCL sl_ghash 93 0x3994 (w := 0x4cdf6c34#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3998 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3998) =
    some (Arm64.Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5) :=
  fetch_slice hP hCL sl_ghash 94 0x3998 (w := 0x4f07e433#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_399c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x399c) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 3 (Arm64.Reg.gpr 0x01#5) false 0x00#5 0x1a#5) :=
  fetch_slice hP hCL sl_ghash 95 0x399c (w := 0x4c406c3a#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39a0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39a0) =
    some (Arm64.Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl_ghash 96 0x39a0 (w := 0x4f795673#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39a4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39a4) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 4 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 97 0x39a4 (w := 0x4cdf2c44#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39a8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39a8) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 98 0x39a8 (w := 0x4e200800#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39ac : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39ac) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 99 0x39ac (w := 0x4e2008a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39b0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39b0) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 100 0x39b0 (w := 0x4e2008c6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39b4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39b4) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 101 0x39b4 (w := 0x4e2008e7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39b8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39b8) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 102 0x39b8 (w := 0x4e200884#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39bc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39bc) =
    some (Arm64.Instr.simdExt true 0x07#5 0x8#4 0x07#5 0x19#5) :=
  fetch_slice hP hCL sl_ghash 103 0x39bc (w := 0x6e0740f9#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39c0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39c0) =
    some (Arm64.Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5) :=
  fetch_slice hP hCL sl_ghash 104 0x39c0 (w := 0x6e0640d8#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39c4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39c4) =
    some (Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5) :=
  fetch_slice hP hCL sl_ghash 105 0x39c4 (w := 0x6e0540b7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39c8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39c8) =
    some (Arm64.Instr.simdPmull false true 0x19#5 0x14#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 106 0x39c8 (w := 0x0ef9e29d#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

end

end AesGcmGhAllX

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

theorem ex_stp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (r n + off) (r a)).write64 (r n + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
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

theorem ex_strb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + off) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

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

theorem ex_orr_imm_xzr (d : BitVec 5) (hd : d ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ORR (.gpr d) .xzr mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d mask) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd]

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
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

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

/-- `REV64 Vd.16B`. -/
def rev64 (v : BitVec 128) : BitVec 128 := revD (v.extractLsb' 64 64) ++ revD (v.truncate 64)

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

/-- `EOR Vd.16B, Vn.16B, Vm.16B`. -/
theorem ex_veor (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 k 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n ^^^ v k)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #i`. -/
theorem ex_ext (d n k : BitVec 5) (i : BitVec 4) :
    execInstWithSvc svc (.simdExt true k i n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd v d (((v k ++ v n) >>> (i.toNat * 8)).truncate 128)) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp [execInstWithSvc]

/-- `REV64 Vd.16B, Vn.16B`. -/
theorem ex_rev64 (d n : BitVec 5) :
    execInstWithSvc svc (.simdTwoRegMisc true false 0#2 0#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (rev64 (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ld1_1 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) false k t) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_1_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 16#64)) sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_2_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 32 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 2 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 32#64)) sp ps m
        (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_3_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 3 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 48#64)) sp ps m
        (upd (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) (t + 1#5 + 1#5)
          (m.read128 (r n + 16#64 + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_4_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 64 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 4 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 64#64)) sp ps m
        (upd (upd (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64)))
          (t + 1#5 + 1#5) (m.read128 (r n + 16#64 + 16#64))) (t + 1#5 + 1#5 + 1#5)
          (m.read128 (r n + 16#64 + 16#64 + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

end exec

end AesGcmAllFw

end
end

section
section
/-! # Instruction lemmas of `gcm_init_v8` / `gcm_ghash_v8` that the framework lacks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmAllFw

def eE1 : BitVec 128 := 0xe1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1#128

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_movi :
    execInstWithSvc svc (.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v 0x13#5 eE1) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

theorem ex_ld1_1_postr (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) true k t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + r k)) sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc, hk, Reg.fromZRBits]

theorem ex_ld1_3 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 3 (.gpr n) false k t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) (t + 1#5 + 1#5)
          (m.read128 (r n + 16#64 + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_csel_xzr (c : CondCode) (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr k) c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps then 0#64 else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, h, hd, hk]

end exec

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open Arm64 Arm64.Obj AesGcmAllFw

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open Arm64 Arm64.Obj AesGcmAllFw

section
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end

end AesGcmGhAllX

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

/-! ## Calls -/

/-! ## Hooks -/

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
/-! # Helpers for the `gcm128.c` proofs (prover A): stack cells, fields, extra instructions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

/-! ## Stack cells (copied from `AesGcmDebianUpdate/Sep`) -/


/-! ## Stores to pairs of cells -/


/-! ## Little-endian fields and slices -/

/-! ## Carving a slice out of owned bytes -/


/-! ## Narrow stores -/

/-! ## Extra instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbnz64 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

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

theorem ex_adds (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp (AddWithCarry64 (r n) (r k) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    hd, hn, hk, awc_false_fst]

theorem ex_ccmpR (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareReg .W64 true (.gpr n) (.gpr k) f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then (AddWithCarry64 (r n) (~~~(r k)) true).2
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, hk, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_ccmpI0 (n : BitVec 5) (hn : n ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) 0x00#5 f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then (AddWithCarry64 (r n) (~~~(0#64)) true).2
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_movn32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVN (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((~~~(imm.zeroExtend 64)).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrb_post1 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n)
    (off : BitVec 64) (hr : m.canRead (r n) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r t ((m.read8 (r n)).zeroExtend 64)) n (r n + off))
        sp ps m v := by
  have : upd (upd r n (r n + off)) t ((m.read8 (r n)).zeroExtend 64) =
      upd (upd r t ((m.read8 (r n)).zeroExtend 64)) n (r n + off) := by
    funext j
    simp only [upd_apply]
    by_cases h1 : j = t
    · subst h1; simp [htn]
    · by_cases h2 : j = n <;> simp [h1, h2, Ne.symm htn]
  rw [← this]
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ^^^ (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn, hk]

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

theorem ex_ands32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp
        { n := ((r n).truncate 32 &&& mask.truncate 32).msb,
          z := (r n).truncate 32 &&& mask.truncate 32 == 0#32, c := false, v := false } m v := by
  have e : ∀ x : BitVec 64,
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& mask) =
        BitVec.setWidth 32 x &&& BitVec.setWidth 32 mask := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 64 by omega]
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn,
    State.setPState, mkS, State.advancePC, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, e]
  try rfl

theorem ex_ands64 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp
        { n := (r n &&& mask).msb, z := r n &&& mask == 0#64, c := false, v := false } m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn,
    State.setPState, mkS, State.advancePC, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write]
  try rfl

theorem ex_add_uxtw (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .UXTW 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + ((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, extendVal, awc_false_fst, hd,
    hn, hk]

end exec

/-! ## Runs of `mov xk, #0` -/

/-! ## Saved register pairs in a stack region -/

/-! ## Callee-saved registers -/

/-! ## The carry chain `adds; ccmp …, #2, lo; b.hi` -/

/-! ## Fetch inside a relocation-free slice -/

def noRel (F len : Nat) : Bool :=
  opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)

theorem fseg {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (hr : noRel F (4 * W.length) = true)
    (i off : Nat) (w : BitVec 32) (ins : Instr) (hw : W[i]? = some w)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  exact fetch_slice hP hCL S i off hw hoff
    (relocAt_none_of_range hr (by omega) (by omega)) hd

/-! ## Fetch from a decoded segment -/

theorem fetch_list {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} {I : List Instr} (S : Slice F W)
    (hr : noRel F (4 * W.length) = true) (hd : W.map decode = I.map some)
    (hF : F % 4 = 0 ∧ F + 4 * W.length ≤ 79792)
    (i off : Nat) (ins : Instr) (hi : I[i]? = some ins) (hoff : off = F + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hl : W.length = I.length := by simpa using congrArg List.length hd
  obtain ⟨hiI, hi'⟩ := List.getElem?_eq_some_iff.mp hi
  have hiW : i < W.length := by omega
  have hdi : decode W[i] = some ins := by
    have := congrArg (fun l : List (Option Instr) => l[i]?) hd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hiW, hi, Option.map_some,
      Option.some.injEq] at this
    exact this
  exact fseg hP hCL S hr i off W[i] ins (List.getElem?_eq_getElem hiW) (by omega) hdi

/-- `pc + off` for a branch to the block offset `t`. -/
theorem br_to (b off : BitVec 64) (k t : Nat) (h : BitVec.ofNat 64 k + off = BitVec.ofNat 64 t) :
    b + BitVec.ofNat 64 k + off = b + BitVec.ofNat 64 t := by
  rw [BitVec.add_assoc, h]

end AesGcm128.A

end
end

section
section
/-! # `gcm_ghash_v8` on a CPU without `PMULL`

From its entry (block offset `0x3820`), whatever the registers and the memory, every run of
`gcm_ghash_v8` faults on a load or reaches a 64-bit `PMULL` (block offsets `0x3874`, `0x393c` or, in
`gcm_ghash_v8_4x`, `0x39c8`) and raises `SIGILL`. No instruction on the way stores. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPmullV2

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmGhAllX

variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- Every state at block offset `off` (any registers, any memory holding the code) is `Bad`. -/
def GB (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) (S : State)
    (off : Nat) : Prop :=
  ∀ (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128), (P pl ex).CodeLoaded m →
      Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 off) r sp ps m v)

/-- The result of one instruction: the next state with the same memory, or a fault. -/
def Next (pl : Placement) (S : State) (off : Nat) (m : Memory) (s' : State) : Prop :=
  (∃ (r' : BitVec 5 → BitVec 64) (sp' : BitVec 64) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      s' = mkS S (pl.base + BitVec.ofNat 64 (off + 4)) r' sp' ps' m v') ∨ s'.status ≠ .Running

theorem gb_step {S : State} {off : Nat} {i : Instr}
    (hf : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some i)
    (he : ∀ r sp ps m v, Next pl S off m
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS S (pl.base + BitVec.ofNat 64 off) r sp ps m v)))
    (h : GB cpu pl ex S (off + 4))
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    GB cpu pl ex S off := by
  intro r sp ps m v hCL
  refine bad_exec (by simpa using hf m hCL) hg ?_
  rcases he r sp ps m v with ⟨r', sp', ps', v', e⟩ | hs
  · rw [e]; exact h r' sp' ps' m v' hCL
  · exact bad_of_status hs

theorem gb_bcond {S : State} {off t : Nat} {c : CondCode} {o : BitVec 64}
    (hf : ∀ m, (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some (.bCond c o))
    (ho : BitVec.ofNat 64 off + o = BitVec.ofNat 64 t)
    (ht : GB cpu pl ex S t) (h : GB cpu pl ex S (off + 4)) : GB cpu pl ex S off := by
  intro r sp ps m v hCL
  refine bad_exec (by simpa using hf m hCL) (Gate.of_has (cpuHas_nil cpu)
    (by intro b hb; simp [V2.baseReqs] at hb) (fun rt h => by cases h)) ?_
  rw [ex_bcond]
  split
  · rw [AesGcm128.A.br_to _ _ _ t ho]; exact ht r sp ps m v hCL
  · rw [pc4]; exact h r sp ps m v hCL

theorem gb_pmull (hno : cpu.has V2.Hwcap.PMULL = false) {S : State} {off : Nat} {k n d : BitVec 5}
    (hf : ∀ m, (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some (.simdPmull false true k n d)) :
    GB cpu pl ex S off := by
  intro r sp ps m v hCL
  refine Bad.sigill (hf m hCL) ?_
  simp [V2.baseReqs, V2.Cpu.hasAll, hno]

/-! ## `Next` for each instruction shape -/

section
variable {S : State} {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128}

theorem nx_of {s' : State} {r' : BitVec 5 → BitVec 64} {ps' : PState} {v' : BitVec 5 → BitVec 128}
    (h : s' = mkS S (pl.base + BitVec.ofNat 64 off + 4#64) r' sp ps' m v') : Next pl S off m s' :=
  Or.inl ⟨r', sp, ps', v', by rw [h, pc4]⟩

theorem fx_ld1 {svc : State → State} {pc : BitVec 64} (sz : BitVec 2) (k : Nat) (n rm t : BitVec 5)
    (post : Bool) (hn : n ≠ 31#5) (hc : m.canRead (r n) (k * 16) = false) :
    (execInstWithSvc svc (.simdLdSt1Multi true true sz k (.gpr n) post rm t)
      (mkS S pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, hn, hc, State.setStatus]

theorem ex_shl {svc : State → State} {pc : BitVec 64} (n d : BitVec 5) :
    ∃ x, execInstWithSvc svc (.simdImmShift true false 0xf#4 0x1#3 0x0a#5 n d)
        (mkS S pc r sp ps m v) = mkS S (pc + 4#64) r sp ps m (upd v d x) :=
  ⟨_, by rw [← mkS_advancePC, ← mkS_writeV]; rfl⟩

end

/-! ## The walk -/

section walk
variable (hP : opensslDebianAesGcmAllLib.Placeable pl) {S : State}
  [hc : Fact (CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)]
include hP

theorem gb_tail (hno : cpu.has V2.Hwcap.PMULL = false) : GB cpu pl ex S 0x3930 := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  refine gb_step (fun m hCL => f_3930 hP hCL) (fun r sp ps m v => nx_of (ex_ext _ _ _ _)) ?_
  refine gb_step (fun m hCL => f_3934 hP hCL) (fun r sp ps m v => nx_of (ex_veor _ _ _)) ?_
  refine gb_step (fun m hCL => f_3938 hP hCL) (fun r sp ps m v => nx_of (ex_veor _ _ _)) ?_
  exact gb_pmull hno (fun m hCL => f_393c hP hCL)

theorem gb_4x (hno : cpu.has V2.Hwcap.PMULL = false) : GB cpu pl ex S 0x3990 := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  -- ld1 {v0}, [x0]
  refine gb_step (fun m hCL => f_3990 hP hCL) (fun r sp ps m v => by
    by_cases c : m.canRead (r 0#5) 16 = true
    · exact nx_of (ex_ld1_1 _ _ _ _ (by decide) c)
    · exact Or.inr (fx_ld1 _ 1 _ _ _ _ (by decide) (by simpa using c))) ?_
  -- ld1 {v20-v22}, [x1], #48
  refine gb_step (fun m hCL => f_3994 hP hCL) (fun r sp ps m v => by
    by_cases c : m.canRead (r 1#5) 48 = true
    · exact nx_of (ex_ld1_3_post _ _ _ (by decide) c)
    · exact Or.inr (fx_ld1 _ 3 _ _ _ _ (by decide) (by simpa using c))) ?_
  refine gb_step (fun m hCL => f_3998 hP hCL) (fun r sp ps m v => nx_of ex_movi) ?_
  -- ld1 {v26-v28}, [x1]
  refine gb_step (fun m hCL => f_399c hP hCL) (fun r sp ps m v => by
    by_cases c : m.canRead (r 1#5) 48 = true
    · exact nx_of (ex_ld1_3 _ _ _ _ (by decide) c)
    · exact Or.inr (fx_ld1 _ 3 _ _ _ _ (by decide) (by simpa using c))) ?_
  refine gb_step (fun m hCL => f_39a0 hP hCL) (fun r sp ps m v => by
    obtain ⟨x, e⟩ := ex_shl (S := S) (r := r) (sp := sp) (ps := ps) (m := m) (v := v)
      (svc := evalSvc (P pl ex).svc) (pc := pl.base + BitVec.ofNat 64 0x39a0) 0x13#5 0x13#5
    exact nx_of e) ?_
  -- ld1 {v4-v7}, [x2], #64
  refine gb_step (fun m hCL => f_39a4 hP hCL) (fun r sp ps m v => by
    by_cases c : m.canRead (r 2#5) 64 = true
    · exact nx_of (ex_ld1_4_post _ _ _ (by decide) c)
    · exact Or.inr (fx_ld1 _ 4 _ _ _ _ (by decide) (by simpa using c))) ?_
  refine gb_step (fun m hCL => f_39a8 hP hCL) (fun r sp ps m v => nx_of (ex_rev64 _ _)) ?_
  refine gb_step (fun m hCL => f_39ac hP hCL) (fun r sp ps m v => nx_of (ex_rev64 _ _)) ?_
  refine gb_step (fun m hCL => f_39b0 hP hCL) (fun r sp ps m v => nx_of (ex_rev64 _ _)) ?_
  refine gb_step (fun m hCL => f_39b4 hP hCL) (fun r sp ps m v => nx_of (ex_rev64 _ _)) ?_
  refine gb_step (fun m hCL => f_39b8 hP hCL) (fun r sp ps m v => nx_of (ex_rev64 _ _)) ?_
  refine gb_step (fun m hCL => f_39bc hP hCL) (fun r sp ps m v => nx_of (ex_ext _ _ _ _)) ?_
  refine gb_step (fun m hCL => f_39c0 hP hCL) (fun r sp ps m v => nx_of (ex_ext _ _ _ _)) ?_
  refine gb_step (fun m hCL => f_39c4 hP hCL) (fun r sp ps m v => nx_of (ex_ext _ _ _ _)) ?_
  exact gb_pmull hno (fun m hCL => f_39c8 hP hCL)

/-- `gcm_ghash_v8` from its entry. -/
theorem gb_entry (hno : cpu.has V2.Hwcap.PMULL = false) : GB cpu pl ex S 0x3820 := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  refine gb_step (fun m hCL => f_3820 hP hCL) (fun r sp ps m v => nx_of (ex_hint _)) ?_
  refine gb_step (fun m hCL => f_3824 hP hCL) (fun r sp ps m v => nx_of (ex_cmp_imm _ (by decide) _)) ?_
  refine gb_bcond (fun m hCL => f_3828 hP hCL) (t := 0x3990) (by rfl) (gb_4x hP hno) ?_
  -- ld1 {v0}, [x0]
  refine gb_step (fun m hCL => f_382c hP hCL) (fun r sp ps m v => by
    by_cases c : m.canRead (r 0#5) 16 = true
    · exact nx_of (ex_ld1_1 _ _ _ _ (by decide) c)
    · exact Or.inr (fx_ld1 _ 1 _ _ _ _ (by decide) (by simpa using c))) ?_
  refine gb_step (fun m hCL => f_3830 hP hCL)
    (fun r sp ps m v => nx_of (ex_subs_imm _ _ (by decide) (by decide) _)) ?_
  refine gb_step (fun m hCL => f_3834 hP hCL) (fun r sp ps m v => nx_of (ex_movz64 _ (by decide) _)) ?_
  -- ld1 {v20, v21}, [x1], #32
  refine gb_step (fun m hCL => f_3838 hP hCL) (fun r sp ps m v => by
    by_cases c : m.canRead (r 1#5) 32 = true
    · exact nx_of (ex_ld1_2_post _ _ _ (by decide) c)
    · exact Or.inr (fx_ld1 _ 2 _ _ _ _ (by decide) (by simpa using c))) ?_
  refine gb_step (fun m hCL => f_383c hP hCL) (fun r sp ps m v => nx_of ex_movi) ?_
  -- ld1 {v22}, [x1]
  refine gb_step (fun m hCL => f_3840 hP hCL) (fun r sp ps m v => by
    by_cases c : m.canRead (r 1#5) 16 = true
    · exact nx_of (ex_ld1_1 _ _ _ _ (by decide) c)
    · exact Or.inr (fx_ld1 _ 1 _ _ _ _ (by decide) (by simpa using c))) ?_
  refine gb_step (fun m hCL => f_3844 hP hCL)
    (fun r sp ps m v => nx_of (ex_csel_xzr _ _ _ (by decide) (by decide))) ?_
  refine gb_step (fun m hCL => f_3848 hP hCL) (fun r sp ps m v => nx_of (ex_ext _ _ _ _)) ?_
  -- ld1 {v16}, [x2], #16
  refine gb_step (fun m hCL => f_384c hP hCL) (fun r sp ps m v => by
    by_cases c : m.canRead (r 2#5) 16 = true
    · exact nx_of (ex_ld1_1_post _ _ _ (by decide) c)
    · exact Or.inr (fx_ld1 _ 1 _ _ _ _ (by decide) (by simpa using c))) ?_
  refine gb_step (fun m hCL => f_3850 hP hCL) (fun r sp ps m v => by
    obtain ⟨x, e⟩ := ex_shl (S := S) (r := r) (sp := sp) (ps := ps) (m := m) (v := v)
      (svc := evalSvc (P pl ex).svc) (pc := pl.base + BitVec.ofNat 64 0x3850) 0x13#5 0x13#5
    exact nx_of e) ?_
  refine gb_step (fun m hCL => f_3854 hP hCL) (fun r sp ps m v => nx_of (ex_rev64 _ _)) ?_
  refine gb_step (fun m hCL => f_3858 hP hCL) (fun r sp ps m v => nx_of (ex_rev64 _ _)) ?_
  refine gb_step (fun m hCL => f_385c hP hCL) (fun r sp ps m v => nx_of (ex_ext _ _ _ _)) ?_
  refine gb_bcond (fun m hCL => f_3860 hP hCL) (t := 0x3930) (by rfl) (gb_tail hP hno) ?_
  -- ld1 {v17}, [x2], x12
  refine gb_step (fun m hCL => f_3864 hP hCL) (fun r sp ps m v => by
    by_cases c : m.canRead (r 2#5) 16 = true
    · exact nx_of (ex_ld1_1_postr _ _ _ _ (by decide) (by decide) c)
    · exact Or.inr (fx_ld1 _ 1 _ _ _ _ (by decide) (by simpa using c))) ?_
  refine gb_step (fun m hCL => f_3868 hP hCL) (fun r sp ps m v => nx_of (ex_rev64 _ _)) ?_
  refine gb_step (fun m hCL => f_386c hP hCL) (fun r sp ps m v => nx_of (ex_ext _ _ _ _)) ?_
  refine gb_step (fun m hCL => f_3870 hP hCL) (fun r sp ps m v => nx_of (ex_veor _ _ _)) ?_
  exact gb_pmull hno (fun m hCL => f_3874 hP hCL)

end walk

end AesGcmPmullV2

end
end

section
section
/-! # Memory facts for the negative run, and the faulting forms of the memory instructions

A store keeps a 64-bit word it does not overlap (`rd64_w8`, `rd64_w32`, `rd64_w64`); overlap is
excluded by a disjointness of natural-number intervals (`Dj`). Every load and store of the walk is
split on its permission check: the faulting form (`fx_*`) ends the run. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPmullV2

open Arm64 Arm64.Obj AesGcmAllFw

/-- `[q, q + n)` and `[Y, Y + 8)` are disjoint, and neither wraps. -/
def Dj (q : BitVec 64) (n : Nat) (Y : BitVec 64) : Prop :=
  Y.toNat + 8 ≤ 2 ^ 64 ∧ q.toNat + n ≤ 2 ^ 64 ∧ (q.toNat + n ≤ Y.toNat ∨ Y.toNat + 8 ≤ q.toNat)

theorem Dj.ne {q Y : BitVec 64} {n : Nat} (h : Dj q n Y) {j k : Nat} (hj : j < 8) (hk : k < n) :
    Y + BitVec.ofNat 64 j ≠ q + BitVec.ofNat 64 k := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  obtain ⟨h1, h2, h3⟩ := h
  rw [Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (a := k) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem read64_eq (m : Memory) (a : BitVec 64) :
    m.read64 a = m.read8 (a + BitVec.ofNat 64 7) ++ m.read8 (a + BitVec.ofNat 64 6) ++
      m.read8 (a + BitVec.ofNat 64 5) ++ m.read8 (a + BitVec.ofNat 64 4) ++
      m.read8 (a + BitVec.ofNat 64 3) ++ m.read8 (a + BitVec.ofNat 64 2) ++
      m.read8 (a + BitVec.ofNat 64 1) ++ m.read8 (a + BitVec.ofNat 64 0) := rfl

theorem read64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ k < 8, m.read8 (a + BitVec.ofNat 64 k) = m'.read8 (a + BitVec.ofNat 64 k)) :
    m.read64 a = m'.read64 a := by
  rw [read64_eq, read64_eq, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem read8_w8 (m : Memory) {y q : BitVec 64} (b : BitVec 8) (h : y ≠ q + BitVec.ofNat 64 0) :
    (m.write8 q b).read8 y = m.read8 y := by
  rw [show q + BitVec.ofNat 64 0 = q by simp] at h
  exact Memory.read8_write8_ne' m b h

theorem read8_w32 (m : Memory) {y q : BitVec 64} (w : BitVec 32)
    (h : ∀ k < 4, y ≠ q + BitVec.ofNat 64 k) : (m.write32 q w).read8 y = m.read8 y := by
  simp only [Memory.write32]
  rw [Memory.read8_write8_ne' _ _ (h 3 (by decide)), Memory.read8_write8_ne' _ _ (h 2 (by decide)),
    Memory.read8_write8_ne' _ _ (h 1 (by decide)), Memory.read8_write8_ne' _ _ (h 0 (by decide))]

theorem read8_w64 (m : Memory) {y q : BitVec 64} (w : BitVec 64)
    (h : ∀ k < 8, y ≠ q + BitVec.ofNat 64 k) : (m.write64 q w).read8 y = m.read8 y := by
  simp only [Memory.write64]
  rw [Memory.read8_write8_ne' _ _ (h 7 (by decide)), Memory.read8_write8_ne' _ _ (h 6 (by decide)),
    Memory.read8_write8_ne' _ _ (h 5 (by decide)), Memory.read8_write8_ne' _ _ (h 4 (by decide)),
    Memory.read8_write8_ne' _ _ (h 3 (by decide)), Memory.read8_write8_ne' _ _ (h 2 (by decide)),
    Memory.read8_write8_ne' _ _ (h 1 (by decide)), Memory.read8_write8_ne' _ _ (h 0 (by decide))]

theorem rd64_w8 {m : Memory} {q Y : BitVec 64} (b : BitVec 8) (h : Dj q 1 Y) :
    (m.write8 q b).read64 Y = m.read64 Y :=
  read64_congr (m := m.write8 q b) (m' := m) fun _ hj => read8_w8 m b (h.ne hj (by decide))

theorem rd64_w32 {m : Memory} {q Y : BitVec 64} (w : BitVec 32) (h : Dj q 4 Y) :
    (m.write32 q w).read64 Y = m.read64 Y :=
  read64_congr (m := m.write32 q w) (m' := m) fun _ hj => read8_w32 m w fun _ hk => h.ne hj hk

theorem rd64_w64 {m : Memory} {q Y : BitVec 64} (w : BitVec 64) (h : Dj q 8 Y) :
    (m.write64 q w).read64 Y = m.read64 Y :=
  read64_congr (m := m.write64 q w) (m' := m) fun _ hj => read8_w64 m w fun _ hk => h.ne hj hk

theorem read8_write8 {m : Memory} {a b : BitVec 64} {v : BitVec 8} :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  by_cases h : b = a
  · subst h; simp [Memory.read8_write8_same']
  · simp [Memory.read8_write8_ne' m v h, h]

theorem add_ofNat_inj (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    a + BitVec.ofNat 64 x = a + BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_add] at this; omega
  · rintro rfl; rfl

theorem concat_bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem write64_eq (m : Memory) (a : BitVec 64) (v : BitVec 64) :
    m.write64 a v = (((((((m.write8 (a + BitVec.ofNat 64 0) (v.extractLsb' 0 8)).write8
      (a + BitVec.ofNat 64 1) (v.extractLsb' 8 8)).write8 (a + BitVec.ofNat 64 2) (v.extractLsb' 16 8)).write8
      (a + BitVec.ofNat 64 3) (v.extractLsb' 24 8)).write8 (a + BitVec.ofNat 64 4) (v.extractLsb' 32 8)).write8
      (a + BitVec.ofNat 64 5) (v.extractLsb' 40 8)).write8 (a + BitVec.ofNat 64 6) (v.extractLsb' 48 8)).write8
      (a + BitVec.ofNat 64 7) (v.extractLsb' 56 8) := rfl

theorem read64_write64_same (m : Memory) (a : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  rw [write64_eq, read64_eq]
  simp (disch := decide) only [read8_write8, add_ofNat_inj, Nat.reduceEqDiff, ite_true, ite_false]
  exact concat_bytes64 v

theorem dj_ctx {ctx : BitVec 64} (hctx : ctx.toNat + 448 ≤ 2 ^ 48) (o n : Nat) (h1 : o + n ≤ 448)
    (h2 : o + n ≤ 360 ∨ 368 ≤ o) : Dj (ctx + BitVec.ofNat 64 o) n (ctx + 0x168#64) := by
  unfold Dj
  have e1 : (ctx + BitVec.ofNat 64 o).toNat = ctx.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (a := o) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (ctx + 0x168#64).toNat = ctx.toNat + 360 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [e1, e2]; omega

/-! ## Faulting forms -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem fx_ldr64 (a n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = false) :
    (execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_ldrw (a n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = false) :
    (execInstWithSvc svc (.ldr .W32 .W32 false (.gpr a) (.Offset (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_ldrb (a n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = false) :
    (execInstWithSvc svc (.ldr .W32 .B8 false (.gpr a) (.Offset (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_ldrb_post (a n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n) 1 = false) :
    (execInstWithSvc svc (.ldr .W32 .B8 false (.gpr a) (.PostIndex (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_ldp64_gpr (a b n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : (m.canRead (r n + off) 8 && m.canRead (r n + off + 8#64) 8) = false) :
    (execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_ldp64_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hr : (m.canRead (sp + off) 8 && m.canRead (sp + off + 8#64) 8) = false) :
    (execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, hal,
    AddrMode.baseReg, State.setStatus]

theorem fx_ldp64_post_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hr : (m.canRead sp 8 && m.canRead (sp + 8#64) 8) = false) :
    (execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, hal,
    AddrMode.baseReg, State.setStatus]

theorem fx_stp64_pre_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw : (m.canWrite (sp + off) 8 && m.canWrite (sp + off + 8#64) 8) = false) :
    (execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hal,
    AddrMode.baseReg, State.setStatus]

theorem fx_stp64_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw : (m.canWrite (sp + off) 8 && m.canWrite (sp + off + 8#64) 8) = false) :
    (execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hal,
    AddrMode.baseReg, State.setStatus]

theorem fx_stp64_gpr (a b n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : (m.canWrite (r n + off) 8 && m.canWrite (r n + off + 8#64) 8) = false) :
    (execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_stp_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : (m.canWrite (r n + off) 8 && m.canWrite (r n + off + 8#64) 8) = false) :
    (execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_str64_gpr (a n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = false) :
    (execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_str64_sp (a : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw : m.canWrite (sp + off) 8 = false) :
    (execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hal,
    AddrMode.baseReg, State.setStatus]

theorem fx_strw_zr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = false) :
    (execInstWithSvc svc (.str .W32 .xzr (.Offset (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_strb_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 1 = false) :
    (execInstWithSvc svc (.str .B8 (.gpr t) (.Offset (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    AddrMode.baseReg, State.setStatus]

theorem fx_strb_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n) 1 = false) :
    (execInstWithSvc svc (.str .B8 (.gpr t) (.PostIndex (.gpr n) off))
      (mkS s0 pc r sp ps m v)).status ≠ .Running := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    AddrMode.baseReg, State.setStatus]

/-! ## Instruction lemmas the framework files keep elsewhere -/

theorem ex_strb_post1 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + off)) sp ps (m.write8 (r n) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_strw_zr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_cset (d : BitVec 5) (hd : d ≠ 31#5) (c : CondCode) :
    execInstWithSvc svc (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then 0#64 else 1#64)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, h]

end exec

end AesGcmPmullV2

end
end

section
section
/-! # The code of `CRYPTO_gcm128_decrypt_ctr32` (block offset 62540)

Copied from `Solutions/AesGcmDebianAllGcm128/C_DCode.lean` (words, decoded instructions, slice). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPmullV2

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

def W_dctr : List (BitVec 32) :=
  [0xd503233f, 0xa9b97bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xa9025bf5, 0xaa0103f5, 0xb27b7be1,
   0xa9046bf9, 0xf9401c00, 0xf940c67a, 0xab030000, 0xfa413002, 0x54001528, 0xa90363f7, 0xaa0303f4,
   0xaa0203f6, 0xa90573fb, 0xaa0403f9, 0xb9417e61, 0xf9001e60, 0x340002e1, 0xb5000fe3, 0xf940ba62,
   0x91018261, 0x91010260, 0xd63f0040, 0xb9017e7f, 0xa94363f7, 0x52800000, 0xa94573fb, 0xa94153f3,
   0xa9425bf5, 0xa9446bf9, 0xa8c77bfd, 0xd50323bf, 0xd2800001, 0xd2800002, 0xd2800003, 0xd2800004,
   0xd2800005, 0xd2800010, 0xd2800011, 0xd65f03c0, 0xb9417a63, 0xb9400e78, 0x72000c77, 0x5ac00b18,
   0x54000f80, 0xb4000fd4, 0xd503201f, 0xd503201f, 0xd503201f, 0x8b234261, 0x384016a0, 0x8b374262,
   0x110006f7, 0xd1000694, 0x72000ef7, 0x39064020, 0x11000463, 0xfa401a84, 0x39404041, 0x4a010000,
   0x380016c0, 0x54fffe81, 0x35000db7, 0xf940b664, 0x91064262, 0x91018261, 0x91010260, 0xd63f0080,
   0x9101827c, 0x9101027b, 0xf12ffe9f, 0x540002c9, 0xd503201f, 0xf940b664, 0xaa1503e2, 0xaa1c03e1,
   0xaa1b03e0, 0xd2818003, 0x11030318, 0xd63f0080, 0xd1300294, 0xaa1503e0, 0xaa1603e1, 0xaa1303e4,
   0xaa1a03e3, 0xd2801802, 0xd63f0320, 0x5ac00b00, 0xb9000e60, 0x913002d6, 0x913002b5, 0xf12ffe9f,
   0x54fffda8, 0xf27cee85, 0x54000361, 0xb4000314, 0xf940c263, 0x91004279, 0xaa1903e1, 0xaa1303e0,
   0xaa1a03e2, 0x11000718, 0xd63f0060, 0xd1000681, 0xd2800000, 0x5ac00b18, 0xb9000e78, 0xb0002e3,
   0x38606aa2, 0x8b030263, 0x39064062, 0x38606b23, 0x4a030042, 0x38206ac2, 0x91000400, 0xeb14001f,
   0x54fffee1, 0x110006f7, 0xb0102f7, 0xb9017a77, 0x17ffffa0, 0x9101827c, 0x9101027b, 0xf940b664,
   0xaa0503e3, 0xaa1b03e0, 0xaa1503e2, 0xd344fe9b, 0xaa1c03e1, 0xf90037e5, 0xd63f0080, 0xaa1503e0,
   0xaa1603e1, 0xaa1303e4, 0xaa1a03e3, 0xaa1b03e2, 0xd63f0320, 0xf94037e5, 0xb1b0318, 0x5ac00b00,
   0x8b0502d6, 0x8b0502b5, 0xcb050294, 0xb9000e60, 0x17ffffcf, 0xa9441664, 0x52800020, 0x52800203,
   0xa9047e7f, 0xb9400e78, 0xb9017e7f, 0xa9191664, 0x5ac00b18, 0x7100001f, 0xfa4f1a80, 0x54000249,
   0xf940b664, 0x9101827c, 0x9101027b, 0x2a0303e3, 0xaa1c03e1, 0xaa1b03e0, 0x91064262, 0xd63f0080,
   0xf12ffe9f, 0x54000149, 0x52800017, 0x17ffffa2, 0x7100007f, 0x1a9f07e0, 0x17ffffef, 0xb9017a63,
   0x17ffff6c, 0x2a0303f7, 0x17ffff96, 0x927cee85, 0x52800017, 0x17ffffca, 0x12800000, 0x17ffff68]

def I_dctr : List Instr :=
  [Arm64.Instr.hint 0x19#7,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffff90#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) 0x0000000fffffffe0#64,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64),
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000038#64),
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000188#64),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.condCompareReg (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) 0x2#4 (Arm64.CondCode.CC),
   Arm64.Instr.bCond (Arm64.CondCode.HI) 0x00000000000002a4#64,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x01#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000017c#64),
   Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000038#64),
   Arm64.Instr.cbz (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x01#5) 0x000000000000005c#64,
   Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x03#5) 0x00000000000001fc#64,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000170#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x02#5),
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000017c#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0,
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000070#64),
   Arm64.Instr.hint 0x1d#7,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x02#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x04#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x10#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0000#16 0,
   Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5),
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x03#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000178#64),
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.ANDS) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x03#5) 0x0000000f0000000f#64,
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000001f0#64,
   Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) 0x00000000000001f8#64,
   Arm64.Instr.nop,
   Arm64.Instr.nop,
   Arm64.Instr.nop,
   Arm64.Instr.addSubExt (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ExtendType.UXTW) 0,
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x15#5) 0x0000000000000001#64),
   Arm64.Instr.addSubExt (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ExtendType.UXTW) 0,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) 0x001#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 0x001#12 false,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.ANDS) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) 0x0000000f0000000f#64,
   Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000190#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 0x001#12 false,
   Arm64.Instr.condCompareImm (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x14#5) 0x00#5 0x4#4 (Arm64.CondCode.NE),
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x01#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x16#5) 0x0000000000000001#64),
   Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffd0#64,
   Arm64.Instr.cbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x17#5) 0x00000000000001b4#64,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x13#5) 0x190#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x04#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) 0xbff#12 false,
   Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000058#64,
   Arm64.Instr.nop,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0c00#16 0,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) 0x0c0#12 false,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x04#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 0xc00#12 false,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1a#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x02#5) 0x00c0#16 0,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x19#5),
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) 0xc00#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 0xc00#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) 0xbff#12 false,
   Arm64.Instr.bCond (Arm64.CondCode.HI) 0xffffffffffffffb4#64,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.ANDS) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x14#5) 0xfffffffffffffff0#64,
   Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000006c#64,
   Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) 0x0000000000000060#64,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x03#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000180#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x13#5) 0x010#12 false,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x19#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1a#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) 0x001#12 false,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x03#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x14#5) 0x001#12 false,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0,
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ExtendType.UXTX) 0),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000190#64),
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x03#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ExtendType.UXTX) 0),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ExtendType.UXTX) 0),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) 0x001#12 false,
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffdc#64,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) 0x001#12 false,
   Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000178#64),
   Arm64.Instr.b 0xfffffffffffffe80#64,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x14#5) 4 63,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000068#64),
   Arm64.Instr.blr (Arm64.Reg.gpr 0x04#5),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1a#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x19#5),
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000068#64),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.b 0xffffffffffffff3c#64,
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000040#64),
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0001#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0010#16 0,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000040#64),
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000017c#64),
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000190#64),
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) 0x000#12 false,
   Arm64.Instr.condCompareImm (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x14#5) 0x0f#5 0x0#4 (Arm64.CondCode.NE),
   Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000048#64,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x13#5) 0x190#12 false,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x04#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) 0xbff#12 false,
   Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000028#64,
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x17#5) 0x0000#16 0,
   Arm64.Instr.b 0xfffffffffffffe88#64,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) 0x000#12 false,
   Arm64.Instr.condSelect (Arm64.RegWidth.W32) (Arm64.CondSelectOp.CSINC) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.CondCode.EQ),
   Arm64.Instr.b 0xffffffffffffffbc#64,
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000178#64),
   Arm64.Instr.b 0xfffffffffffffdb0#64,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.b 0xfffffffffffffe58#64,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x14#5) 0xfffffffffffffff0#64,
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x17#5) 0x0000#16 0,
   Arm64.Instr.b 0xffffffffffffff28#64,
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVN) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0,
   Arm64.Instr.b 0xfffffffffffffda0#64]

theorem sl_dctr : Slice 62540 W_dctr := by unfold Slice W_dctr; decide +kernel

theorem nr_dctr : AesGcm128.A.noRel 62540 (4 * W_dctr.length) = true := by
  unfold AesGcm128.A.noRel; decide +kernel

theorem dc_dctr : W_dctr.map decode = I_dctr.map some := by rfl

/-- Instruction `i` of the function, at block offset `62540 + 4 i`. -/
theorem fD {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    (ins : Instr) (hi : I_dctr[i]? = some ins) (hoff : off = 62540 + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  AesGcm128.A.fetch_list hP hCL sl_dctr nr_dctr dc_dctr (by decide) i off ins hi hoff

theorem sym_dctr : lookup "CRYPTO_gcm128_decrypt_ctr32" opensslDebianAesGcmAllText.symbols =
    some 62540 := by
  decide +kernel

theorem sym_ghash : lookup "gcm_ghash_v8" opensslDebianAesGcmAllText.symbols = some 0x3820 := by
  decide +kernel

end AesGcmPmullV2

end
end

section
section
/-! Byte-string GHASH facts used by the representation `gcmRep`. -/

namespace AesGcmAll128

open AesGcmDebian AesGcmDebianAll Sp80038D Fips197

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

theorem ex_cmp32_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, hn]

theorem ex_ccmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 5) (nzcv : BitVec 4) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) imm nzcv .NE)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds .NE ps then (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2
          else PState.ofBits4 nzcv) m v := by
  cases h : ConditionHolds .NE ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_rev_w (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((rev32_64 (((r n).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, hn]

theorem ex_stp_xzr (n : BitVec 5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Words in owned memory (stack saves) -/

/-! ## Fields of the context -/

/-! ## Slices of the context -/

/-! ## Borrowing a slice -/

/-! ## Stores to the context -/

/-! ## Returning -/

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_decrypt_ctr32`: the GHASH calls of paths A, B and C

Block offsets: `0x14cc` = 63180 (load `funcs.ghash`, call it: paths A, B), `0x14c0` = 63168 (choice
between A/B and C), `0x1510` = 63248 (path C, `mres = 0`), `0x14a0` = 63136 (path A, `ares ≠ 0`),
`0x14fc` = 63228 (path B, `mres ≡ 0 (mod 16)`). Every load and store is split on its permission check;
the faulting form ends the run. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPmullV2

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll

variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

section
variable (hP : opensslDebianAesGcmAllLib.Placeable pl) {S : State} (hrun : S.status = .Running)
  [hc : Fact (CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)] (hno : cpu.has V2.Hwcap.PMULL = false)
  {ctx : BitVec 64}
include hP hrun hno

/-- `blr x4` with `x4` the entry of `gcm_ghash_v8`. -/
theorem call_gh {off i : Nat} (hi : I_dctr[i]? = some (.blr (.gpr 4#5))) (hoff : off = 62540 + 4 * i)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (h4 : r 4#5 = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 off) r sp ps m v) := by
  refine Bad.mk hrun hCL (fD hP hCL i off _ hi hoff) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), h4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  exact gb_entry hP hno _ _ _ _ _ hCL1

/-- `0x14cc`: load `funcs.ghash`, set up the arguments, call it. -/
theorem w_14cc {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (h19 : r 19#5 = ctx)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 63180) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  -- 160: ldr x4, [x19, #0x168]
  by_cases c : m.canRead (r 19#5 + 0x168#64) 8 = true
  swap
  · exact Bad.fault (fD hP hCL 160 _ _ rfl rfl) (fx_ldr64 _ _ (by decide) _ (by simpa using c))
  refine Bad.mk hrun hCL (fD hP hCL 160 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ c, pc4, h19, hG]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 161 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 162 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 163 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_mov32 _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 164 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 165 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 166 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  exact call_gh hP hrun hno (i := 167) rfl rfl hCL
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true])

/-- `0x1510`: path C (`mres = 0`): `x5 = len & ~15 = 16`, `x2 = in`, then GHASH of the input. -/
theorem w_C {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (h19 : r 19#5 = ctx)
    (h20 : r 20#5 = 16#64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 63248) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  -- 177: mov w23, w3; 178: b 0x136c
  refine Bad.mk hrun hCL (fD hP hCL 177 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_mov32 _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 178 _ _ rfl rfl) ?_
  rw [ex_b, AesGcm128.A.br_to _ _ _ 62828 (by rfl)]; rintro -
  -- 72, 73: add x28, add x27; 74: cmp x20, #0xbff; 75: b.ls (taken)
  refine Bad.mk hrun hCL (fD hP hCL 72 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 73 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 74 _ _ rfl rfl) ?_
  rw [ex_cmp_imm _ (by decide), pc4]; rintro -
  simp (config := { decide := true }) only [upd_apply, if_false, h20]
  refine Bad.mk hrun hCL (fD hP hCL 75 _ _ rfl rfl) ?_
  rw [ex_bcond, if_pos (by decide), AesGcm128.A.br_to _ _ _ 62928 (by rfl)]; rintro -
  -- 97: ands x5, x20, #~15; 98: b.ne (taken)
  refine Bad.mk hrun hCL (fD hP hCL 97 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ands64 _ _ (by decide) (by decide), pc4]; rintro -
  simp (config := { decide := true }) only [upd_apply, if_false, h20]
  refine Bad.mk hrun hCL (fD hP hCL 98 _ _ rfl rfl) ?_
  rw [ex_bcond, if_pos (by decide), AesGcm128.A.br_to _ _ _ 63040 (by rfl)]; rintro -
  -- 125, 126: add x28, add x27
  refine Bad.mk hrun hCL (fD hP hCL 125 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 126 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  -- 127: ldr x4, [x19, #0x168]
  by_cases c : m.canRead (ctx + 0x168#64) 8 = true
  swap
  · exact Bad.fault (fD hP hCL 127 _ _ rfl rfl) (fx_ldr64 _ _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h19]; simpa using c))
  refine Bad.mk hrun hCL (fD hP hCL 127 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h19]; exact c), pc4]
  rintro -
  simp (config := { decide := true }) only [upd_apply, if_false, h19, hG]
  -- 128 .. 132
  refine Bad.mk hrun hCL (fD hP hCL 128 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 129 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 130 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 131 _ _ rfl rfl) ?_
  rw [ex_bitfield _ _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 132 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  -- 133: str x5, [sp, #0x68]
  by_cases c2 : m.canWrite (sp + 0x68#64) 8 = true
  swap
  · exact Bad.fault (fD hP hCL 133 _ _ rfl rfl) (fx_str64_sp _ _ hal (by simpa using c2))
  refine Bad.mk hrun hCL (fD hP hCL 133 _ _ rfl rfl) ?_
  rw [ex_str64_sp _ (by decide) _ hal c2, pc4]; intro hCL1
  simp only [mkS_mem] at hCL1
  exact call_gh hP hrun hno (i := 134) rfl rfl hCL1
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true])

/-- `0x14c0`: `cmp w0, #0; ccmp x20, #15, #0, ne; b.ls`: path C when `w0 = 0`, else `0x14cc`. -/
theorem w_14c0 {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (h19 : r 19#5 = ctx)
    (h20 : r 20#5 = 16#64) (h0 : r 0#5 = 0#64 ∨ r 0#5 = 1#64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 63168) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  refine Bad.mk hrun hCL (fD hP hCL 157 _ _ rfl rfl) ?_
  rw [AesGcmAll128.B.ex_cmp32_imm _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 158 _ _ rfl rfl) ?_
  rw [AesGcmAll128.B.ex_ccmp_imm _ (by decide), pc4, h20]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 159 _ _ rfl rfl) ?_
  rw [ex_bcond]; rintro -
  rcases h0 with e | e <;> rw [e]
  · rw [if_pos (by decide), AesGcm128.A.br_to _ _ _ 63248 (by rfl)]
    exact w_C hP hrun hno hCL h19 h20 hal hG
  · rw [if_neg (by decide), pc4]
    exact w_14cc hP hrun hno hCL h19 hG

/-- `0x14fc`: path B (`mres ≡ 0 (mod 16)`): `w0 = (mres ≠ 0)`, then `0x14c0`. -/
theorem w_B {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (h19 : r 19#5 = ctx)
    (h20 : r 20#5 = 16#64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 63228) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  refine Bad.mk hrun hCL (fD hP hCL 172 _ _ rfl rfl) ?_
  rw [AesGcmAll128.B.ex_cmp32_imm _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 173 _ _ rfl rfl) ?_
  rw [ex_cset _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 174 _ _ rfl rfl) ?_
  rw [ex_b, AesGcm128.A.br_to _ _ _ 63168 (by rfl)]; rintro -
  refine w_14c0 hP hrun hno hCL ?_ ?_ ?_ hal hG
  · simp (config := { decide := true }) only [upd_apply, if_false, h19]
  · simp (config := { decide := true }) only [upd_apply, if_false, h20]
  · simp (config := { decide := true }) only [upd_apply, if_true]
    split <;> simp

/-- `0x14a0`: path A (`ares ≠ 0`): flush the AAD block into `Xi`, `w0 = 1`, then `0x14c0`. -/
theorem w_A (hctx : ctx.toNat + 448 ≤ 2 ^ 48) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (h19 : r 19#5 = ctx)
    (h20 : r 20#5 = 16#64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 63136) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  -- 149: ldp x4, x5, [x19, #0x40]
  by_cases c : (m.canRead (ctx + 0x40#64) 8 && m.canRead (ctx + 0x40#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL 149 _ _ rfl rfl) (fx_ldp64_gpr _ _ _ (by decide) _ (by
      rw [h19]; simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL (fD hP hCL 149 _ _ rfl rfl) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by rw [h19]; exact c.1)
    (by rw [h19]; exact c.2), pc4]; rintro -
  -- 150, 151: mov w0, #1; mov w3, #16
  refine Bad.mk hrun hCL (fD hP hCL 150 _ _ rfl rfl) ?_
  rw [ex_movz32 _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 151 _ _ rfl rfl) ?_
  rw [ex_movz32 _ (by decide), pc4]; rintro -
  simp (config := { decide := true }) only [upd_apply, if_false, h19]
  -- 152: stp xzr, xzr, [x19, #0x40]
  by_cases c2 : (m.canWrite (ctx + 0x40#64) 8 && m.canWrite (ctx + 0x40#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL 152 _ _ rfl rfl) (fx_stp_xzr _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h19]; simpa using c2))
  rw [Bool.and_eq_true] at c2
  refine Bad.mk hrun hCL (fD hP hCL 152 _ _ rfl rfl) ?_
  rw [AesGcmAll128.B.ex_stp_xzr _ (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, h19]; exact c2.1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, h19]; exact c2.2), pc4]
  intro hCL1
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, h19] at hCL1 ⊢
  have hG1 : ((m.write64 (ctx + 0x40#64) 0#64).write64 (ctx + 0x40#64 + 8#64) 0#64).read64
      (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
    rw [AesGcmAllFw.add_add_ofNat, rd64_w64 _ (dj_ctx hctx _ _ (by norm_num) (by norm_num)),
      rd64_w64 _ (dj_ctx hctx _ _ (by norm_num) (by norm_num)), hG]
  generalize (m.write64 (ctx + 0x40#64) 0#64).write64 (ctx + 0x40#64 + 8#64) 0#64 = m1 at hG1 hCL1 ⊢
  clear hCL c c2 hG
  -- 153: ldr w24, [x19, #0xc]
  by_cases c : m1.canRead (ctx + 0xc#64) 4 = true
  swap
  · exact Bad.fault (fD hP hCL1 153 _ _ rfl rfl) (fx_ldrw _ _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h19]; simpa using c))
  refine Bad.mk hrun hCL1 (fD hP hCL1 153 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ldrw _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, h19]; exact c), pc4]
  rintro -
  simp (config := { decide := true }) only [upd_apply, if_false, h19]
  -- 154: str wzr, [x19, #0x17c]
  by_cases c2 : m1.canWrite (ctx + 0x17c#64) 4 = true
  swap
  · exact Bad.fault (fD hP hCL1 154 _ _ rfl rfl) (fx_strw_zr _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h19]; simpa using c2))
  refine Bad.mk hrun hCL1 (fD hP hCL1 154 _ _ rfl rfl) ?_
  rw [ex_strw_zr _ (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, h19]; exact c2), pc4]
  intro hCL2
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, h19] at hCL2 ⊢
  have hG2 : (m1.write32 (ctx + 0x17c#64) 0#32).read64 (ctx + 0x168#64) =
      pl.base + BitVec.ofNat 64 0x3820 := by
    rw [rd64_w32 _ (dj_ctx hctx _ _ (by norm_num) (by norm_num)), hG1]
  generalize m1.write32 (ctx + 0x17c#64) 0#32 = m2 at hG2 hCL2 ⊢
  clear hCL1 c c2 hG1
  -- 155: stp x4, x5, [x19, #0x190]
  by_cases c3 : (m2.canWrite (ctx + 0x190#64) 8 && m2.canWrite (ctx + 0x190#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL2 155 _ _ rfl rfl) (fx_stp64_gpr _ _ _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h19]; simpa using c3))
  rw [Bool.and_eq_true] at c3
  refine Bad.mk hrun hCL2 (fD hP hCL2 155 _ _ rfl rfl) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, h19]; exact c3.1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, h19]; exact c3.2), pc4]
  intro hCL3
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, h19] at hCL3 ⊢
  have key : ∀ a b : BitVec 64, ((m2.write64 (ctx + 0x190#64) a).write64 (ctx + 0x190#64 + 8#64)
      b).read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
    intro a b
    rw [AesGcmAllFw.add_add_ofNat, rd64_w64 _ (dj_ctx hctx _ _ (by norm_num) (by norm_num)),
      rd64_w64 _ (dj_ctx hctx _ _ (by norm_num) (by norm_num)), hG2]
  -- 156: rev w24, w24
  refine Bad.mk hrun hCL3 (fD hP hCL3 156 _ _ rfl rfl) ?_
  rw [AesGcmAll128.B.ex_rev_w _ _ (by decide) (by decide), pc4]; rintro -
  refine w_14c0 hP hrun hno hCL3 ?_ ?_ ?_ hal (key _ _)
  · simp (config := { decide := true }) only [upd_apply, if_false, h19]
  · simp (config := { decide := true }) only [upd_apply, if_false, h20]
  · right; simp (config := { decide := true }) only [upd_apply, if_false, if_true]

end

end AesGcmPmullV2

end
end

section
section
/-! # `CRYPTO_gcm128_decrypt_ctr32`: the head of a call that finds a partial block

Block offsets: `0x12f8` = 62712 (index 43 is the `ret`; the dispatcher starts at index 44 = 62716),
the head byte loop at `0x1320` = 62752 (indices 53 .. 65), its exit at `0x1354` = 62804 (index 66).
With `mres mod 16 = n ≠ 0` and `len = 16`, the loop runs `16 - n` times, leaves `w23 = 0` and falls
through to the `funcs.ghash` call at index 71. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPmullV2

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll

variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem dj_w3 {ctx : BitVec 64} (hctx : ctx.toNat + 448 ≤ 2 ^ 48) (w : BitVec 64)
    (hw : w.toNat < 2 ^ 32) : Dj (ctx + w + 0x190#64) 1 (ctx + 0x168#64) := by
  unfold Dj
  have e1 : (ctx + w + 0x190#64).toNat = ctx.toNat + w.toNat + 400 := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (a := ctx.toNat + w.toNat) (by omega)]
    exact Nat.mod_eq_of_lt (by simp; omega)
  have e2 : (ctx + 0x168#64).toNat = ctx.toNat + 360 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [e1, e2]; omega

theorem w32_add1 (a : Nat) (h : a + 1 < 2 ^ 32) :
    (((BitVec.ofNat 64 a).truncate 32 : BitVec 32) + (0x001#12 : BitVec 12).zeroExtend 32
      ).zeroExtend 64 = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

theorem zext_trunc_lt (x : BitVec 64) : ((x.truncate 32).zeroExtend 64 : BitVec 64).toNat < 2 ^ 32 := by
  simp [BitVec.toNat_setWidth]; omega

section
variable (hP : opensslDebianAesGcmAllLib.Placeable pl) {S : State} (hrun : S.status = .Running)
  [hc : Fact (CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)] (hno : cpu.has V2.Hwcap.PMULL = false)
  {ctx : BitVec 64}
include hP hrun hno

/-- `0x1354`: the loop has left `w23 = 0`: load `funcs.ghash` and call it. -/
theorem w_66 {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (h19 : r 19#5 = ctx)
    (h23 : r 23#5 = 0#64)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 62804) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  refine Bad.mk hrun hCL (fD hP hCL 66 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_cbzW _ _ (by decide), h23, if_neg (by decide), pc4]; rintro -
  -- 67: ldr x4, [x19, #0x168]
  by_cases c : m.canRead (r 19#5 + 0x168#64) 8 = true
  swap
  · exact Bad.fault (fD hP hCL 67 _ _ rfl rfl) (fx_ldr64 _ _ (by decide) _ (by simpa using c))
  refine Bad.mk hrun hCL (fD hP hCL 67 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ c, pc4, h19, hG]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 68 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 69 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 70 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]; rintro -
  exact call_gh hP hrun hno (i := 71) rfl rfl hCL
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true])

/-- The head byte loop with `j` of its `16 - n` bytes done. -/
theorem loopD (hctx : ctx.toNat + 448 ≤ 2 ^ 48) {a : BitVec 64}
    (hA : ∀ j, j < 16 → Dj (a + BitVec.ofNat 64 j) 1 (ctx + 0x168#64)) {n : Nat} (hn1 : 1 ≤ n)
    (hn : n < 16) :
    ∀ (d j : Nat), j + d = 16 - n → 1 ≤ d → ∀ (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
      (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128), (P pl ex).CodeLoaded m →
      r 19#5 = ctx → r 23#5 = BitVec.ofNat 64 (n + j) → r 20#5 = BitVec.ofNat 64 (16 - j) →
      r 21#5 = a + BitVec.ofNat 64 j → r 22#5 = a + BitVec.ofNat 64 j →
      m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 →
      Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 62752) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  intro d
  induction d with
  | zero => intro j _ h1; omega
  | succ d ih =>
    intro j hjd _ r sp ps m v hCL h19 h23 h20 h21 h22 hG
    -- 53: add x1, x19, w3, uxtw
    refine Bad.mk hrun hCL (fD hP hCL 53 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_add_uxtw _ _ _ (by decide) (by decide) (by decide), pc4, h19]; rintro -
    have hw3 := zext_trunc_lt (r 3#5)
    generalize ((r 3#5).truncate 32).zeroExtend 64 = w3 at hw3 ⊢
    -- 54: ldrb w0, [x21], #1
    by_cases c : m.canRead (a + BitVec.ofNat 64 j) 1 = true
    swap
    · exact Bad.fault (fD hP hCL 54 _ _ rfl rfl) (fx_ldrb_post _ _ (by decide) _ (by
        simp (config := { decide := true }) only [upd_apply, if_false, h21]; simpa using c))
    refine Bad.mk hrun hCL (fD hP hCL 54 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_ldrb_post1 _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h21]; exact c), pc4]
    rintro -
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h21]
    rw [show a + BitVec.ofNat 64 j + 1#64 = a + BitVec.ofNat 64 (j + 1) from add_add_ofNat _ _ 1]
    -- 55: add x2, x19, w23, uxtw
    refine Bad.mk hrun hCL (fD hP hCL 55 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_add_uxtw _ _ _ (by decide) (by decide) (by decide), pc4]; rintro -
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h23]
    rw [show ((BitVec.ofNat 64 (n + j)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (n + j) from by
        apply BitVec.eq_of_toNat_eq; simp; omega]
    -- 56: add w23, w23, #1
    refine Bad.mk hrun hCL (fD hP hCL 56 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_add_imm32 _ _ (by decide) (by decide), pc4]; rintro -
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    rw [w32_add1 (n + j) (by omega)]
    -- 57: sub x20, x20, #1
    refine Bad.mk hrun hCL (fD hP hCL 57 _ _ rfl rfl) ?_
    rw [ex_sub_imm _ _ (by decide) (by decide), pc4]; rintro -
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h20]
    rw [show BitVec.ofNat 64 (16 - j) - (0x001#12 : BitVec 12).zeroExtend 64 =
      BitVec.ofNat 64 (16 - (j + 1)) from by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub]
        omega]
    -- 58: ands w23, w23, #15
    refine Bad.mk hrun hCL (fD hP hCL 58 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_ands32 _ _ (by decide) (by decide), pc4]; rintro -
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have eand : (BitVec.ofNat 64 (n + j + 1)).truncate 32 &&&
        (0x0000000f0000000f#64 : BitVec 64).truncate 32 =
        BitVec.ofNat 32 ((n + j + 1) % 16) := by
      rw [show (0x0000000f0000000f#64 : BitVec 64).truncate 32 = 15#32 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        show (15 : Nat) % 2 ^ 32 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [eand, show (BitVec.ofNat 32 ((n + j + 1) % 16)).zeroExtend 64 =
      BitVec.ofNat 64 ((n + j + 1) % 16) from by
        apply BitVec.eq_of_toNat_eq; simp; omega]
    -- 59: strb w0, [x1, #400]
    by_cases c2 : m.canWrite (ctx + w3 + 0x190#64) 1 = true
    swap
    · exact Bad.fault (fD hP hCL 59 _ _ rfl rfl) (fx_strb_off _ _ (by decide) _ (by
        simp (config := { decide := true }) only [upd_apply, if_false, if_true]; simpa using c2))
    refine Bad.mk hrun hCL (fD hP hCL 59 _ _ rfl rfl) ?_
    rw [ex_strb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c2), pc4]
    intro hCL1
    simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true] at hCL1 ⊢
    have hG1 : ∀ b, (m.write8 (ctx + w3 + 0x190#64) b).read64 (ctx + 0x168#64) =
        pl.base + BitVec.ofNat 64 0x3820 := fun b => by rw [rd64_w8 _ (dj_w3 hctx w3 hw3), hG]
    generalize hb : (m.write8 (ctx + w3 + 0x190#64) _) = m1 at hCL1 ⊢
    have hG1' : m1.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
      rw [← hb]; exact hG1 _
    clear hb hG1 hG c c2 hCL
    -- 60: add w3, w3, #1
    refine Bad.mk hrun hCL1 (fD hP hCL1 60 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_add_imm32 _ _ (by decide) (by decide), pc4]; rintro -
    -- 61: ccmp x20, #0, #4, ne
    refine Bad.mk hrun hCL1 (fD hP hCL1 61 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_ccmpI0 _ (by decide), pc4]; rintro -
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have hcond : ConditionHolds .NE
        (if ConditionHolds .NE
            ({ n := (BitVec.ofNat 32 ((n + j + 1) % 16)).msb,
               z := BitVec.ofNat 32 ((n + j + 1) % 16) == 0#32, c := false, v := false } : PState) =
              true
          then (AddWithCarry64 (BitVec.ofNat 64 (16 - (j + 1))) (~~~0#64) true).2
          else PState.ofBits4 0x4#4) = decide (j + 1 < 16 - n) := by
      have c1 : ConditionHolds .NE
          ({ n := (BitVec.ofNat 32 ((n + j + 1) % 16)).msb,
             z := BitVec.ofNat 32 ((n + j + 1) % 16) == 0#32, c := false, v := false } : PState) =
          decide ((n + j + 1) % 16 ≠ 0) := by
        show (!(BitVec.ofNat 32 ((n + j + 1) % 16) == 0#32)) = _
        by_cases c : (n + j + 1) % 16 = 0
        · rw [c]; rfl
        · rw [decide_eq_true c, Bool.not_eq_true', beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj,
            BitVec.toNat_ofNat]
          simp only [BitVec.toNat_ofNat, Nat.zero_mod]
          omega
      rw [c1]
      by_cases c : (n + j + 1) % 16 = 0
      · rw [if_neg (by simp [c]), show ConditionHolds .NE (PState.ofBits4 0x4#4) = false from by
          decide]
        symm; rw [decide_eq_false_iff_not]; omega
      · rw [if_pos (decide_eq_true c), ne_cmp, decide_eq_decide, Ne, ← BitVec.toNat_inj,
          BitVec.toNat_ofNat]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        omega
    generalize (if ConditionHolds .NE
        ({ n := (BitVec.ofNat 32 ((n + j + 1) % 16)).msb,
           z := BitVec.ofNat 32 ((n + j + 1) % 16) == 0#32, c := false, v := false } : PState) = true
      then (AddWithCarry64 (BitVec.ofNat 64 (16 - (j + 1))) (~~~0#64) true).2
      else PState.ofBits4 0x4#4) = ps1 at hcond ⊢
    -- 62: ldrb w1, [x2, #16]
    by_cases c3 : m1.canRead (ctx + BitVec.ofNat 64 (n + j) + 0x10#64) 1 = true
    swap
    · exact Bad.fault (fD hP hCL1 62 _ _ rfl rfl) (fx_ldrb _ _ (by decide) _ (by
        simp (config := { decide := true }) only [upd_apply, if_false, if_true]; simpa using c3))
    refine Bad.mk hrun hCL1 (fD hP hCL1 62 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_ldrb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c3), pc4]
    rintro -
    -- 63: eor w0, w0, w1
    refine Bad.mk hrun hCL1 (fD hP hCL1 63 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_eor32 _ _ _ (by decide) (by decide) (by decide), pc4]; rintro -
    -- 64: strb w0, [x22], #1
    by_cases c4 : m1.canWrite (a + BitVec.ofNat 64 j) 1 = true
    swap
    · exact Bad.fault (fD hP hCL1 64 _ _ rfl rfl) (fx_strb_post _ _ (by decide) _ (by
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]
        simpa using c4))
    refine Bad.mk hrun hCL1 (fD hP hCL1 64 _ _ rfl rfl) ?_
    rw [ex_strb_post1 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]; exact c4), pc4]
    intro hCL2
    simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true, h22] at hCL2 ⊢
    rw [show a + BitVec.ofNat 64 j + 1#64 = a + BitVec.ofNat 64 (j + 1) from add_add_ofNat _ _ 1]
    have hG2 : ∀ b, (m1.write8 (a + BitVec.ofNat 64 j) b).read64 (ctx + 0x168#64) =
        pl.base + BitVec.ofNat 64 0x3820 := fun b => by
      rw [rd64_w8 _ (hA j (by omega)), hG1']
    generalize hb : (m1.write8 (a + BitVec.ofNat 64 j) _) = m2 at hCL2 ⊢
    have hG2' : m2.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
      rw [← hb]; exact hG2 _
    clear hb hG2 hG1' c3 c4 hCL1
    -- 65: b.ne
    refine Bad.mk hrun hCL2 (fD hP hCL2 65 _ _ rfl rfl) ?_
    rw [ex_bcond, hcond]; rintro -
    by_cases hlast : j + 1 < 16 - n
    · rw [if_pos (decide_eq_true hlast), AesGcm128.A.br_to _ _ _ 62752 (by rfl)]
      refine ih (j + 1) (by omega) (by omega) _ _ _ m2 v hCL2 ?_ ?_ ?_ ?_ ?_ hG2'
      all_goals
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
      · rw [show (n + j + 1) % 16 = n + (j + 1) by omega]
    · rw [if_neg (by rw [decide_eq_true_eq]; exact hlast), pc4]
      refine w_66 hP hrun hno hCL2 ?_ ?_ hG2'
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
        rw [show (n + j + 1) % 16 = 0 by omega]

/-- `0x1304`: `ands w23, w3, #15; rev w24, w24; b.eq` to path B, else the head loop. -/
theorem w_46 (hctx : ctx.toNat + 448 ≤ 2 ^ 48) {a : BitVec 64}
    (hA : ∀ j, j < 16 → Dj (a + BitVec.ofNat 64 j) 1 (ctx + 0x168#64))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (h19 : r 19#5 = ctx)
    (h20 : r 20#5 = 16#64) (h21 : r 21#5 = a) (h22 : r 22#5 = a) (hal : (sp &&& 0b1111#64) = 0#64)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 62724) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  refine Bad.mk hrun hCL (fD hP hCL 46 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ands32 _ _ (by decide) (by decide), pc4]; rintro -
  have hlt : ((r 3#5).truncate 32 &&& (0x0000000f0000000f#64 : BitVec 64).truncate 32).toNat < 16 := by
    rw [show (0x0000000f0000000f#64 : BitVec 64).truncate 32 = 15#32 from rfl, BitVec.toNat_and]
    have := Nat.and_le_right (n := ((r 3#5).truncate 32).toNat) (m := (15#32 : BitVec 32).toNat)
    simp only [BitVec.toNat_ofNat] at this ⊢
    omega
  generalize (r 3#5).truncate 32 &&& (0x0000000f0000000f#64 : BitVec 64).truncate 32 = y at hlt ⊢
  refine Bad.mk hrun hCL (fD hP hCL 47 _ _ rfl rfl) ?_
  rw [AesGcmAll128.B.ex_rev_w _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 48 _ _ rfl rfl) ?_
  rw [ex_bcond]; rintro -
  by_cases hy : y = 0#32
  · subst hy
    rw [if_pos (by decide), AesGcm128.A.br_to _ _ _ 63228 (by rfl)]
    refine w_B hP hrun hno hCL ?_ ?_ hal hG
    · simp (config := { decide := true }) only [upd_apply, if_false, h19]
    · simp (config := { decide := true }) only [upd_apply, if_false, h20]
  rw [if_neg (by simp [ConditionHolds, hy]), pc4]
  have hy1 : 1 ≤ y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with e | e
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) hy
    · exact e
  -- 49: cbz x20
  refine Bad.mk hrun hCL (fD hP hCL 49 _ _ rfl rfl) ?_
  rw [ex_cbz _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, h20]
  rw [pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 50 _ _ rfl rfl) ?_
  rw [ex_nop, pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 51 _ _ rfl rfl) ?_
  rw [ex_nop, pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 52 _ _ rfl rfl) ?_
  rw [ex_nop, pc4]; rintro -
  refine loopD hP hrun hno hctx hA (n := y.toNat) hy1 hlt (16 - y.toNat) 0 (by omega) (by omega)
    _ _ _ _ _ hCL ?_ ?_ ?_ ?_ ?_ hG
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h20,
    h21, h22]
  · apply BitVec.eq_of_toNat_eq; simp
  · simp
  · simp

/-- `0x12fc`: path D entry (`ares = 0`): load `mres` and `Yi[3]`. -/
theorem w_44 (hctx : ctx.toNat + 448 ≤ 2 ^ 48) {a : BitVec 64}
    (hA : ∀ j, j < 16 → Dj (a + BitVec.ofNat 64 j) 1 (ctx + 0x168#64))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (h19 : r 19#5 = ctx)
    (h20 : r 20#5 = 16#64) (h21 : r 21#5 = a) (h22 : r 22#5 = a) (hal : (sp &&& 0b1111#64) = 0#64)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 62716) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  -- 44: ldr w3, [x19, #0x178]
  by_cases c : m.canRead (r 19#5 + 0x178#64) 4 = true
  swap
  · exact Bad.fault (fD hP hCL 44 _ _ rfl rfl) (fx_ldrw _ _ (by decide) _ (by simpa using c))
  refine Bad.mk hrun hCL (fD hP hCL 44 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ldrw _ _ (by decide) (by decide) _ c, pc4]; rintro -
  -- 45: ldr w24, [x19, #0xc]
  by_cases c2 : m.canRead (r 19#5 + 0xc#64) 4 = true
  swap
  · exact Bad.fault (fD hP hCL 45 _ _ rfl rfl) (fx_ldrw _ _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false]; simpa using c2))
  refine Bad.mk hrun hCL (fD hP hCL 45 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ldrw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false]; exact c2), pc4]; rintro -
  refine w_46 hP hrun hno hctx hA hCL ?_ ?_ ?_ ?_ hal hG
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, h19, h20, h21, h22]

end

end AesGcmPmullV2

end
end

section
section
/-! # `CRYPTO_gcm128_decrypt_ctr32`: the prologue and the overflow exit

Indices 0 .. 22 of the function: the frame (`stp x29, x30, [sp, #-0x70]!` and four more pairs),
the length check (`b.hi` to the overflow exit at index 182 = `0x1524`), the store of the new total
length and the dispatch on `ares` (index 21) and on `len` (index 22). The overflow exit returns
`-1` through the epilogue at index 31 = `0x12c8` to the saved `x30`, which the caller set to a
misaligned address inside the text block: the run halts there with `w0 ≠ 0`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPmullV2

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll

variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem dj_off (q Y : BitVec 64) (o n : Nat) (hq : q.toNat + 112 < 2 ^ 64)
    (hY : Y.toNat + 8 ≤ 2 ^ 64) (ho : o + n ≤ 112)
    (h : q.toNat + o + n ≤ Y.toNat ∨ Y.toNat + 8 ≤ q.toNat + o) :
    Dj (q + BitVec.ofNat 64 o) n Y := by
  unfold Dj
  have e1 : (q + BitVec.ofNat 64 o).toNat = q.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (a := o) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e1]; omega

theorem stp_keep {m : Memory} (q Y : BitVec 64) (o : Nat) (x y X : BitVec 64)
    (hq : q.toNat + 112 < 2 ^ 64) (hY : Y.toNat + 8 ≤ 2 ^ 64) (ho : o + 16 ≤ 112)
    (h : q.toNat + o + 16 ≤ Y.toNat ∨ Y.toNat + 8 ≤ q.toNat + o) (hm : m.read64 Y = X) :
    ((m.write64 (q + BitVec.ofNat 64 o) x).write64 (q + BitVec.ofNat 64 o + 8#64) y).read64 Y = X := by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
    rd64_w64 _ (dj_off q Y (o + 8) 8 hq hY (by omega) (by omega)),
    rd64_w64 _ (dj_off q Y o 8 hq hY (by omega) (by omega)), hm]

theorem toNat_ctx360 {ctx : BitVec 64} (hctx : ctx.toNat + 448 ≤ 2 ^ 48) :
    (ctx + 0x168#64).toNat = ctx.toNat + 360 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)

theorem toNat_add8 {q : BitVec 64} (hq : q.toNat + 112 < 2 ^ 64) :
    (q + 8#64).toNat = q.toNat + 8 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)

theorem al_sub {sp : BitVec 64} (hal : (sp &&& 0b1111#64) = 0#64) :
    ((sp + 0xffffffffffffff90#64) &&& 0b1111#64) = 0#64 := by
  have h1 : sp.toNat % 16 = 0 := by
    have := congrArg BitVec.toNat hal
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

section
variable (hP : opensslDebianAesGcmAllLib.Placeable pl) {S : State} (hrun : S.status = .Running)
  [hc : Fact (CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)] (hno : cpu.has V2.Hwcap.PMULL = false)
  {ctx : BitVec 64}
include hP hrun

/-- `0x1524`: `mov w0, #-1`, then the epilogue returns to the saved `x30`. -/
theorem w_ovf {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (hal : (sp &&& 0b1111#64) = 0#64)
    (hL : m.read64 (sp + 8#64) = pl.base + BitVec.ofNat 64 62542) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 63268) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  refine Bad.mk hrun hCL (fD hP hCL 182 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_movn32 _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 183 _ _ rfl rfl) ?_
  rw [ex_b, AesGcm128.A.br_to _ _ _ 62664 (by rfl)]; rintro -
  -- 31 .. 33: ldp from the frame
  by_cases c : (m.canRead (sp + 0x10#64) 8 && m.canRead (sp + 0x10#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL 31 _ _ rfl rfl) (fx_ldp64_sp _ _ _ hal (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL (fD hP hCL 31 _ _ rfl rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal c.1 c.2, pc4]; rintro -
  by_cases c : (m.canRead (sp + 0x20#64) 8 && m.canRead (sp + 0x20#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL 32 _ _ rfl rfl) (fx_ldp64_sp _ _ _ hal (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL (fD hP hCL 32 _ _ rfl rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal c.1 c.2, pc4]; rintro -
  by_cases c : (m.canRead (sp + 0x40#64) 8 && m.canRead (sp + 0x40#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL 33 _ _ rfl rfl) (fx_ldp64_sp _ _ _ hal (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL (fD hP hCL 33 _ _ rfl rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal c.1 c.2, pc4]; rintro -
  -- 34: ldp x29, x30, [sp], #0x70
  by_cases c : (m.canRead sp 8 && m.canRead (sp + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL 34 _ _ rfl rfl) (fx_ldp64_post_sp _ _ _ hal (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL (fD hP hCL 34 _ _ rfl rfl) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hal c.1 c.2, pc4, hL]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 35 _ _ rfl rfl) ?_
  rw [ex_hint, pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 36 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 37 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 38 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 39 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 40 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 41 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 42 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 43 _ _ rfl rfl) ?_
  rw [ex_ret]; rintro -
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine bad_halt ?_ ?_ ?_
  · rintro ⟨-, -, h0⟩
    simp (config := { decide := true }) only [State.readReg32, mkS_readGpr, upd_apply, if_false,
      if_true] at h0
  · exact hook_none_in hP ex (by norm_num)
  · have h4 := base_mod4 hP
    rw [mkS_pc, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

include hno

/-- After the length check: the rest of the frame, the new length, the dispatch on `ares` and on
`len`. -/
theorem w_14 (hctx : ctx.toNat + 448 ≤ 2 ^ 48) {a : BitVec 64}
    (hA : ∀ j, j < 16 → Dj (a + BitVec.ofNat 64 j) 1 (ctx + 0x168#64))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (hal : (sp &&& 0b1111#64) = 0#64)
    (hq : sp.toNat + 112 ≤ 2 ^ 48)
    (hdj : ctx.toNat + 448 ≤ sp.toNat ∨ sp.toNat + 112 ≤ ctx.toNat)
    (h19 : r 19#5 = ctx) (h21 : r 21#5 = a) (h2 : r 2#5 = a) (h3 : r 3#5 = 16#64)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 62596) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  have eY := toNat_ctx360 hctx
  -- 14: stp x23, x24, [sp, #0x30]
  by_cases c : (m.canWrite (sp + 0x30#64) 8 && m.canWrite (sp + 0x30#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL 14 _ _ rfl rfl) (fx_stp64_sp _ _ _ hal (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL (fD hP hCL 14 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hal c.1 c.2, pc4]
  intro hCL1; simp only [mkS_mem] at hCL1
  have k := fun x y => stp_keep (m := m) sp (ctx + 0x168#64) 48 x y _ (by omega) (by omega)
    (by omega) (by omega) hG
  generalize hb : (m.write64 (sp + 0x30#64) _).write64 _ _ = m1 at hCL1 ⊢
  have hG1 : m1.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
    rw [← hb]; exact k _ _
  clear k hb hG c hCL
  refine Bad.mk hrun hCL1 (fD hP hCL1 15 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL1 (fD hP hCL1 16 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  -- 17: stp x27, x28, [sp, #0x50]
  by_cases c : (m1.canWrite (sp + 0x50#64) 8 && m1.canWrite (sp + 0x50#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL1 17 _ _ rfl rfl) (fx_stp64_sp _ _ _ hal (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL1 (fD hP hCL1 17 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hal c.1 c.2, pc4]
  intro hCL2; simp only [mkS_mem] at hCL2
  have k := fun x y => stp_keep (m := m1) sp (ctx + 0x168#64) 80 x y _ (by omega) (by omega)
    (by omega) (by omega) hG1
  generalize hb : (m1.write64 (sp + 0x50#64) _).write64 _ _ = m2 at hCL2 ⊢
  have hG2 : m2.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
    rw [← hb]; exact k _ _
  clear k hb hG1 c hCL1
  refine Bad.mk hrun hCL2 (fD hP hCL2 18 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  -- 19: ldr w1, [x19, #0x17c]
  by_cases c : m2.canRead (ctx + 0x17c#64) 4 = true
  swap
  · exact Bad.fault (fD hP hCL2 19 _ _ rfl rfl) (fx_ldrw _ _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h19]; simpa using c))
  refine Bad.mk hrun hCL2 (fD hP hCL2 19 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ldrw _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, h19]; exact c), pc4]
  rintro -
  -- 20: str x0, [x19, #0x38]
  by_cases c2 : m2.canWrite (ctx + 0x38#64) 8 = true
  swap
  · exact Bad.fault (fD hP hCL2 20 _ _ rfl rfl) (fx_str64_gpr _ _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h19]; simpa using c2))
  refine Bad.mk hrun hCL2 (fD hP hCL2 20 _ _ rfl rfl) ?_
  rw [ex_str64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, h19]; exact c2), pc4]
  intro hCL3
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, h19] at hCL3 ⊢
  have k : ∀ x, (m2.write64 (ctx + 0x38#64) x).read64 (ctx + 0x168#64) =
      pl.base + BitVec.ofNat 64 0x3820 := fun x => by
    rw [rd64_w64 _ (dj_ctx hctx 56 8 (by norm_num) (by norm_num)), hG2]
  generalize hb : m2.write64 (ctx + 0x38#64) _ = m3 at hCL3 ⊢
  have hG3 : m3.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
    rw [← hb]; exact k _
  clear k hb hG2 c c2 hCL2
  -- 21: cbz w1 → 0x12fc
  refine Bad.mk hrun hCL3 (fD hP hCL3 21 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_cbzW _ _ (by decide)]; rintro -
  split
  · rw [AesGcm128.A.br_to _ _ _ 62716 (by rfl)]
    refine w_44 hP hrun hno hctx hA hCL3 ?_ ?_ ?_ ?_ hal hG3
    all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h21,
      h2, h3]
  rw [pc4]
  -- 22: cbnz x3 → 0x14a0
  refine Bad.mk hrun hCL3 (fD hP hCL3 22 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_cbnz64 _ (by decide)]; rintro -
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, h3]
  rw [AesGcm128.A.br_to _ _ _ 63136 (by rfl)]
  refine w_A hP hrun hno hctx hCL3 ?_ ?_ hal hG3
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h3]

/-- `0x124c`: `adds x0, x0, x3; ccmp x0, x1, #2, cc; b.hi` to the overflow exit. -/
theorem w_11 (hctx : ctx.toNat + 448 ≤ 2 ^ 48) {a : BitVec 64}
    (hA : ∀ j, j < 16 → Dj (a + BitVec.ofNat 64 j) 1 (ctx + 0x168#64))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (hal : (sp &&& 0b1111#64) = 0#64)
    (hq : sp.toNat + 112 ≤ 2 ^ 48)
    (hdj : ctx.toNat + 448 ≤ sp.toNat ∨ sp.toNat + 112 ≤ ctx.toNat)
    (h19 : r 19#5 = ctx) (h21 : r 21#5 = a) (h2 : r 2#5 = a) (h3 : r 3#5 = 16#64)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820)
    (hL : m.read64 (sp + 8#64) = pl.base + BitVec.ofNat 64 62542) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 62584) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  refine Bad.mk hrun hCL (fD hP hCL 11 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_adds _ _ _ (by decide) (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL (fD hP hCL 12 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ccmpR _ _ (by decide) (by decide), pc4]; rintro -
  -- 13: b.hi → overflow
  refine Bad.mk hrun hCL (fD hP hCL 13 _ _ rfl rfl) ?_
  rw [ex_bcond, AesGcm128.A.br_to _ _ _ 63268 (by rfl)]; rintro -
  split <;> split
  all_goals first
    | (rw [pc4]
       refine w_14 hP hrun hno hctx hA hCL hal hq hdj ?_ ?_ ?_ ?_ hG)
    | exact w_ovf (cpu := cpu) hP hrun hCL hal hL
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h21,
    h2, h3]

/-- The entry: `paciasp`, the frame, the length check. -/
theorem w_entry (hctx : ctx.toNat + 448 ≤ 2 ^ 48) {a : BitVec 64}
    (hA : ∀ j, j < 16 → Dj (a + BitVec.ofNat 64 j) 1 (ctx + 0x168#64))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m) (hal : (sp &&& 0b1111#64) = 0#64)
    (hs1 : 112 ≤ sp.toNat) (hs2 : sp.toNat ≤ 2 ^ 48)
    (hdj : ctx.toNat + 448 ≤ sp.toNat - 112 ∨ sp.toNat ≤ ctx.toNat)
    (h0 : r 0#5 = ctx) (h1 : r 1#5 = a) (h2 : r 2#5 = a) (h3 : r 3#5 = 16#64)
    (h30 : r 30#5 = pl.base + BitVec.ofNat 64 62542)
    (hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820) :
    Bad cpu (P pl ex) (mkS S (pl.base + BitVec.ofNat 64 62540) r sp ps m v) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := hc.out
  have eY := toNat_ctx360 hctx
  refine Bad.mk hrun hCL (fD hP hCL 0 _ _ rfl rfl) ?_
  rw [ex_hint, pc4]; rintro -
  -- 1: stp x29, x30, [sp, #-0x70]!
  by_cases c : (m.canWrite (sp + 0xffffffffffffff90#64) 8 &&
    m.canWrite (sp + 0xffffffffffffff90#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL 1 _ _ rfl rfl) (fx_stp64_pre_sp _ _ _ hal (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL (fD hP hCL 1 _ _ rfl rfl) ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal c.1 c.2, pc4, h30]
  intro hCL1; simp only [mkS_mem] at hCL1
  have hal1 := al_sub hal
  have e1 : (sp + 0xffffffffffffff90#64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  generalize sp + 0xffffffffffffff90#64 = sp1 at e1 hal1 hCL1 ⊢
  have hq : sp1.toNat + 112 < 2 ^ 64 := by omega
  have e8 := toNat_add8 hq
  have hL1 : ((m.write64 sp1 (r 29#5)).write64 (sp1 + 8#64)
      (pl.base + BitVec.ofNat 64 62542)).read64 (sp1 + 8#64) = pl.base + BitVec.ofNat 64 62542 :=
    read64_write64_same _ _ _
  have hG1 : ((m.write64 sp1 (r 29#5)).write64 (sp1 + 8#64)
      (pl.base + BitVec.ofNat 64 62542)).read64 (ctx + 0x168#64) =
      pl.base + BitVec.ofNat 64 0x3820 := by
    have := stp_keep (m := m) sp1 (ctx + 0x168#64) 0 (r 29#5) (pl.base + BitVec.ofNat 64 62542) _
      hq (by omega) (by omega) (by omega) hG
    simpa using this
  generalize (m.write64 sp1 (r 29#5)).write64 (sp1 + 8#64) (pl.base + BitVec.ofNat 64 62542) = m1
    at hL1 hG1 hCL1 ⊢
  clear c hCL hG
  refine Bad.mk hrun hCL1 (fD hP hCL1 2 _ _ rfl rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]; rintro -
  -- 3: stp x19, x20, [sp, #0x10]
  by_cases c : (m1.canWrite (sp1 + 0x10#64) 8 && m1.canWrite (sp1 + 0x10#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL1 3 _ _ rfl rfl) (fx_stp64_sp _ _ _ hal1 (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL1 (fD hP hCL1 3 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hal1 c.1 c.2, pc4]
  intro hCL2; simp only [mkS_mem] at hCL2
  have k := fun x y => stp_keep (m := m1) sp1 (ctx + 0x168#64) 16 x y _ hq (by omega)
    (by omega) (by omega) hG1
  have k' := fun x y => stp_keep (m := m1) sp1 (sp1 + 8#64) 16 x y _ hq (by omega)
    (by omega) (by omega) hL1
  generalize hb : (m1.write64 (sp1 + 0x10#64) _).write64 _ _ = m2 at hCL2 ⊢
  have hG2 : m2.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
    rw [← hb]; exact k _ _
  have hL2 : m2.read64 (sp1 + 8#64) = pl.base + BitVec.ofNat 64 62542 := by
    rw [← hb]; exact k' _ _
  clear k k' hb hG1 hL1 c hCL1
  refine Bad.mk hrun hCL2 (fD hP hCL2 4 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  -- 5: stp x21, x22, [sp, #0x20]
  by_cases c : (m2.canWrite (sp1 + 0x20#64) 8 && m2.canWrite (sp1 + 0x20#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL2 5 _ _ rfl rfl) (fx_stp64_sp _ _ _ hal1 (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL2 (fD hP hCL2 5 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hal1 c.1 c.2, pc4]
  intro hCL3; simp only [mkS_mem] at hCL3
  have k := fun x y => stp_keep (m := m2) sp1 (ctx + 0x168#64) 32 x y _ hq (by omega)
    (by omega) (by omega) hG2
  have k' := fun x y => stp_keep (m := m2) sp1 (sp1 + 8#64) 32 x y _ hq (by omega)
    (by omega) (by omega) hL2
  generalize hb : (m2.write64 (sp1 + 0x20#64) _).write64 _ _ = m3 at hCL3 ⊢
  have hG3 : m3.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
    rw [← hb]; exact k _ _
  have hL3 : m3.read64 (sp1 + 8#64) = pl.base + BitVec.ofNat 64 62542 := by
    rw [← hb]; exact k' _ _
  clear k k' hb hG2 hL2 c hCL2
  refine Bad.mk hrun hCL3 (fD hP hCL3 6 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]; rintro -
  refine Bad.mk hrun hCL3 (fD hP hCL3 7 _ _ rfl rfl) ?_
  rw [ex_orr_imm_xzr _ (by decide), pc4]; rintro -
  -- 8: stp x25, x26, [sp, #0x40]
  by_cases c : (m3.canWrite (sp1 + 0x40#64) 8 && m3.canWrite (sp1 + 0x40#64 + 8#64) 8) = true
  swap
  · exact Bad.fault (fD hP hCL3 8 _ _ rfl rfl) (fx_stp64_sp _ _ _ hal1 (by simpa using c))
  rw [Bool.and_eq_true] at c
  refine Bad.mk hrun hCL3 (fD hP hCL3 8 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hal1 c.1 c.2, pc4]
  intro hCL4; simp only [mkS_mem] at hCL4
  have k := fun x y => stp_keep (m := m3) sp1 (ctx + 0x168#64) 64 x y _ hq (by omega)
    (by omega) (by omega) hG3
  have k' := fun x y => stp_keep (m := m3) sp1 (sp1 + 8#64) 64 x y _ hq (by omega)
    (by omega) (by omega) hL3
  generalize hb : (m3.write64 (sp1 + 0x40#64) _).write64 _ _ = m4 at hCL4 ⊢
  have hG4 : m4.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
    rw [← hb]; exact k _ _
  have hL4 : m4.read64 (sp1 + 8#64) = pl.base + BitVec.ofNat 64 62542 := by
    rw [← hb]; exact k' _ _
  clear k k' hb hG3 hL3 c hCL3
  -- 9: ldr x0, [x0, #0x38]
  by_cases c : m4.canRead (ctx + 0x38#64) 8 = true
  swap
  · exact Bad.fault (fD hP hCL4 9 _ _ rfl rfl) (fx_ldr64 _ _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h0]; simpa using c))
  refine Bad.mk hrun hCL4 (fD hP hCL4 9 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, h0]; exact c), pc4]
  rintro -
  -- 10: ldr x26, [x19, #0x188]
  by_cases c2 : m4.canRead (ctx + 0x188#64) 8 = true
  swap
  · exact Bad.fault (fD hP hCL4 10 _ _ rfl rfl) (fx_ldr64 _ _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h0]; simpa using c2))
  refine Bad.mk hrun hCL4 (fD hP hCL4 10 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, h0]; exact c2),
    pc4]
  rintro -
  refine w_11 hP hrun hno hctx hA hCL4 hal1 (by omega) (by omega) ?_ ?_ ?_ ?_ hG4 hL4
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h0, h1, h2,
    h3]

end

end AesGcmPmullV2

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

theorem within_mono {P Q : SepProp} (h : P ⊢ Q) : UserSpace.within P ⊢ UserSpace.within Q :=
  fun x hx => ⟨h x hx.1, hx.2⟩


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

/-- The `Range` of an owned block, from `within`. -/
theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

theorem rng_memRegion {a : BitVec 64} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (memRegion a n) ∗ F) (hn : 0 < n) : UserSpace.Range a n := by
  have := sat_sep_mono h (AesGcmAllArm.memRegion_range a n)
  rw [sepConj_assoc, sat_pure_sep] at this
  exact this.1 hn

end AesGcmAll128.B

end
end

section
section
/-! # GCTR, GHASH, counters and byte lists: the splitting facts used by `cipher_update` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvUpd

open AesGcmDebian AesGcmDebianAll AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

/-! ## 16-byte chunks -/

/-! ## GCTR, byte by byte -/

section
variable (key : List (BitVec 8)) (hk : (expandedKey key).length = 16 * (rounds key.length + 1))
include hk

end

/-! ## Little-endian fields -/

end AesGcmAllProvUpd

end
end

section
section
/-! # `generic_aes_gcm_cipher_update` (text offset 65344): code, relocations, extra instructions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvUpd

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmAllFw

variable {cpu : V2.Cpu}

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

end

/-! ## GOT accesses to functions of the block, and calls -/

/-! ## The remaining instruction shapes -/

section exec
variable (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
  (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)

end exec

end AesGcmAllProvUpd

end
end

section
section
/-! # Stack cells, little-endian fields, and splitting buffers -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvUpd

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmAllFw

/-! ## Stack cells -/

/-! ## Stores to pairs of cells -/

/-! ## Little-endian fields -/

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

/-! ## Carving a slice out of owned bytes -/

/-! ## Splitting the input and output buffers -/

end AesGcmAllProvUpd

end
end

section
section
/-! # `ghashWord_pmull_of_gcmOk_v2`

Suppose `cfg.pmull = false`. Take the CPU `cpu₀` reporting FP, Advanced SIMD and AES but not PMULL:
it runs `cfg` (`CfgCpu`). Call `CRYPTO_gcm128_decrypt_ctr32` on it, through its contract in `GcmOk`,
with the context at `ctx`, 16 bytes in place at `a`, the CTR function of `cfg.impl`, the stack at
`sp`, and the return address `base + 62542`: misaligned, inside the text block, so every outcome
the contract allows is a running state at a misaligned `pc` with `w0 = 0` (`Good`). But every run
from that state either faults, halts at the return address with `w0 = -1` (the length check), or
reaches `funcs.ghash` (the 8 bytes at `ctx + 360`, which hold the address of `gcm_ghash_v8`), whose
every path executes a 64-bit `PMULL`: `SIGILL` on `cpu₀` (`Bad`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPmullV2

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll
open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep

/-! ## Heap facts -/

theorem within_ex {α : Type} {P R : SepProp} {Q : α → SepProp} {p : α → Prop} {m : Memory}
    (hPQ : P ⊢ ∃∗ x, ⌜p x⌝ ∗ Q x) (h : m ⊨ UserSpace.within P ∗ R) :
    ∃ x, p x ∧ m ⊨ UserSpace.within (Q x) ∗ R := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hr⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp (hPQ h₁ hp)
  obtain ⟨px, hq⟩ := pure_sepConj_holds.mp hx
  exact ⟨x, px, _, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hq, hok⟩, hr⟩, hm⟩

theorem within_rest {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    m ⊨ UserSpace.within B ∗ (UserSpace.within A ∗ R) :=
  Satisfies.of_eq (AesGcmAll128.B.within_split' h) (by ac_rfl)

theorem sepConj_sepExists {α : Type} (P : SepProp) (Q : α → SepProp) :
    (P ∗ ∃∗ x, Q x) = ∃∗ x, (P ∗ Q x) := by
  rw [sepConj_comm, sepExists_sepConj]
  congr 1; funext x; exact sepConj_comm _ _

theorem bytes_rw : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ₛ bs).holds h →
    ∀ i < bs.length, ∃ b, h.phys (a + BitVec.ofNat 64 i) = some (.rw b)
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytes at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singleton a b := hp
    rcases i with _ | i
    · exact ⟨b, by simp [Heap.union, e1, Heap.singleton]⟩
    · obtain ⟨c, hc⟩ := bytes_rw bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | d
      · exact ⟨c, hc⟩
      · rw [e1] at hs
        simp only [Heap.singleton] at hs
        split at hs
        · cases hs; exact ⟨b, rfl⟩
        · cases hs

theorem region_rw (a : BitVec 64) (n : Nat) (h : Heap) (hh : (memRegion a n).holds h)
    (i : Nat) (hi : i < n) (hn : n < 2 ^ 64) : ∃ b, h.phys (a + BitVec.ofNat 64 i) = some (.rw b) := by
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  rw [regionHeap_phys, if_pos]
  · exact ⟨_, rfl⟩
  · rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem sep_ne {P Q F : SepProp} {m : Memory} {y z : BitVec 64}
    (hP : ∀ h, P.holds h → ∃ b, h.phys y = some (.rw b))
    (hQ : ∀ h, Q.holds h → ∃ b, h.phys z = some (.rw b)) (hm : m ⊨ P ∗ Q ∗ F) : y ≠ z := by
  rintro rfl
  obtain ⟨h, hh, -⟩ := hm
  obtain ⟨h1, h23, hd, rfl, hp, hqf⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨h2, h3, -, rfl, hq, -⟩ := SepProp.holds_sepConj_iff.mp hqf
  obtain ⟨b1, e1⟩ := hP h1 hp
  obtain ⟨b2, e2⟩ := hQ h2 hq
  rcases hd.1 y with c | c | ⟨b, c1, -⟩
  · rw [e1] at c; cases c
  · simp only [Heap.union, e2] at c; cases c
  · rw [e1] at c1; cases c1

theorem nat_disj {A B : BitVec 64} {n1 n2 : Nat} (h1 : A.toNat + n1 ≤ 2 ^ 48)
    (h2 : B.toNat + n2 ≤ 2 ^ 48) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (h : ∀ i < n1, ∀ j < n2, A + BitVec.ofNat 64 i ≠ B + BitVec.ofNat 64 j) :
    A.toNat + n1 ≤ B.toNat ∨ B.toNat + n2 ≤ A.toNat := by
  by_contra hc
  have tn : ∀ (X : BitVec 64) (k : Nat), X.toNat + k < 2 ^ 64 →
      (X + BitVec.ofNat 64 k).toNat = X.toNat + k := fun X k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega)]
    exact Nat.mod_eq_of_lt hk
  rcases Nat.le_total A.toNat B.toNat with hab | hab
  · refine h (B.toNat - A.toNat) (by omega) 0 hn2 (BitVec.eq_of_toNat_eq ?_)
    rw [tn _ _ (by omega), tn _ _ (by omega)]; omega
  · refine h 0 hn1 (A.toNat - B.toNat) (by omega) (BitVec.eq_of_toNat_eq ?_)
    rw [tn _ _ (by omega), tn _ _ (by omega)]; omega

/-! ## The CPU -/

/-- FP, Advanced SIMD and AES; no PMULL. -/
def cpu0 : V2.Cpu := ⟨11#64, 0#64, 0#64⟩

theorem cpu0_has : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu0 := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> rfl

instance : Fact (CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu0) := ⟨cpu0_has⟩

theorem cpu0_pmull : cpu0.has V2.Hwcap.PMULL = false := rfl

theorem cpu0_cfg (cfg : GcmCfg) (h : cfg.pmull = false) : CfgCpu cpu0 cfg :=
  ⟨⟨rfl, rfl⟩, fun _ => rfl, fun e => by rw [h] at e; cases e⟩

/-- The CTR function of a context keyed for `impl`. -/
def ctrFn (pl : Placement) : AesImpl → BitVec 64
  | .v8 => opensslDebianAesGcmAllLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks"
  | .c => opensslDebianAesGcmAllLib.fnAddr pl "ossl_bsaes_ctr32_encrypt_blocks"

theorem ctrFn_ok (pl : Placement) (impl : AesImpl) : CtrFnOk cpu0 pl impl (ctrFn pl impl) := by
  cases impl
  · exact Or.inl rfl
  · rfl

/-! ## The entry state -/

/-- The registers at the call: `x0 = ctx`, `x1 = x2 = a`, `x3 = 16`, `x4` the CTR function,
`x30 = base + 62542`. -/
def regs0 (pl : Placement) (impl : AesImpl) (ctx a : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (fun _ => 0#64) 0#5 ctx) 1#5 a) 2#5 a) 3#5 16#64) 4#5
    (ctrFn pl impl)) 30#5 (pl.base + BitVec.ofNat 64 62542)

def S0 : State := { (default : State) with status := .Running }

theorem pre_entails (Rep : GcmRep) (cfg : GcmCfg) (pl : Placement) (ctx ks a sp : BitVec 64)
    (roK : Bool) (cb kb key iv A x : List (BitVec 8)) (ct : Option (List (BitVec 8)))
    (pc : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hpm : cfg.pmull = false) (hcb : cb.length = 448) (hR : Rep cfg pl ctx ks cb ⟨key, some iv, A, ct⟩)
    (hk : KeyOk cfg.impl key kb) (hx : x.length = 16) (hl : (ct.getD []).length + 16 ≤ 2 ^ 36 - 32) :
    ((ctx ↦ₛ cb) ∗ bytesIn roK ks kb ∗ (a ↦ₛ x) ∗ memRegion (sp - 1888#64) 1888 ∗ roData pl) ⊢
      (gcmCryptSpec false true 1888 Rep cpu0 pl).pre
        (cfg, roK, ks, kb, key, iv, A, ct, none, x, x)
        (mkS S0 pc (regs0 pl cfg.impl ctx a) sp ps m v) ∗ roData pl := by
  have e0 : (mkS S0 pc (regs0 pl cfg.impl ctx a) sp ps m v).readReg64 .x0 = ctx := rfl
  have e1 : (mkS S0 pc (regs0 pl cfg.impl ctx a) sp ps m v).readReg64 .x1 = a := rfl
  have e2 : (mkS S0 pc (regs0 pl cfg.impl ctx a) sp ps m v).readReg64 .x2 = a := rfl
  have e3 : (mkS S0 pc (regs0 pl cfg.impl ctx a) sp ps m v).readReg64 .x3 = 16#64 := rfl
  have e4 : (mkS S0 pc (regs0 pl cfg.impl ctx a) sp ps m v).readReg64 .x4 = ctrFn pl cfg.impl := rfl
  simp only [gcmCryptSpec, e0, e1, e2, e3, e4]
  rw [pure_sepConj_eq _ (by
    refine ⟨cpu0_cfg cfg hpm, hk, ?_⟩
    repeat' apply And.intro
    all_goals first
      | trivial
      | rfl
      | (rw [hx]; rfl)
      | (rw [hx]; exact hl)
      | exact fun _ => ctrFn_ok pl cfg.impl)]
  unfold gcmCtx ioPre
  rw [pure_sepConj_eq _ rfl, sepExists_sepConj, sepExists_sepConj]
  intro h hh
  refine SepProp.holds_sepExists_iff.mpr ⟨cb, ?_⟩
  rw [pure_sepConj_eq _ ⟨hcb, hR⟩]
  simpa only [stackFrame, mkS_sp, sepConj_assoc] using hh

/-- The copy. -/
theorem main (Rep : GcmRep) (h : GcmOk Rep) :
    ∀ (cfg : GcmCfg) (pl : Placement) (ex : String → Option (State → State)) (m : Memory)
      (ctx ks a sp : BitVec 64) (roK : Bool) (cb kb key iv A : List (BitVec 8))
      (ct : Option (List (BitVec 8))) (R : SepProp),
      AesGcmDebianAll.EnvOk pl ex →
      (opensslDebianAesGcmAllLib.program pl ex).CodeLoaded m →
      (m ⊨ UserSpace.within ((ctx ↦ₛ cb) ∗ bytesIn roK ks kb ∗ memRegion a 16 ∗
          memRegion (sp - 1888#64) 1888 ∗ roData pl) ∗ R) →
      sp &&& 15#64 = 0#64 →
      Rep cfg pl ctx ks cb ⟨key, some iv, A, ct⟩ → cb.length = 448 → KeyOk cfg.impl key kb →
      (ct.getD []).length + 16 ≤ 2 ^ 36 - 32 →
      uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8").toNat →
      cfg.pmull = true := by
  intro cfg pl ex m ctx ks a sp roK cb kb key iv A ct R hEnv hCL hm hal hR hcb hk hl hG8
  cases hpm : cfg.pmull
  swap
  · rfl
  exfalso
  have hP := hEnv.1
  -- the 16 bytes at `a`
  obtain ⟨x, hx, hmx⟩ := within_ex (p := fun x : List (BitVec 8) => x.length = 16)
    (Q := fun x => (ctx ↦ₛ cb) ∗ bytesIn roK ks kb ∗ (a ↦ₛ x) ∗ memRegion (sp - 1888#64) 1888 ∗
      roData pl) (by
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (memRegion_entails_bytes a 16 (by norm_num)) (Entails.refl _)))) ?_
      rw [sepExists_sepConj, sepConj_sepExists, sepConj_sepExists]
      intro h0 hh
      obtain ⟨bs, hb⟩ := SepProp.holds_sepExists_iff.mp hh
      refine SepProp.holds_sepExists_iff.mpr ⟨bs, ?_⟩
      have e : ((ctx ↦ₛ cb) ∗ bytesIn roK ks kb ∗ (⌜bs.length = 16⌝ ∗ (a ↦ₛ bs)) ∗
          memRegion (sp - 1888#64) 1888 ∗ roData pl) =
          (⌜bs.length = 16⌝ ∗ (ctx ↦ₛ cb) ∗ bytesIn roK ks kb ∗ (a ↦ₛ bs) ∗
          memRegion (sp - 1888#64) 1888 ∗ roData pl) := by ac_rfl
      rw [← e]; exact hb) hm
  -- ranges
  have rc : ctx.toNat + 448 ≤ 2 ^ 48 := by
    have := AesGcmAll128.B.rng_bytes (AesGcmAll128.B.within_split' hmx) (by omega)
    rw [hcb] at this; exact this
  have h1 := within_rest hmx
  have h2 := within_rest h1
  have ra : a.toNat + 16 ≤ 2 ^ 48 := by
    have := AesGcmAll128.B.rng_bytes (AesGcmAll128.B.within_split' h2) (by omega)
    rw [hx] at this; exact this
  have h3 := within_rest h2
  have rs : (sp - 1888#64).toNat + 1888 ≤ 2 ^ 48 :=
    AesGcmAll128.B.rng_memRegion (AesGcmAll128.B.within_split' h3) (by omega)
  have esp : (sp - 1888#64).toNat = sp.toNat - 1888 ∧ 1888 ≤ sp.toNat := by
    rw [BitVec.toNat_sub] at rs ⊢
    simp only [BitVec.toNat_ofNat] at rs ⊢
    omega
  -- disjointness
  have hm0 := AesGcmAll128.B.unwithin hmx
  have dA : ctx.toNat + 448 ≤ a.toNat ∨ a.toNat + 16 ≤ ctx.toNat := by
    refine nat_disj rc ra (by norm_num) (by norm_num) fun i hi j hj => ?_
    refine sep_ne (P := ctx ↦ₛ cb) (Q := a ↦ₛ x)
      (F := bytesIn roK ks kb ∗ memRegion (sp - 1888#64) 1888 ∗ roData pl ∗ R)
      (fun h0 hh => bytes_rw cb ctx h0 hh i (by omega))
      (fun h0 hh => bytes_rw x a h0 hh j (by omega)) (Satisfies.of_eq hm0 (by ac_rfl))
  have dS : ctx.toNat + 448 ≤ (sp - 1888#64).toNat ∨ (sp - 1888#64).toNat + 1888 ≤ ctx.toNat := by
    refine nat_disj rc rs (by norm_num) (by norm_num) fun i hi j hj => ?_
    refine sep_ne (P := ctx ↦ₛ cb) (Q := memRegion (sp - 1888#64) 1888)
      (F := bytesIn roK ks kb ∗ (a ↦ₛ x) ∗ roData pl ∗ R)
      (fun h0 hh => bytes_rw cb ctx h0 hh i (by omega))
      (fun h0 hh => region_rw _ _ h0 hh j hj (by norm_num)) (Satisfies.of_eq hm0 (by ac_rfl))
  -- `funcs.ghash`
  have hG : m.read64 (ctx + 0x168#64) = pl.base + BitVec.ofNat 64 0x3820 := by
    have hrd := readable_of_rw (Satisfies.of_eq hm0 (sepConj_assoc _ _ _))
    have := AesGcmAllProvUpd.read64_uAt hrd 360 (by omega)
    rw [hG8, fnAddr_of sym_ghash] at this
    exact BitVec.eq_of_toNat_eq this
  -- the contract
  have hC := (h.2.2.2.2.2.2.2.2.1).2.2 cpu0 pl ex hEnv
  rw [fnAddr_of sym_dctr] at hC
  have hpre : m ⊨ (UserSpace.Spec.within (withData pl (gcmCryptSpec false true 1888 Rep cpu0 pl))).pre
      (cfg, roK, ks, kb, key, iv, A, ct, none, x, x)
      (mkS S0 (pl.base + BitVec.ofNat 64 62540) (regs0 pl cfg.impl ctx a) sp PState.zero m
        (fun _ => 0#128)) ∗ R :=
    sat_sep_mono hmx (AesGcmAllArm.within_mono (pre_entails Rep cfg pl ctx ks a sp roK cb kb key iv
      A x ct _ _ m _ hpm hcb hR hk hx hl))
  obtain ⟨sf, hst, hout⟩ := hC _ R _ rfl rfl hpre (by simp [hal]) hCL
  -- the walk: no run reaches a `Good` state
  have hbad : Bad cpu0 (P pl ex) (mkS S0 (pl.base + BitVec.ofNat 64 62540) (regs0 pl cfg.impl ctx a)
      sp PState.zero m (fun _ => 0#128)) := by
    refine w_entry hP rfl cpu0_pmull rc (a := a) ?_ hCL hal (by omega) (by omega) ?_ rfl rfl rfl
      rfl rfl hG
    · intro j hj
      unfold Dj
      have ea : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [ea, toNat_ctx360 rc]
      omega
    · omega
  refine hbad sf hst ?_
  -- every outcome is `Good`
  rcases hout with ⟨⟨hpc, -, hrun⟩, -, hpost⟩ | ⟨-, hp⟩ | ⟨c, -, hp⟩ | ⟨-, hp⟩
  · refine ⟨hrun, ?_, ?_⟩
    · rw [hpc]
      show (pl.base + BitVec.ofNat 64 62542).toNat % 4 ≠ 0
      have h4 := base_mod4 hP
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [UserSpace.Spec.within, withData, gcmCryptSpec, sepConj_assoc] at hpost
      exact (sat_pure_sep.mp hpost).1
  · exact (sat_false hp).elim
  · exact (sat_false hp).elim
  · exact (sat_false hp).elim

end AesGcmPmullV2

alias AesGcmDebianAll.ghashWord_pmull_of_gcmOk_v2_dev := AesGcmPmullV2.main

end
end

section
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

theorem solution (Rep : AesGcmDebianAll.GcmRep) (h : AesGcmDebianAll.GcmOk Rep) :
    ∀ (cfg : GcmCfg) (pl : Placement) (ex : String → Option (State → State)) (m : Memory)
      (ctx ks a sp : BitVec 64) (roK : Bool) (cb kb key iv A : List (BitVec 8))
      (ct : Option (List (BitVec 8))) (R : SepProp),
      AesGcmDebianAll.EnvOk pl ex →
      (opensslDebianAesGcmAllLib.program pl ex).CodeLoaded m →
      (m ⊨ UserSpace.within ((ctx ↦ₛ cb) ∗ bytesIn roK ks kb ∗ memRegion a 16 ∗
          memRegion (sp - 1888#64) 1888 ∗ roData pl) ∗ R) →
      sp &&& 15#64 = 0#64 →
      Rep cfg pl ctx ks cb ⟨key, some iv, A, ct⟩ → cb.length = 448 → KeyOk cfg.impl key kb →
      (ct.getD []).length + 16 ≤ 2 ^ 36 - 32 →
      uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8").toNat →
      cfg.pmull = true := by
  apply AesGcmDebianAll.ghashWord_pmull_of_gcmOk_v2_dev <;> assumption

end
