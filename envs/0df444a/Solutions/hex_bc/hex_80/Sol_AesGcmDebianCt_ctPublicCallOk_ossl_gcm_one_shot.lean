-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_ossl_gcm_one_shot
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T09:11:33.941152+00:00
-- url     : https://prove2.me/submissions/ee37cdda-fca5-4d74-9a07-4263f28a39a6

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_14.hex_ce.Def_Arm64_Leakage
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Definitions.hex_36.hex_22.Def_AesGcmDebianCt_OneShotExits
import Theorems.hex_6a.hex_52.Thm_AesGcmDebianCt_ctPublicCallOk_ossl_gcm_aad_update
import Theorems.hex_59.hex_a6.Thm_AesGcmDebianCt_ctPublicCallOk_ossl_gcm_cipher_final
import Theorems.hex_b3.hex_39.Thm_AesGcmDebianCt_ctCallOk_generic_aes_gcm_cipher_update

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

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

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

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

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

open Arm64 Arm64.Obj AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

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


theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

theorem uAt_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  simp only [uAt, unpack64, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
    Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-! ## The provider table in the data object -/

theorem table_bytes (pl : Placement) :
    opensslDebianAesGcmCtLib.patchedData pl (opensslDebianAesGcmCtData[3]'(by decide)) =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map fun i => opensslDebianAesGcmCtLib.text.resolve pl
        (((opensslDebianAesGcmCtData[3]'(by decide)).relocs.map (·.sym)).getD i "")).flatMap
        (leBytes 8) := by
  have e3 : opensslDebianAesGcmCtData[3]'(by decide) =
      { sym := "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro", align := 8, readOnly := true,
        bytes := opensslDebianAesGcmCtPlacedData3, zeroTail := 0,
        relocs := (opensslDebianAesGcmCtData[3]'(by decide)).relocs } := rfl
  have r3 : (opensslDebianAesGcmCtData[3]'(by decide)).relocs = [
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
  have z : opensslDebianAesGcmCtPlacedData3 = List.replicate 96 0#8 := by
    unfold opensslDebianAesGcmCtPlacedData3; rfl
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
    (hs : m ⊨ opensslDebianAesGcmCtLib.dataInit pl ∗ F) (off : Nat) (hoff : off + 8 ≤ 96)
    (w : BitVec 64)
    (hw : ((opensslDebianAesGcmCtLib.patchedData pl
        (opensslDebianAesGcmCtData[3]'(by decide))).drop off).take 8 = leBytes 8 w) :
    m.read64 (tableAddr pl + BitVec.ofNat 64 off) = w ∧
      m.canRead (tableAddr pl + BitVec.ofNat 64 off) 8 = true := by
  have e : opensslDebianAesGcmCtLib.dataInit pl ⊢
      (tableAddr pl ↦ᵣ opensslDebianAesGcmCtLib.patchedData pl
        (opensslDebianAesGcmCtData[3]'(by decide))) ∗
      ((pointsToBytesRO (pl.ρ (opensslDebianAesGcmCtData[0]'(by decide)).sym)
          (opensslDebianAesGcmCtLib.patchedData pl (opensslDebianAesGcmCtData[0]'(by decide)))) ∗
       (pointsToBytesRO (pl.ρ (opensslDebianAesGcmCtData[1]'(by decide)).sym)
          (opensslDebianAesGcmCtLib.patchedData pl (opensslDebianAesGcmCtData[1]'(by decide)))) ∗
       (pointsToBytesRO (pl.ρ (opensslDebianAesGcmCtData[2]'(by decide)).sym)
          (opensslDebianAesGcmCtLib.patchedData pl (opensslDebianAesGcmCtData[2]'(by decide))))) := by
    refine Entails.of_eq ?_
    have hd : opensslDebianAesGcmCtLib.data = opensslDebianAesGcmCtData := by
      unfold opensslDebianAesGcmCtLib; rfl
    unfold PlacedLib.dataInit
    rw [hd]
    have : opensslDebianAesGcmCtData = [opensslDebianAesGcmCtData[0]'(by decide),
        opensslDebianAesGcmCtData[1]'(by decide), opensslDebianAesGcmCtData[2]'(by decide),
        opensslDebianAesGcmCtData[3]'(by decide)] := rfl
    conv_lhs => rw [this]
    have r0 : (opensslDebianAesGcmCtData[0]'(by decide)).readOnly = true := rfl
    have r1 : (opensslDebianAesGcmCtData[1]'(by decide)).readOnly = true := rfl
    have r2 : (opensslDebianAesGcmCtData[2]'(by decide)).readOnly = true := rfl
    have r3 : (opensslDebianAesGcmCtData[3]'(by decide)).readOnly = true := rfl
    have s3 : pl.ρ (opensslDebianAesGcmCtData[3]'(by decide)).sym = tableAddr pl := rfl
    simp only [List.map_cons, List.map_nil, sepAll, r0, r1, r2, r3, s3, if_true,
      Bool.false_eq_true, if_false, sepConj_emp]
    ac_rfl
  have h := Satisfies.of_eq (Q := (tableAddr pl ↦ᵣ opensslDebianAesGcmCtLib.patchedData pl
        (opensslDebianAesGcmCtData[3]'(by decide))) ∗ _) (sat_sep_mono hs e) (sepConj_assoc _ _ _)
  have hR := readable_of_ro h
  have hl : 96 ≤ (opensslDebianAesGcmCtLib.patchedData pl
      (opensslDebianAesGcmCtData[3]'(by decide))).length := by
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

/-! ## The statements' preconditions, unfolded -/

theorem provBytesPre_eq (n : Nat) (pl : Placement) (eb : List (BitVec 8)) (ro : Bool)
    (a : List (BitVec 8)) (s : State) :
    provBytesPre n pl (eb, ro, a) s =
      (⌜(s.readReg64 .x2).toNat = a.length⌝ ∗ provEng pl (s.readReg64 .x0) eb ∗
        bytesIn ro (s.readReg64 .x1) a ∗ stackFrame s n) := rfl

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

/-- `generic_aes_gcm_cipher_update` with the milestone's post. -/
def UpdateCall2 (off : Nat) : Prop := CallCT pl ex off 4 provUpdatePre provUpdatePub (provUpdatePost pl)

/-- `ossl_gcm_aad_update` with the goal's post. -/
def ProvAadCall2 (off : Nat) : Prop :=
  CallCT pl ex off 3 (provBytesPre 80) provBytesPub (provBytesPost 80 pl)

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
/-! # `ossl_gcm_one_shot`: constant time, from the relational contracts of the three functions it
calls through the table `armv8_aes_gcm` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem sl_os : Slice 0x1036c [0xd503233f#32, 0xa9bc7bfd#32, 0x910003fd#32, 0xa90153f3#32,
    0xaa0303f4#32, 0xaa0003f3#32, 0xa9025bf5#32, 0xaa0503f5#32, 0xaa0603f6#32, 0xf9407803#32,
    0xf9400863#32, 0xf9001bf7#32, 0xaa0403f7#32, 0xd63f0060#32, 0x34000400#32, 0xf9407a64#32,
    0xaa1503e3#32, 0xaa1703e2#32, 0xaa1403e1#32, 0xaa1303e0#32, 0xf9400c84#32, 0xd63f0080#32,
    0x34000300#32, 0xf9407a62#32, 0xd2800200#32, 0xaa1603e1#32, 0xf9401042#32, 0xf9000e60#32,
    0xaa1303e0#32, 0xd63f0040#32, 0x7100001f#32, 0xf9401bf7#32, 0x1a9f07e0#32] := by
  unfold Slice; decide +kernel

/-- The common tail of both exits. -/
def osRetWords : List (BitVec 32) :=
  [0xa94153f3#32, 0xa9425bf5#32, 0xa8c47bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32,
    0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800010#32, 0xd2800011#32,
    0xd65f03c0#32]

theorem sl_os_ret1 : Slice 0x103f0 osRetWords := by
  unfold Slice osRetWords; decide +kernel

theorem sl_os_ret2 : Slice 0x1042c osRetWords := by
  unfold Slice osRetWords; decide +kernel

theorem sl_os_fail : Slice 0x10424 [0xf9401bf7#32, 0x52800000#32] := by
  unfold Slice; decide +kernel

theorem os_noreloc (off : Nat) (h1 : 0x1036c ≤ off) (h2 : off < 0x10460) :
    T.relocAt? off = none :=
  relocAt_none_of_range (F := 0x1036c) (len := 0xf4) (by decide +kernel) h1 (by omega)

/-! ## The saved registers -/

/-- The registers `ossl_gcm_one_shot` saves, below its entry `sp`. -/
def osSaved (sp : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  ((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
    ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗
    ((sp - 16#64) ↦₆₄ r 23#5)

theorem os_reads {m : Memory} {sp : BitVec 64} {r : BitVec 5 → BitVec 64} {Q : SepProp}
    (h : m ⊨ osSaved sp r ∗ Q) :
    (m.read64 (sp - 64#64) = r 29#5 ∧ m.canRead (sp - 64#64) 8 = true) ∧
    (m.read64 (sp - 56#64) = r 30#5 ∧ m.canRead (sp - 56#64) 8 = true) ∧
    (m.read64 (sp - 48#64) = r 19#5 ∧ m.canRead (sp - 48#64) 8 = true) ∧
    (m.read64 (sp - 40#64) = r 20#5 ∧ m.canRead (sp - 40#64) 8 = true) ∧
    (m.read64 (sp - 32#64) = r 21#5 ∧ m.canRead (sp - 32#64) 8 = true) ∧
    (m.read64 (sp - 24#64) = r 22#5 ∧ m.canRead (sp - 24#64) 8 = true) ∧
    (m.read64 (sp - 16#64) = r 23#5 ∧ m.canRead (sp - 16#64) 8 = true) := by
  unfold osSaved at h
  simp only [sepConj_assoc] at h
  have g : ∀ (a v : BitVec 64) (G : SepProp), (m ⊨ (a ↦₆₄ v) ∗ G) →
      m.read64 a = v ∧ m.canRead a 8 = true := fun a v G h =>
    ⟨(sat64_read h).1, (sat64_read h).2.1⟩
  refine ⟨g _ _ _ h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact g (sp - 56#64) (r 30#5) (_ ∗ _) (Satisfies.of_eq h (by
      ac_rfl : _ = ((sp - 56#64) ↦₆₄ r 30#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
        (((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗
          ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q))))
  · exact g (sp - 48#64) (r 19#5) (_ ∗ _) (Satisfies.of_eq h (by
      ac_rfl : _ = ((sp - 48#64) ↦₆₄ r 19#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
        (((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗
          ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q))))
  · exact g (sp - 40#64) (r 20#5) (_ ∗ _) (Satisfies.of_eq h (by
      ac_rfl : _ = ((sp - 40#64) ↦₆₄ r 20#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
        (((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗
          ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q))))
  · exact g (sp - 32#64) (r 21#5) (_ ∗ _) (Satisfies.of_eq h (by
      ac_rfl : _ = ((sp - 32#64) ↦₆₄ r 21#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
        (((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗
          ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q))))
  · exact g (sp - 24#64) (r 22#5) (_ ∗ _) (Satisfies.of_eq h (by
      ac_rfl : _ = ((sp - 24#64) ↦₆₄ r 22#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
        (((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗
          ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 16#64) ↦₆₄ r 23#5) ∗ Q))))
  · exact g (sp - 16#64) (r 23#5) (_ ∗ _) (Satisfies.of_eq h (by
      ac_rfl : _ = ((sp - 16#64) ↦₆₄ r 23#5) ∗ (((sp - 64#64) ↦₆₄ r 29#5) ∗
        (((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗
          ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗ Q))))

/-! ## The table slots and the context's `hw` field -/

theorem os_slot {pl : Placement} (i : Nat) (name : String) (o : Nat)
    (h : ((([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map fun i => opensslDebianAesGcmCtLib.text.resolve pl
        (((opensslDebianAesGcmCtData[3]'(by decide)).relocs.map (·.sym)).getD i "")).flatMap
        (leBytes 8)).drop (8 * i)).take 8 = leBytes 8 (opensslDebianAesGcmCtLib.text.resolve pl name))
    (hs : lookup name opensslDebianAesGcmCtText.symbols = some o) :
    ((opensslDebianAesGcmCtLib.patchedData pl
        (opensslDebianAesGcmCtData[3]'(by decide))).drop (8 * i)).take 8 =
      leBytes 8 (pl.base + BitVec.ofNat 64 o) := by
  rw [table_bytes, h]
  unfold CodeBlock.resolve
  rw [lib_text, hs]

/-- One run's two loads of a function pointer: `ctx->hw`, then the slot of the table. -/
theorem os_table {pl : Placement} {m : Memory} {ctx : BitVec 64} {lc : List (BitVec 8)}
    {F : SepProp} (hlc : lc.length = 8)
    (hm : m ⊨ ((ctx + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ lib.dataInit pl ∗ F)
    (off : Nat) (hoff : off + 8 ≤ 96) (w : BitVec 64)
    (hw : ((opensslDebianAesGcmCtLib.patchedData pl
        (opensslDebianAesGcmCtData[3]'(by decide))).drop off).take 8 = leBytes 8 w) :
    m.canRead (ctx + 0xf0#64) 8 = true ∧ m.read64 (ctx + 0xf0#64) = tableAddr pl ∧
      m.canRead (tableAddr pl + BitVec.ofNat 64 off) 8 = true ∧
      m.read64 (tableAddr pl + BitVec.ofNat 64 off) = w := by
  have hR := readable_of_rw hm
  have a240 : ctx + 232#64 + BitVec.ofNat 64 8 = ctx + 0xf0#64 := by
    rw [BitVec.add_assoc]; rfl
  have l : (lc ++ leBytes 8 (tableAddr pl)).length = 16 := by simp [hlc, leBytes_length]
  have h1 := read64_word hR 8 (tableAddr pl) (by omega)
    (by rw [List.drop_left' hlc, List.take_of_length_le (by simp [leBytes_length])])
  have h2 := canRead_slice hR 8 8 (by omega)
  rw [a240] at h1 h2
  have hD : m ⊨ opensslDebianAesGcmCtLib.dataInit pl ∗
      (((ctx + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ F) :=
    Satisfies.of_eq hm (by ac_rfl)
  have ts := table_slot hD off hoff w hw
  exact ⟨h2, h1, ts.2, ts.1⟩

/-! ## The `taglen` store -/

/-- The parameters after `ctx->taglen = 16`. -/
def osTaglen (pm : List (BitVec 8)) : List (BitVec 8) := splice pm 24 (unpack64 16#64)

theorem osTaglen_eq (pm : List (BitVec 8)) :
    osTaglen pm = pm.take 24 ++ leBytes 8 (16#64) ++ pm.drop 32 := by
  unfold osTaglen splice
  rw [unpack64_eq_leBytes, leBytes_length]

theorem osTaglen_length (pm : List (BitVec 8)) (h : pm.length = 88) :
    (osTaglen pm).length = 88 := by
  rw [osTaglen_eq]; simp [leBytes_length, h]

theorem osTaglen_encBit (pm : List (BitVec 8)) (h : pm.length = 88) :
    encBit (osTaglen pm) = encBit pm := by
  rw [osTaglen_eq]
  unfold encBit
  congr 1
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [leBytes_length, h]), List.getElem?_drop]
  simp [leBytes_length, h]

theorem osTaglen_taglen (pm : List (BitVec 8)) (h : pm.length = 88) :
    taglenOf (osTaglen pm) = 16 := by
  rw [osTaglen_eq]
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

/-- One run's precondition of `ossl_gcm_cipher_final`: the tag bytes go into the callee's
precondition or into the frame, according to the public choice. -/
theorem os_final_pre {pl : Placement} {m : Memory} {s : State} {pm eb t : List (BitVec 8)}
    {A F : SepProp} (hpm : pm.length = 88) (ht : t.length = 16) (htl : taglenOf pm = 16)
    (hm : m ⊨ (s.readReg64 .x0 ↦ₛ pm) ∗ provEng pl (s.readReg64 .x0) eb ∗
      stackFrameAt s.sp 4256 ∗ lib.dataInit pl ∗ (s.readReg64 .x1 ↦ₛ t) ∗ A ∗ F)
    (e : Bool) (he : encBit pm = e) :
    m ⊨ provFinalPre pl (pm, eb, false, t) s ∗ lib.dataInit pl ∗
      (A ∗ (if e = false ∧ ¬ s.readReg64 .x1 ≠ 0 then (s.readReg64 .x1 ↦ₛ t) else emp) ∗ F) := by
  unfold provFinalPre
  dsimp only
  rw [region_frame _ 4256 rfl (by omega) (by omega), he, htl]
  simp only [sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨hpm, ?_⟩
  cases e
  · by_cases h0 : s.readReg64 .x1 ≠ 0
    · rw [if_neg (by decide), if_pos ⟨h0, by omega⟩, if_neg (fun h => h.2 h0), bytesIn_false]
      simp only [sepConj_assoc, emp_sepConj]
      exact Satisfies.of_eq (sat_pure_sep.mpr ⟨ht, hm⟩) (by ac_rfl)
    · rw [if_neg (by decide), if_neg (fun h => h0 h.1), if_pos ⟨rfl, h0⟩]
      simp only [emp_sepConj]
      exact Satisfies.of_eq hm (by ac_rfl)
  · rw [if_pos rfl, if_neg (fun h => absurd h.1 (by decide))]
    simp only [sepConj_assoc, emp_sepConj]
    exact Satisfies.of_eq (sat_pure_sep.mpr ⟨ht, hm⟩) (by ac_rfl)

/-! ## The post-condition at the return

`provOneShotPost` (bundle `AesGcmDebianCt_Calls`) asks for `taglenOf q = 16` on every return. The two
failure exits (`cbz w0` after `aadupdate` and after `cipherupdate`, to text offset 0x10424) return
before the store `ctx->taglen = 16` (0x103d8), with the parameter bytes as at entry; `taglenOf pm`
is arbitrary in `provOneShotPre`. The post proved here, `provOneShotExitsPost`, has
`taglenOf q = 16 ∨ q = pm` in its place and is otherwise `provOneShotPost`: the bundle
`AesGcmDebianCt_OneShotExits`'s `provOneShotExitsPost`. -/

/-- `ossl_gcm_one_shot` with the post `provOneShotExitsPost`. -/
def ProvOneShotCallT (pl : Placement) (ex : String → Option (State → State)) (off : Nat) : Prop :=
  CallCT pl ex off 8 provOneShotPre provOneShotPub (provOneShotExitsPost pl)

/-- One run's memory at an exit of `ossl_gcm_one_shot`, at the `ldp x19, x20` of the tail
(arguments `a`, entry `sp`, saved registers `r`). -/
def osExit (pl : Placement) (sp : BitVec 64) (a r : BitVec 5 → BitVec 64) (lc : List (BitVec 8))
    (io : Option Bool) (x : List (BitVec 8)) (ca : BitVec 64) (cap : BitVec 32)
    (q e y u : List (BitVec 8)) (G : SepProp) : SepProp :=
  (a 0#5 ↦ₛ q) ∗ provEng pl (a 0#5) e ∗ stackFrameAt (sp - 64#64) 4256 ∗ lib.dataInit pl ∗
    ((a 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ u) ∗ osSaved sp r ∗
    ioPost io (a 3#5) (a 5#5) x y ∗ armcapRes pl ca cap ∗ G

/-- The pure part of `oneShotBackExits`. -/
def OsQ (pm x q y u : List (BitVec 8)) : Prop :=
  q.length = 88 ∧ encBit q = encBit pm ∧ (taglenOf q = 16 ∨ q = pm) ∧ y.length = x.length ∧
    u.length = 16

/-- Both runs' memories at an exit. -/
def OsPost (pl : Placement) (sp : BitVec 64) (a r1 r2 : BitVec 5 → BitVec 64)
    (lc1 lc2 : List (BitVec 8)) (io : Option Bool) (x1 x2 : List (BitVec 8)) (ca : BitVec 64)
    (cap : BitVec 32) (pm1 pm2 : List (BitVec 8)) (G1 G2 : SepProp) (m1 m2 : Memory) : Prop :=
  ∃ q1 q2 e1 e2 y1 y2 u1 u2 : List (BitVec 8), engPubBytes e1 = engPubBytes e2 ∧
    OsQ pm1 x1 q1 y1 u1 ∧ OsQ pm2 x2 q2 y2 u2 ∧
    (m1 ⊨ osExit pl sp a r1 lc1 io x1 ca cap q1 e1 y1 u1 G1) ∧
    (m2 ⊨ osExit pl sp a r2 lc2 io x2 ca cap q2 e2 y2 u2 G2)

theorem osExit_saved {pl : Placement} {m : Memory} {sp : BitVec 64} {a r : BitVec 5 → BitVec 64}
    {lc : List (BitVec 8)} {io : Option Bool} {x : List (BitVec 8)} {ca : BitVec 64}
    {cap : BitVec 32} {q e y u : List (BitVec 8)} {G : SepProp}
    (h : m ⊨ osExit pl sp a r lc io x ca cap q e y u G) : ∃ Q : SepProp, m ⊨ osSaved sp r ∗ Q := by
  unfold osExit at h
  exact ⟨_, Satisfies.of_eq h (by
    ac_rfl : _ = osSaved sp r ∗ ((a 0#5 ↦ₛ q) ∗ provEng pl (a 0#5) e ∗
      stackFrameAt (sp - 64#64) 4256 ∗ lib.dataInit pl ∗
      ((a 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ u) ∗
      ioPost io (a 3#5) (a 5#5) x y ∗ armcapRes pl ca cap ∗ G))⟩

/-- Unwritten data buffers meet the post with their bytes unchanged. -/
theorem ioPre_post {m : Memory} {io : Option Bool} {inp out : BitVec 64} {x o : List (BitVec 8)}
    {R : SepProp} (ho : o.length = x.length) (h : m ⊨ ioPre io inp out x o ∗ R) :
    ∃ y : List (BitVec 8), y.length = x.length ∧ (m ⊨ ioPost io inp out x y ∗ R) := by
  cases io with
  | none =>
    refine ⟨x, rfl, ?_⟩
    simp only [ioPre, ioPost] at h ⊢
    rw [sepConj_assoc, sat_pure_sep] at h
    exact h.2
  | some ro => exact ⟨o, ho, h⟩

/-- The saved registers, the slot above them and the callees' area make up the 4320-byte frame. -/
theorem os_frame_back {m : Memory} {sp v : BitVec 64} {r : BitVec 5 → BitVec 64} {R : SepProp}
    (h : m ⊨ osSaved sp r ∗ ((sp - 8#64) ↦₆₄ v) ∗ stackFrameAt (sp - 64#64) 4256 ∗ R) :
    m ⊨ stackFrameAt sp 4320 ∗ R := by
  rw [frame_split sp 64 4256 4320 rfl rfl (by omega) rfl (by omega), frame64,
    show BitVec.ofNat 64 64 = 64#64 from rfl]
  unfold osSaved at h
  generalize stackFrameAt (sp - 64#64) 4256 = FR at h ⊢
  have : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ((sp - 64#64) ↦₆₄ v0) ∗ ((sp - 56#64) ↦₆₄ v1) ∗ ((sp - 48#64) ↦₆₄ v2) ∗
        ((sp - 40#64) ↦₆₄ v3) ∗ ((sp - 32#64) ↦₆₄ v4) ∗ ((sp - 24#64) ↦₆₄ v5) ∗
        ((sp - 16#64) ↦₆₄ v6) ∗ ((sp - 8#64) ↦₆₄ v7)) ∗ (FR ∗ R) := by
    simp only [sepExists_sepConj, sat_sepExists]
    exact ⟨r 29#5, r 30#5, r 19#5, r 20#5, r 21#5, r 22#5, r 23#5, v,
      Satisfies.of_eq h (by ac_rfl)⟩
  exact Satisfies.of_eq this (by ac_rfl)

/-- An exit's memory is the post's. -/
theorem os_back {pl : Placement} {c : State} {m : Memory} {sp v : BitVec 64}
    {a r : BitVec 5 → BitVec 64} {pm lc eb aad x o t q e y u : List (BitVec 8)} {ro : Bool}
    {io : Option Bool} {ca : BitVec 64} {cap : BitVec 32} {F : SepProp}
    (hx : ∀ k : BitVec 5, k.toNat < 7 → c.regs.regs k = a k) (hsp : c.sp = sp)
    (hQ : OsQ pm x q y u)
    (h : m ⊨ osExit pl sp a r lc io x ca cap q e y u
      (bytesIn ro (a 1#5) aad ∗ ((sp - 8#64) ↦₆₄ v) ∗ F)) :
    m ⊨ oneShotBackExits pl c q e y u (pm, lc, eb, ro, aad, io, x, o, t, ca, cap) ∗ lib.dataInit pl ∗ F := by
  unfold oneShotBackExits
  rw [region_frame c 4320 rfl (by omega) (by omega), hsp,
    show c.readReg64 .x0 = a 0#5 from hx 0#5 (by decide),
    show c.readReg64 .x1 = a 1#5 from hx 1#5 (by decide),
    show c.readReg64 .x3 = a 3#5 from hx 3#5 (by decide),
    show c.readReg64 .x5 = a 5#5 from hx 5#5 (by decide),
    show c.readReg64 .x6 = a 6#5 from hx 6#5 (by decide)]
  simp only [sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨hQ, ?_⟩
  unfold osExit at h
  have := os_frame_back (Satisfies.of_eq h (by
    ac_rfl : _ = osSaved sp r ∗ ((sp - 8#64) ↦₆₄ v) ∗ stackFrameAt (sp - 64#64) 4256 ∗
      ((a 0#5 ↦ₛ q) ∗ provEng pl (a 0#5) e ∗ lib.dataInit pl ∗
      ((a 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ u) ∗
      ioPost io (a 3#5) (a 5#5) x y ∗ armcapRes pl ca cap ∗ bytesIn ro (a 1#5) aad ∗ F)))
  exact Satisfies.of_eq this (by ac_rfl)

/-- One run's memory after `ossl_gcm_cipher_final`: the tag bytes come back at `tag`, from the
callee's post or from the frame. -/
theorem os_fin_back {pl : Placement} {m : Memory} {s : State} {sp ctx tag : BitVec 64}
    {pm q e t u : List (BitVec 8)} {SV HW H : SepProp}
    (h0 : s.readReg64 .x0 = ctx) (h1 : s.readReg64 .x1 = tag) (hsp : s.sp = sp - 64#64)
    (hpm : pm.length = 88) (lt : t.length = 16) (lu : u.length = 16)
    (h : m ⊨ ((s.readReg64 .x0 ↦ₛ q) ∗ provEng pl (s.readReg64 .x0) e ∗
      finalTagBack (osTaglen pm) false (s.readReg64 .x1) t u ∗ stackFrame s 4256) ∗
      lib.dataInit pl ∗
      (SV ∗ (if encBit pm = false ∧ ¬ tag ≠ 0 then (tag ↦ₛ t) else emp) ∗ (HW ∗ H))) :
    ∃ u' : List (BitVec 8), u'.length = 16 ∧
      m ⊨ (ctx ↦ₛ q) ∗ provEng pl ctx e ∗ stackFrameAt (sp - 64#64) 4256 ∗ lib.dataInit pl ∗
        HW ∗ (tag ↦ₛ u') ∗ SV ∗ H := by
  rw [region_frame s 4256 rfl (by omega) (by omega), h0, h1, hsp] at h
  unfold finalTagBack at h
  rw [osTaglen_encBit pm hpm, osTaglen_taglen pm hpm] at h
  rcases hb : encBit pm with _ | _
  · rw [hb] at h
    by_cases ht : tag ≠ 0
    · rw [if_neg (by decide), if_pos ⟨ht, le_refl _⟩, if_neg (fun h => h.2 ht), bytesIn_false,
        emp_sepConj] at h
      exact ⟨t, lt, Satisfies.of_eq h (by ac_rfl)⟩
    · rw [if_neg (by decide), if_neg (fun h => ht h.1), if_pos ⟨rfl, ht⟩, emp_sepConj] at h
      exact ⟨t, lt, Satisfies.of_eq h (by ac_rfl)⟩
  · rw [hb] at h
    rw [if_pos rfl, if_neg (fun h => absurd h.1 (by decide)), emp_sepConj] at h
    exact ⟨u, lu, Satisfies.of_eq h (by ac_rfl)⟩

/-! ## The two exits -/

/-- What holds of a run's registers between the calls: `x19`–`x23` carry the arguments, `x24`–`x28`
are untouched. -/
structure OsRegs (t r a : BitVec 5 → BitVec 64) : Prop where
  x19 : t 19#5 = a 0#5
  x20 : t 20#5 = a 3#5
  x21 : t 21#5 = a 5#5
  x22 : t 22#5 = a 6#5
  x23 : t 23#5 = a 4#5
  rest : ∀ k : BitVec 5, 24 ≤ k.toNat → k.toNat < 29 → t k = r k

theorem OsRegs.of_kept {t u r a : BitVec 5 → BitVec 64} (h : OsRegs t r a)
    (k : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → u k = t k) : OsRegs u r a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j h1 h2 => ?_⟩
  · rw [k _ (by decide) (by decide)]; exact h.x19
  · rw [k _ (by decide) (by decide)]; exact h.x20
  · rw [k _ (by decide) (by decide)]; exact h.x21
  · rw [k _ (by decide) (by decide)]; exact h.x22
  · rw [k _ (by decide) (by decide)]; exact h.x23
  · rw [k j (by omega) (by omega)]; exact h.rest j h1 h2

section walk
variable {pl : Placement} {ex : String → Option (State → State)} {stop1 stop2 : State → Prop}

/-- From the `ldp x19, x20` of either exit to the caller. -/
theorem os_ret (hP : opensslDebianAesGcmCtLib.Placeable pl) (hc : StopCompat stop1 stop2)
    (F : Nat) (S : Slice F osRetWords) (hF : F = 0x103f0 ∨ F = 0x1042c)
    (c1 c2 : State) (r1 r2 : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (hr1 : c1.regs.regs = r1) (hr2 : c2.regs.regs = r2) (hs1 : c1.sp = sp) (hs2 : c2.sp = sp)
    (hal : (sp - 64#64) &&& 0b1111#64 = 0#64)
    (s1 s2 : State) (t1 t2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (hk : ∀ f1 f2, Ret pl ex c1 f1 → Ret pl ex c2 f2 → f1.mem = m1 → f2.mem = m2 →
      ObsEquiv (P pl ex) arity stop1 stop2 f1 f2)
    (v1 v2 : BitVec 5 → BitVec 128)
    (g1 : s1.status = .Running) (g2 : s2.status = .Running)
    (C1 : (P pl ex).CodeLoaded m1) (C2 : (P pl ex).CodeLoaded m2)
    (K1 : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → t1 k = r1 k)
    (K2 : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → t2 k = r2 k)
    (Q1 Q2 : SepProp) (M1 : m1 ⊨ osSaved sp r1 ∗ Q1) (M2 : m2 ⊨ osSaved sp r2 ∗ Q2) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 F) t1 (sp - 64#64) ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 F) t2 (sp - 64#64) ps2 m2 v2) := by
  obtain ⟨d29, d30, d19, d20, d21, d22, _⟩ := os_reads M1
  obtain ⟨e29, e30, e19, e20, e21, e22, _⟩ := os_reads M2
  have a8 : sp - 64#64 + 8#64 = sp - 56#64 := by bv_omega
  have a16 : sp - 64#64 + 16#64 = sp - 48#64 := by bv_omega
  have a24 : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
  have a32 : sp - 64#64 + 32#64 = sp - 32#64 := by bv_omega
  have a40 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have nr : ∀ k : Nat, k < 13 → T.relocAt? (F + 4 * k) = none := by
    intro k hk
    exact os_noreloc _ (by omega) (by omega)
  have bnd : ∀ k : Nat, k < 13 → F + 4 * k = F + 4 * k ∧ (F + 4 * k) % 4 = 0 ∧
      F + 4 * k + 4 ≤ 67272 := by
    intro k hk; exact ⟨rfl, by omega, by omega⟩
  have p4 : ∀ k : Nat, pl.base + BitVec.ofNat 64 (F + 4 * k) + 4#64 =
      pl.base + BitVec.ofNat 64 (F + 4 * (k + 1)) := by
    intro k; rw [pc4, show F + 4 * k + 4 = F + 4 * (k + 1) by omega]
  rw [show F = F + 4 * 0 by omega]
  refine rstepS hc g1 g2 hP C1 C2 S 0 (F + 4 * 0) 0xa94153f3#32
    (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl) (bnd 0 (by decide))
    (nr 0 (by decide)) (by decide +kernel) rfl ?_
  rw [ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal (by rw [a16]; exact d19.2)
      (by rw [a16, a24]; exact d20.2),
    ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal (by rw [a16]; exact e19.2)
      (by rw [a16, a24]; exact e20.2), p4, a16, a24, d19.1, d20.1, e19.1, e20.1]
  refine rstepS hc g1 g2 hP C1 C2 S 1 (F + 4 * (0 + 1)) 0xa9425bf5#32
    (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) (by rfl) (bnd 1 (by decide))
    (nr 1 (by decide)) (by decide +kernel) rfl ?_
  rw [ex_ldp64_sp 21#5 22#5 (by decide) (by decide) _ hal (by rw [a32]; exact d21.2)
      (by rw [a32, a40]; exact d22.2),
    ex_ldp64_sp 21#5 22#5 (by decide) (by decide) _ hal (by rw [a32]; exact e21.2)
      (by rw [a32, a40]; exact e22.2), p4, a32, a40, d21.1, d22.1, e21.1, e22.1]
  refine rstepS hc g1 g2 hP C1 C2 S 2 (F + 4 * (0 + 1 + 1)) 0xa8c47bfd#32
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x40#64)) (by rfl)
    (bnd 2 (by decide)) (nr 2 (by decide)) (by decide +kernel) rfl ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal d29.2 (by rw [a8]; exact d30.2),
    ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal e29.2 (by rw [a8]; exact e30.2),
    p4, a8, d29.1, d30.1, e29.1, e30.1, show sp - 64#64 + 64#64 = sp by bv_omega]
  refine rstepS hc g1 g2 hP C1 C2 S 3 (F + 4 * (0 + 1 + 1 + 1)) 0xd50323bf#32 (.hint 0x1d#7)
    (by rfl) (bnd 3 (by decide)) (nr 3 (by decide)) (by decide +kernel) rfl ?_
  rw [ex_hint, ex_hint, p4]
  refine rstepS hc g1 g2 hP C1 C2 S 4 (F + 4 * (0 + 1 + 1 + 1 + 1)) 0xd2800001#32
    (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) (by rfl) (bnd 4 (by decide)) (nr 4 (by decide))
    (by decide +kernel) rfl ?_
  rw [ex_movz64 1#5 (by decide), ex_movz64 1#5 (by decide), p4]
  refine rstepS hc g1 g2 hP C1 C2 S 5 (F + 4 * (0 + 1 + 1 + 1 + 1 + 1)) 0xd2800002#32
    (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by rfl) (bnd 5 (by decide)) (nr 5 (by decide))
    (by decide +kernel) rfl ?_
  rw [ex_movz64 2#5 (by decide), ex_movz64 2#5 (by decide), p4]
  refine rstepS hc g1 g2 hP C1 C2 S 6 (F + 4 * (0 + 1 + 1 + 1 + 1 + 1 + 1)) 0xd2800003#32
    (.moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) (by rfl) (bnd 6 (by decide)) (nr 6 (by decide))
    (by decide +kernel) rfl ?_
  rw [ex_movz64 3#5 (by decide), ex_movz64 3#5 (by decide), p4]
  refine rstepS hc g1 g2 hP C1 C2 S 7 (F + 4 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) 0xd2800004#32
    (.moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0) (by rfl) (bnd 7 (by decide)) (nr 7 (by decide))
    (by decide +kernel) rfl ?_
  rw [ex_movz64 4#5 (by decide), ex_movz64 4#5 (by decide), p4]
  refine rstepS hc g1 g2 hP C1 C2 S 8 (F + 4 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
    0xd2800005#32 (.moveWide .W64 .MOVZ (.gpr 5#5) 0#16 0) (by rfl) (bnd 8 (by decide))
    (nr 8 (by decide)) (by decide +kernel) rfl ?_
  rw [ex_movz64 5#5 (by decide), ex_movz64 5#5 (by decide), p4]
  refine rstepS hc g1 g2 hP C1 C2 S 9 (F + 4 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
    0xd2800006#32 (.moveWide .W64 .MOVZ (.gpr 6#5) 0#16 0) (by rfl) (bnd 9 (by decide))
    (nr 9 (by decide)) (by decide +kernel) rfl ?_
  rw [ex_movz64 6#5 (by decide), ex_movz64 6#5 (by decide), p4]
  refine rstepS hc g1 g2 hP C1 C2 S 10 (F + 4 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
    0xd2800010#32 (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) (by rfl) (bnd 10 (by decide))
    (nr 10 (by decide)) (by decide +kernel) rfl ?_
  rw [ex_movz64 16#5 (by decide), ex_movz64 16#5 (by decide), p4]
  refine rstepS hc g1 g2 hP C1 C2 S 11
    (F + 4 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
    0xd2800011#32 (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) (by rfl) (bnd 11 (by decide))
    (nr 11 (by decide)) (by decide +kernel) rfl ?_
  rw [ex_movz64 17#5 (by decide), ex_movz64 17#5 (by decide), p4]
  refine rstepS hc g1 g2 hP C1 C2 S 12
    (F + 4 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
    0xd65f03c0#32 (.ret (.gpr 30#5)) (by rfl) (bnd 12 (by decide)) (nr 12 (by decide))
    (by decide +kernel) rfl ?_
  rw [ex_ret, ex_ret]
  have kept : ∀ (c : State) (r t g : BitVec 5 → BitVec 64), c.regs.regs = r →
      (∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → t k = r k) →
      (∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → g j = t j) →
      g 19#5 = r 19#5 → g 20#5 = r 20#5 → g 21#5 = r 21#5 → g 22#5 = r 22#5 →
      g 29#5 = r 29#5 →
      ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → g k = c.regs.regs k := by
    intro c r t g hcr ht hg h19 h20 h21 h22 h29 k k1 k2
    rw [hcr]
    by_cases c19 : k = 19#5
    · subst c19; exact h19
    by_cases c20 : k = 20#5
    · subst c20; exact h20
    by_cases c21 : k = 21#5
    · subst c21; exact h21
    by_cases c22 : k = 22#5
    · subst c22; exact h22
    by_cases c29 : k = 29#5
    · subst c29; exact h29
    have h23 : 23 ≤ k.toNat := by
      have x1 : k.toNat ≠ 19 := fun e => c19 (BitVec.eq_of_toNat_eq e)
      have x2 : k.toNat ≠ 20 := fun e => c20 (BitVec.eq_of_toNat_eq e)
      have x3 : k.toNat ≠ 21 := fun e => c21 (BitVec.eq_of_toNat_eq e)
      have x4 : k.toNat ≠ 22 := fun e => c22 (BitVec.eq_of_toNat_eq e)
      omega
    have h28 : k.toNat < 29 := by
      have : k.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq e)
      omega
    rw [hg k h23 h28, ht k h23 h28]
  refine hk _ _ ⟨?_, hs1.symm, g1, C1, ?_⟩ ⟨?_, hs2.symm, g2, C2, ?_⟩ rfl rfl
  · simp [mkS, upd, hr1]
  · intro k h1 h2
    refine kept c1 r1 t1 _ hr1 K1 (fun j j1 j2 => ?_) (by simp [mkS, upd]) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]) k h1 h2
    have ne : ∀ i : BitVec 5, i.toNat < 23 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    simp [mkS, upd, ne 1#5 (by decide), ne 2#5 (by decide), ne 3#5 (by decide),
      ne 4#5 (by decide), ne 5#5 (by decide), ne 6#5 (by decide), ne 16#5 (by decide),
      ne 17#5 (by decide), ne 19#5 (by decide), ne 20#5 (by decide), ne 21#5 (by decide),
      ne 22#5 (by decide), ne 29#5 (by decide), ne 30#5 (by decide)]
  · simp [mkS, upd, hr2]
  · intro k h1 h2
    refine kept c2 r2 t2 _ hr2 K2 (fun j j1 j2 => ?_) (by simp [mkS, upd]) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]) k h1 h2
    have ne : ∀ i : BitVec 5, i.toNat < 23 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    simp [mkS, upd, ne 1#5 (by decide), ne 2#5 (by decide), ne 3#5 (by decide),
      ne 4#5 (by decide), ne 5#5 (by decide), ne 6#5 (by decide), ne 16#5 (by decide),
      ne 17#5 (by decide), ne 19#5 (by decide), ne 20#5 (by decide), ne 21#5 (by decide),
      ne 22#5 (by decide), ne 29#5 (by decide), ne 30#5 (by decide)]

/-- The failure exit. -/
theorem os_fail (hP : opensslDebianAesGcmCtLib.Placeable pl) (hc : StopCompat stop1 stop2)
    (c1 c2 : State) (r1 r2 a : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (hr1 : c1.regs.regs = r1) (hr2 : c2.regs.regs = r2) (hs1 : c1.sp = sp) (hs2 : c2.sp = sp)
    (hal : (sp - 64#64) &&& 0b1111#64 = 0#64)
    (s1 s2 : State) (t1 t2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (hk : ∀ f1 f2, Ret pl ex c1 f1 → Ret pl ex c2 f2 → f1.mem = m1 → f2.mem = m2 →
      ObsEquiv (P pl ex) arity stop1 stop2 f1 f2)
    (v1 v2 : BitVec 5 → BitVec 128)
    (g1 : s1.status = .Running) (g2 : s2.status = .Running)
    (C1 : (P pl ex).CodeLoaded m1) (C2 : (P pl ex).CodeLoaded m2)
    (K1 : OsRegs t1 r1 a) (K2 : OsRegs t2 r2 a)
    (Q1 Q2 : SepProp) (M1 : m1 ⊨ osSaved sp r1 ∗ Q1) (M2 : m2 ⊨ osSaved sp r2 ∗ Q2) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 0x10424) t1 (sp - 64#64) ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 0x10424) t2 (sp - 64#64) ps2 m2 v2) := by
  have a48 : sp - 64#64 + 48#64 = sp - 16#64 := by bv_omega
  have d := (os_reads M1).2.2.2.2.2.2
  have e := (os_reads M2).2.2.2.2.2.2
  refine rstepS hc g1 g2 hP C1 C2 sl_os_fail 0 0x10424 0xf9401bf7#32
    (.ldr .W64 .X64 false (.gpr 23#5) (.Offset .sp 0x30#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_ldr64_sp 23#5 (by decide) _ hal (by rw [a48]; exact d.2),
    ex_ldr64_sp 23#5 (by decide) _ hal (by rw [a48]; exact e.2), pc4, a48, d.1, e.1]
  refine rstepS hc g1 g2 hP C1 C2 sl_os_fail 1 0x10428 0x52800000#32
    (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_movz32' 0#5 (by decide), ex_movz32' 0#5 (by decide), pc4]
  refine os_ret hP hc 0x1042c sl_os_ret2 (Or.inr rfl) c1 c2 r1 r2 sp hr1 hr2 hs1 hs2 hal
    s1 s2 _ _ _ _ _ _ hk _ _ g1 g2 C1 C2 ?_ ?_ Q1 Q2 M1 M2
  · intro k h1 h2
    have n0 : k ≠ 0#5 := fun h => by subst h; simp at h1
    by_cases h : k = 23#5
    · subst h; simp [upd]
    have : 24 ≤ k.toNat := by
      have : k.toNat ≠ 23 := fun e => h (BitVec.eq_of_toNat_eq e)
      omega
    simp only [upd_apply, if_neg n0, if_neg h]
    exact K1.rest k this h2
  · intro k h1 h2
    have n0 : k ≠ 0#5 := fun h => by subst h; simp at h1
    by_cases h : k = 23#5
    · subst h; simp [upd]
    have : 24 ≤ k.toNat := by
      have : k.toNat ≠ 23 := fun e => h (BitVec.eq_of_toNat_eq e)
      omega
    simp only [upd_apply, if_neg n0, if_neg h]
    exact K2.rest k this h2

/-- From the test of the update's result to the caller. -/
theorem os_after_update (hP : opensslDebianAesGcmCtLib.Placeable pl) (hc : StopCompat stop1 stop2)
    (hfinal : ProvFinalCall2 pl ex 0x102e4)
    (c1 c2 : State) (r1 r2 a : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (hr1 : c1.regs.regs = r1) (hr2 : c2.regs.regs = r2) (hs1 : c1.sp = sp) (hs2 : c2.sp = sp)
    (hal : (sp - 64#64) &&& 0b1111#64 = 0#64)
    (pm1 pm2 eb1 eb2 t1b t2b lc1 lc2 x1 x2 y1 y2 : List (BitVec 8)) (io : Option Bool)
    (ca : BitVec 64) (cap : BitVec 32) (Gx1 Gx2 : SepProp)
    (hk : ∀ f1 f2, Ret pl ex c1 f1 → Ret pl ex c2 f2 →
      OsPost pl sp a r1 r2 lc1 lc2 io x1 x2 ca cap pm1 pm2 Gx1 Gx2 f1.mem f2.mem →
      ObsEquiv (P pl ex) arity stop1 stop2 f1 f2)
    (s1 s2 : State) (t1 t2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128)
    (g1 : s1.status = .Running) (g2 : s2.status = .Running)
    (C1 : (P pl ex).CodeLoaded m1) (C2 : (P pl ex).CodeLoaded m2)
    (hret : t1 0#5 = t2 0#5)
    (K1 : OsRegs t1 r1 a) (K2 : OsRegs t2 r2 a)
    (lpm1 : pm1.length = 88) (lpm2 : pm2.length = 88) (henc : encBit pm1 = encBit pm2)
    (heng : engPubBytes eb1 = engPubBytes eb2) (lt1 : t1b.length = 16) (lt2 : t2b.length = 16)
    (llc1 : lc1.length = 8) (llc2 : lc2.length = 8)
    (ly1 : y1.length = x1.length) (ly2 : y2.length = x2.length)
    (M1 : m1 ⊨ osExit pl sp a r1 lc1 io x1 ca cap pm1 eb1 y1 t1b Gx1)
    (M2 : m2 ⊨ osExit pl sp a r2 lc2 io x2 ca cap pm2 eb2 y2 t2b Gx2) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 0x103c4) t1 (sp - 64#64) ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 0x103c4) t2 (sp - 64#64) ps2 m2 v2) := by
  -- cbz w0
  refine rstepS hc g1 g2 hP C1 C2 sl_os 22 0x103c4 0x34000300#32
    (.cbz .W32 false (.gpr 0#5) 0x60#64) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_cbz32 0#5 (by decide), ex_cbz32 0#5 (by decide), ← hret]
  by_cases hz : (t1 0#5).truncate 32 = 0#32
  · rw [if_pos hz, show pl.base + BitVec.ofNat 64 (0x103c4 : Nat) + 0x60#64 =
      pl.base + BitVec.ofNat 64 0x10424 by rw [BitVec.add_assoc]; rfl]
    have hpost : OsPost pl sp a r1 r2 lc1 lc2 io x1 x2 ca cap pm1 pm2 Gx1 Gx2 m1 m2 :=
      ⟨pm1, pm2, eb1, eb2, y1, y2, t1b, t2b, heng, ⟨lpm1, rfl, Or.inr rfl, ly1, lt1⟩,
        ⟨lpm2, rfl, Or.inr rfl, ly2, lt2⟩, M1, M2⟩
    obtain ⟨Z1, S1⟩ := osExit_saved M1
    obtain ⟨Z2, S2⟩ := osExit_saved M2
    exact os_fail hP hc c1 c2 r1 r2 a sp hr1 hr2 hs1 hs2 hal s1 s2 _ _ _ _ m1 m2
      (fun f1 f2 A B e1 e2 => hk f1 f2 A B (by rw [e1, e2]; exact hpost)) _ _ g1 g2
      C1 C2 K1 K2 Z1 Z2 S1 S2
  unfold osExit at M1 M2
  generalize hI1 : ioPost io (a 3#5) (a 5#5) x1 y1 ∗ armcapRes pl ca cap ∗ Gx1 = G1 at M1
  generalize hI2 : ioPost io (a 3#5) (a 5#5) x2 y2 ∗ armcapRes pl ca cap ∗ Gx2 = G2 at M2
  rw [if_neg hz, pc4]
  have slot4 := os_slot (pl := pl) 4 "ossl_gcm_cipher_final" 0x102e4 rfl (by decide +kernel)
  have T1 := os_table (pl := pl) (m := m1) (ctx := a 0#5) llc1
    (F := (a 0#5 ↦ₛ pm1) ∗ provEng pl (a 0#5) eb1 ∗ stackFrameAt (sp - 64#64) 4256 ∗
      (a 6#5 ↦ₛ t1b) ∗ osSaved sp r1 ∗ G1) (Satisfies.of_eq M1 (by ac_rfl)) 32 (by omega) _ slot4
  have T2 := os_table (pl := pl) (m := m2) (ctx := a 0#5) llc2
    (F := (a 0#5 ↦ₛ pm2) ∗ provEng pl (a 0#5) eb2 ∗ stackFrameAt (sp - 64#64) 4256 ∗
      (a 6#5 ↦ₛ t2b) ∗ osSaved sp r2 ∗ G2) (Satisfies.of_eq M2 (by ac_rfl)) 32 (by omega) _ slot4
  rw [show tableAddr pl + BitVec.ofNat 64 32 = tableAddr pl + 0x20#64 from rfl] at T1 T2
  -- ldr x2, [x19, #0xf0]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 23 0x103c8 0xf9407a62#32
    (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 19#5) 0xf0#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel)
    (by simp [leakedValues, evalAddrMode, K1.x19, K2.x19]) ?_
  rw [ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) _ (by rw [K1.x19]; exact T1.1),
    ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) _ (by rw [K2.x19]; exact T2.1), pc4,
    K1.x19, K2.x19, T1.2.1, T2.2.1]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 24 0x103cc 0xd2800200#32
    (.moveWide .W64 .MOVZ (.gpr 0#5) 0x10#16 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_movz64 0#5 (by decide), ex_movz64 0#5 (by decide), pc4]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 25 0x103d0 0xaa1603e1#32
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 1#5 22#5 (by decide) (by decide), ex_mov 1#5 22#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, K1.x22, K2.x22,
    show BitVec.zeroExtend 64 (16#16) = 16#64 from rfl]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 26 0x103d4 0xf9401042#32
    (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 2#5) 0x20#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel)
    (by simp [leakedValues, evalAddrMode, upd]) ?_
  rw [ex_ldr64_gpr 2#5 2#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact T1.2.2.1),
    ex_ldr64_gpr 2#5 2#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact T2.2.2.1), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, T1.2.2.2, T2.2.2.2]
  -- str x0, [x19, #0x18]
  have W1 := sat_write64' (show m1 ⊨ (a 0#5 ↦ₛ pm1) ∗ (provEng pl (a 0#5) eb1 ∗
      stackFrameAt (sp - 64#64) 4256 ∗ lib.dataInit pl ∗
      ((a 0#5 + 232#64) ↦ₛ (lc1 ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ t1b) ∗
      osSaved sp r1 ∗ G1) from M1) 24 (by omega) 16#64
  have W2 := sat_write64' (show m2 ⊨ (a 0#5 ↦ₛ pm2) ∗ (provEng pl (a 0#5) eb2 ∗
      stackFrameAt (sp - 64#64) 4256 ∗ lib.dataInit pl ∗
      ((a 0#5 + 232#64) ↦ₛ (lc2 ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ t2b) ∗
      osSaved sp r2 ∗ G2) from M2) 24 (by omega) 16#64
  rw [show a 0#5 + BitVec.ofNat 64 24 = a 0#5 + 0x18#64 from rfl,
    show splice pm1 24 (unpack64 16#64) = osTaglen pm1 from rfl] at W1
  rw [show a 0#5 + BitVec.ofNat 64 24 = a 0#5 + 0x18#64 from rfl,
    show splice pm2 24 (unpack64 16#64) = osTaglen pm2 from rfl] at W2
  refine rstepC hc g1 g2 hP C1 C2 sl_os 27 0x103d8 0xf9000e60#32
    (.str .X64 (.gpr 0#5) (.Offset (.gpr 19#5) 0x18#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel)
    (by simp [leakedValues, evalAddrMode, upd, K1.x19, K2.x19]) ?_
  rw [ex_str64_gpr 0#5 19#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, K1.x19]; exact W1.1),
    ex_str64_gpr 0#5 19#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, K2.x19]; exact W2.1), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, K1.x19, K2.x19]
  intro D1 D2
  rw [mkS_mem] at D1 D2
  have N1 := W1.2
  have N2 := W2.2
  clear W1 W2
  generalize m1.write64 (a 0#5 + 0x18#64) 16#64 = n1 at N1 D1 ⊢
  generalize m2.write64 (a 0#5 + 0x18#64) 16#64 = n2 at N2 D2 ⊢
  refine rstepS hc g1 g2 hP D1 D2 sl_os 28 0x103dc 0xaa1303e0#32
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 0#5 19#5 (by decide) (by decide), ex_mov 0#5 19#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, K1.x19, K2.x19]
  refine rstepS hc g1 g2 hP D1 D2 sl_os 29 0x103e0 0xd63f0040#32 (.blr (.gpr 2#5)) (by rfl)
    (by decide) (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  -- ossl_gcm_cipher_final
  have fpre : ∀ (s : State) (m : Memory) (pm eb t lc : List (BitVec 8))
      (r : BitVec 5 → BitVec 64) (G : SepProp),
      s.readReg64 .x0 = a 0#5 → s.readReg64 .x1 = a 6#5 → s.sp = sp - 64#64 →
      pm.length = 88 → t.length = 16 →
      (m ⊨ (a 0#5 ↦ₛ osTaglen pm) ∗ (provEng pl (a 0#5) eb ∗
        stackFrameAt (sp - 64#64) 4256 ∗ lib.dataInit pl ∗
        ((a 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ t) ∗
        osSaved sp r ∗ G)) →
      ∀ e : Bool, encBit (osTaglen pm) = e →
      m ⊨ provFinalPre pl (osTaglen pm, eb, false, t) s ∗ lib.dataInit pl ∗
        (osSaved sp r ∗ (if e = false ∧ ¬ a 6#5 ≠ 0 then (a 6#5 ↦ₛ t) else emp) ∗
          (((a 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ G)) := by
    intro s m pm eb t lc r G h0 h1 hsp hpm ht M e he
    have := os_final_pre (pl := pl) (m := m) (s := s) (pm := osTaglen pm) (eb := eb) (t := t)
      (A := osSaved sp r) (F := ((a 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ G)
      (osTaglen_length pm hpm) ht (osTaglen_taglen pm hpm)
      (by rw [h0, h1, hsp]; exact Satisfies.of_eq M (by ac_rfl)) e he
    rw [h1] at this
    exact this
  have F1 := fpre (mkS s1 (pl.base + BitVec.ofNat 64 0x102e4)
      (upd (upd (upd (upd (upd (upd t1 2#5 (tableAddr pl)) 0#5 16#64) 1#5 (a 6#5)) 2#5
        (pl.base + BitVec.ofNat 64 0x102e4)) 0#5 (a 0#5)) 30#5
        (pl.base + BitVec.ofNat 64 (0x103e0 + 4))) (sp - 64#64) ps1 n1 v1)
    n1 pm1 eb1 t1b lc1 r1 G1 (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl lpm1 lt1 N1 (encBit pm1)
    (osTaglen_encBit pm1 lpm1)
  have F2 := fpre (mkS s2 (pl.base + BitVec.ofNat 64 0x102e4)
      (upd (upd (upd (upd (upd (upd t2 2#5 (tableAddr pl)) 0#5 16#64) 1#5 (a 6#5)) 2#5
        (pl.base + BitVec.ofNat 64 0x102e4)) 0#5 (a 0#5)) 30#5
        (pl.base + BitVec.ofNat 64 (0x103e0 + 4))) (sp - 64#64) ps2 n2 v2)
    n2 pm2 eb2 t2b lc2 r2 G2 (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl lpm2 lt2 N2 (encBit pm2)
    (osTaglen_encBit pm2 lpm2)
  refine hfinal stop1 stop2 hc _ _ (osTaglen pm1, eb1, false, t1b)
    (osTaglen pm2, eb2, false, t2b) _ _
    ⟨rfl, rfl, g1, g2, D1, D2, rfl, hal, rfl⟩ ?_ ?_ F1 F2 ?_
  · intro k hk2
    have : k = 0#5 ∨ k = 1#5 := by
      have : k.toNat = 0 ∨ k.toNat = 1 := by omega
      rcases this with h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (BitVec.eq_of_toNat_eq h)
    rcases this with rfl | rfl <;> simp [mkS, upd]
  · refine ⟨?_, ?_, heng, rfl⟩
    · rw [osTaglen_encBit pm1 lpm1, osTaglen_encBit pm2 lpm2, henc]
    · rw [osTaglen_taglen pm1 lpm1, osTaglen_taglen pm2 lpm2]
  intro f1 f2 R1 R2 hpost
  obtain ⟨q1, q2, e1, e2, u1, u2, heng', lq1, lq2, eq1, eq2, tq1, tq2, lu1, lu2, P1, P2⟩ := hpost
  obtain ⟨u1', lu1', B1⟩ := os_fin_back (sp := sp) (ctx := a 0#5) (tag := a 6#5)
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl lpm1 lt1 lu1 P1
  obtain ⟨u2', lu2', B2⟩ := os_fin_back (sp := sp) (ctx := a 0#5) (tag := a 6#5)
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl lpm2 lt2 lu2 P2
  subst hI1 hI2
  have X1 : f1.mem ⊨ osExit pl sp a r1 lc1 io x1 ca cap q1 e1 y1 u1' Gx1 := by
    unfold osExit; exact B1
  have X2 : f2.mem ⊨ osExit pl sp a r2 lc2 io x2 ca cap q2 e2 y2 u2' Gx2 := by
    unfold osExit; exact B2
  have HP : OsPost pl sp a r1 r2 lc1 lc2 io x1 x2 ca cap pm1 pm2 Gx1 Gx2 f1.mem f2.mem := by
    refine ⟨q1, q2, e1, e2, y1, y2, u1', u2', heng', ⟨lq1, ?_, Or.inl ?_, ly1, lu1'⟩,
      ⟨lq2, ?_, Or.inl ?_, ly2, lu2'⟩, X1, X2⟩
    · rw [eq1, osTaglen_encBit pm1 lpm1]
    · rw [tq1, osTaglen_taglen pm1 lpm1]; split <;> rfl
    · rw [eq2, osTaglen_encBit pm2 lpm2]
    · rw [tq2, osTaglen_taglen pm2 lpm2]; split <;> rfl
  have h1run := R1.run
  have h2run := R2.run
  have E1 := R1.code
  have E2 := R2.code
  have p1 : f1.pc = pl.base + BitVec.ofNat 64 0x103e4 := by rw [R1.pc]; simp [mkS, upd]
  have p2 : f2.pc = pl.base + BitVec.ofNat 64 0x103e4 := by rw [R2.pc]; simp [mkS, upd]
  have sp1 : f1.sp = sp - 64#64 := R1.sp
  have sp2 : f2.sp = sp - 64#64 := R2.sp
  have L1 : OsRegs f1.regs.regs r1 a := by
    refine K1.of_kept fun k h19 h30 => ?_
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [R1.kept k h19 h30]
    simp only [mkS, upd, if_neg (ne 30#5 (by decide)), if_neg (ne 0#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide))]
  have L2 : OsRegs f2.regs.regs r2 a := by
    refine K2.of_kept fun k h19 h30 => ?_
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [R2.kept k h19 h30]
    simp only [mkS, upd, if_neg (ne 30#5 (by decide)), if_neg (ne 0#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide))]
  have S1 := osExit_saved X1
  have S2 := osExit_saved X2
  clear X1 X2 B1 B2 P1 P2
  rw [← mkS_self f1, ← mkS_self f2, p1, p2, sp1, sp2]
  generalize f1.regs.regs = u1 at L1 ⊢
  generalize f2.regs.regs = u2 at L2 ⊢
  generalize f1.mem = k1 at S1 E1 HP ⊢
  generalize f2.mem = k2 at S2 E2 HP ⊢
  generalize f1.pstate = qs1
  generalize f2.pstate = qs2
  generalize f1.vregs.regs = w1
  generalize f2.vregs.regs = w2
  obtain ⟨Z1, S1⟩ := S1
  obtain ⟨Z2, S2⟩ := S2
  have a48 : sp - 64#64 + 48#64 = sp - 16#64 := by bv_omega
  have d := (os_reads S1).2.2.2.2.2.2
  have e := (os_reads S2).2.2.2.2.2.2
  -- cmp w0, #0
  refine rstepS hc h1run h2run hP E1 E2 sl_os 30 0x103e4 0x7100001f#32
    (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_cmp32_imm 0#5 (by decide), ex_cmp32_imm 0#5 (by decide), pc4]
  generalize (AddWithCarry32 ((u1 0#5).truncate 32) (~~~(0#32)) true).2 = z1
  generalize (AddWithCarry32 ((u2 0#5).truncate 32) (~~~(0#32)) true).2 = z2
  refine rstepS hc h1run h2run hP E1 E2 sl_os 31 0x103e8 0xf9401bf7#32
    (.ldr .W64 .X64 false (.gpr 23#5) (.Offset .sp 0x30#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_ldr64_sp 23#5 (by decide) _ hal (by rw [a48]; exact d.2),
    ex_ldr64_sp 23#5 (by decide) _ hal (by rw [a48]; exact e.2), pc4, a48, d.1, e.1]
  refine rstepS hc h1run h2run hP E1 E2 sl_os 32 0x103ec 0x1a9f07e0#32
    (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .EQ) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_csinc32 0#5 (by decide), ex_csinc32 0#5 (by decide), pc4]
  refine os_ret hP hc 0x103f0 sl_os_ret1 (Or.inl rfl) c1 c2 r1 r2 sp hr1 hr2 hs1 hs2 hal
    f1 f2 _ _ _ _ k1 k2 (fun g1 g2 A B e1 e2 => hk g1 g2 A B (by rw [e1, e2]; exact HP)) _ _
    h1run h2run E1 E2 ?_ ?_ Z1 Z2 S1 S2
  · intro k h1 h2
    have n0 : k ≠ 0#5 := fun h => by subst h; simp at h1
    by_cases h : k = 23#5
    · subst h; simp [upd]
    have : 24 ≤ k.toNat := by
      have : k.toNat ≠ 23 := fun e => h (BitVec.eq_of_toNat_eq e)
      omega
    simp only [upd_apply, if_neg n0, if_neg h]
    exact L1.rest k this h2
  · intro k h1 h2
    have n0 : k ≠ 0#5 := fun h => by subst h; simp at h1
    by_cases h : k = 23#5
    · subst h; simp [upd]
    have : 24 ≤ k.toNat := by
      have : k.toNat ≠ 23 := fun e => h (BitVec.eq_of_toNat_eq e)
      omega
    simp only [upd_apply, if_neg n0, if_neg h]
    exact L2.rest k this h2

theorem os_slot_update (pl : Placement) :
    ((opensslDebianAesGcmCtLib.patchedData pl
        (opensslDebianAesGcmCtData[3]'(by decide))).drop (8 * 3)).take 8 =
      leBytes 8 (pl.base + BitVec.ofNat 64 0xff40) :=
  os_slot (pl := pl) 3 "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" 0xff40
    rfl (by decide +kernel)

/-- From the test of the AAD update's result to the caller. -/
theorem os_after_aad (hP : opensslDebianAesGcmCtLib.Placeable pl) (hc : StopCompat stop1 stop2)
    (hupd : UpdateCall2 pl ex 0xff40) (hfinal : ProvFinalCall2 pl ex 0x102e4)
    (c1 c2 : State) (r1 r2 a : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (hr1 : c1.regs.regs = r1) (hr2 : c2.regs.regs = r2) (hs1 : c1.sp = sp) (hs2 : c2.sp = sp)
    (hal : (sp - 64#64) &&& 0b1111#64 = 0#64)
    (pm1 pm2 eb1 eb2 t1b t2b lc1 lc2 x1 x2 o1 o2 : List (BitVec 8)) (io : Option Bool)
    (ca : BitVec 64) (cap : BitVec 32) (G1 G2 : SepProp)
    (hk : ∀ f1 f2, Ret pl ex c1 f1 → Ret pl ex c2 f2 →
      OsPost pl sp a r1 r2 lc1 lc2 io x1 x2 ca cap pm1 pm2 G1 G2 f1.mem f2.mem →
      ObsEquiv (P pl ex) arity stop1 stop2 f1 f2)
    (s1 s2 : State) (t1 t2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128)
    (g1 : s1.status = .Running) (g2 : s2.status = .Running)
    (C1 : (P pl ex).CodeLoaded m1) (C2 : (P pl ex).CodeLoaded m2)
    (hret : t1 0#5 = t2 0#5)
    (K1 : OsRegs t1 r1 a) (K2 : OsRegs t2 r2 a)
    (lpm1 : pm1.length = 88) (lpm2 : pm2.length = 88) (henc : encBit pm1 = encBit pm2)
    (heng : engPubBytes eb1 = engPubBytes eb2) (lt1 : t1b.length = 16) (lt2 : t2b.length = 16)
    (llc1 : lc1.length = 8) (llc2 : lc2.length = 8)
    (lx1 : (a 4#5).toNat = x1.length) (lx2 : (a 4#5).toNat = x2.length)
    (lo1 : o1.length = x1.length) (lo2 : o2.length = x2.length)
    (lb1 : x1.length ≤ 2 ^ 36) (lb2 : x2.length ≤ 2 ^ 36)
    (ns1 : NoSignedWrap (a 3#5) x1.length) (ns2 : NoSignedWrap (a 3#5) x2.length)
    (hcap : CapOk cap)
    (M1 : m1 ⊨ (a 0#5 ↦ₛ pm1) ∗ provEng pl (a 0#5) eb1 ∗ stackFrameAt (sp - 64#64) 4256 ∗
      lib.dataInit pl ∗ ((a 0#5 + 232#64) ↦ₛ (lc1 ++ leBytes 8 (tableAddr pl))) ∗
      (a 6#5 ↦ₛ t1b) ∗ osSaved sp r1 ∗ ioPre io (a 3#5) (a 5#5) x1 o1 ∗ armcapRes pl ca cap ∗ G1)
    (M2 : m2 ⊨ (a 0#5 ↦ₛ pm2) ∗ provEng pl (a 0#5) eb2 ∗ stackFrameAt (sp - 64#64) 4256 ∗
      lib.dataInit pl ∗ ((a 0#5 + 232#64) ↦ₛ (lc2 ++ leBytes 8 (tableAddr pl))) ∗
      (a 6#5 ↦ₛ t2b) ∗ osSaved sp r2 ∗ ioPre io (a 3#5) (a 5#5) x2 o2 ∗ armcapRes pl ca cap ∗
      G2) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 0x103a4) t1 (sp - 64#64) ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 0x103a4) t2 (sp - 64#64) ps2 m2 v2) := by
  -- cbz w0
  refine rstepS hc g1 g2 hP C1 C2 sl_os 14 0x103a4 0x34000400#32
    (.cbz .W32 false (.gpr 0#5) 0x80#64) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_cbz32 0#5 (by decide), ex_cbz32 0#5 (by decide), ← hret]
  by_cases hz : (t1 0#5).truncate 32 = 0#32
  · rw [if_pos hz, show pl.base + BitVec.ofNat 64 (0x103a4 : Nat) + 0x80#64 =
      pl.base + BitVec.ofNat 64 0x10424 by rw [BitVec.add_assoc]; rfl]
    obtain ⟨y1, ly1, X1⟩ := ioPre_post lo1 (Satisfies.of_eq M1 (by
      ac_rfl : _ = ioPre io (a 3#5) (a 5#5) x1 o1 ∗ ((a 0#5 ↦ₛ pm1) ∗ provEng pl (a 0#5) eb1 ∗
        stackFrameAt (sp - 64#64) 4256 ∗ lib.dataInit pl ∗
        ((a 0#5 + 232#64) ↦ₛ (lc1 ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ t1b) ∗
        osSaved sp r1 ∗ armcapRes pl ca cap ∗ G1)))
    obtain ⟨y2, ly2, X2⟩ := ioPre_post lo2 (Satisfies.of_eq M2 (by
      ac_rfl : _ = ioPre io (a 3#5) (a 5#5) x2 o2 ∗ ((a 0#5 ↦ₛ pm2) ∗ provEng pl (a 0#5) eb2 ∗
        stackFrameAt (sp - 64#64) 4256 ∗ lib.dataInit pl ∗
        ((a 0#5 + 232#64) ↦ₛ (lc2 ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ t2b) ∗
        osSaved sp r2 ∗ armcapRes pl ca cap ∗ G2)))
    have Y1 : m1 ⊨ osExit pl sp a r1 lc1 io x1 ca cap pm1 eb1 y1 t1b G1 := by
      unfold osExit; exact Satisfies.of_eq X1 (by ac_rfl)
    have Y2 : m2 ⊨ osExit pl sp a r2 lc2 io x2 ca cap pm2 eb2 y2 t2b G2 := by
      unfold osExit; exact Satisfies.of_eq X2 (by ac_rfl)
    have hpost : OsPost pl sp a r1 r2 lc1 lc2 io x1 x2 ca cap pm1 pm2 G1 G2 m1 m2 :=
      ⟨pm1, pm2, eb1, eb2, y1, y2, t1b, t2b, heng, ⟨lpm1, rfl, Or.inr rfl, ly1, lt1⟩,
        ⟨lpm2, rfl, Or.inr rfl, ly2, lt2⟩, Y1, Y2⟩
    obtain ⟨Z1, S1⟩ := osExit_saved Y1
    obtain ⟨Z2, S2⟩ := osExit_saved Y2
    exact os_fail hP hc c1 c2 r1 r2 a sp hr1 hr2 hs1 hs2 hal s1 s2 _ _ _ _ m1 m2
      (fun f1 f2 A B e1 e2 => hk f1 f2 A B (by rw [e1, e2]; exact hpost)) _ _ g1 g2
      C1 C2 K1 K2 Z1 Z2 S1 S2
  rw [if_neg hz, pc4]
  have slot3 := os_slot_update pl
  have T1 := os_table (pl := pl) (m := m1) (ctx := a 0#5) llc1
    (F := (a 0#5 ↦ₛ pm1) ∗ provEng pl (a 0#5) eb1 ∗ stackFrameAt (sp - 64#64) 4256 ∗
      (a 6#5 ↦ₛ t1b) ∗ osSaved sp r1 ∗ ioPre io (a 3#5) (a 5#5) x1 o1 ∗ armcapRes pl ca cap ∗ G1)
    (Satisfies.of_eq M1 (by ac_rfl)) 24 (by omega) _ slot3
  have T2 := os_table (pl := pl) (m := m2) (ctx := a 0#5) llc2
    (F := (a 0#5 ↦ₛ pm2) ∗ provEng pl (a 0#5) eb2 ∗ stackFrameAt (sp - 64#64) 4256 ∗
      (a 6#5 ↦ₛ t2b) ∗ osSaved sp r2 ∗ ioPre io (a 3#5) (a 5#5) x2 o2 ∗ armcapRes pl ca cap ∗ G2)
    (Satisfies.of_eq M2 (by ac_rfl)) 24 (by omega) _ slot3
  rw [show tableAddr pl + BitVec.ofNat 64 24 = tableAddr pl + 0x18#64 from rfl] at T1 T2
  -- ldr x4, [x19, #0xf0]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 15 0x103a8 0xf9407a64#32
    (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 19#5) 0xf0#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel)
    (by simp [leakedValues, evalAddrMode, K1.x19, K2.x19]) ?_
  rw [ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) _ (by rw [K1.x19]; exact T1.1),
    ex_ldr64_gpr 4#5 19#5 (by decide) (by decide) _ (by rw [K2.x19]; exact T2.1), pc4,
    K1.x19, K2.x19, T1.2.1, T2.2.1]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 16 0x103ac 0xaa1503e3#32
    (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 21#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 3#5 21#5 (by decide) (by decide), ex_mov 3#5 21#5 (by decide) (by decide), pc4]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 17 0x103b0 0xaa1703e2#32
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 23#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 2#5 23#5 (by decide) (by decide), ex_mov 2#5 23#5 (by decide) (by decide), pc4]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 18 0x103b4 0xaa1403e1#32
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 1#5 20#5 (by decide) (by decide), ex_mov 1#5 20#5 (by decide) (by decide), pc4]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 19 0x103b8 0xaa1303e0#32
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 0#5 19#5 (by decide) (by decide), ex_mov 0#5 19#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, K1.x19, K2.x19, K1.x20, K2.x20,
    K1.x21, K2.x21, K1.x23, K2.x23]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 20 0x103bc 0xf9400c84#32
    (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 4#5) 0x18#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel)
    (by simp [leakedValues, evalAddrMode, upd]) ?_
  rw [ex_ldr64_gpr 4#5 4#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact T1.2.2.1),
    ex_ldr64_gpr 4#5 4#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact T2.2.2.1), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, T1.2.2.2, T2.2.2.2]
  refine rstepS hc g1 g2 hP C1 C2 sl_os 21 0x103c0 0xd63f0080#32 (.blr (.gpr 4#5)) (by rfl)
    (by decide) (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  -- generic_aes_gcm_cipher_update
  rw [frame_split (sp - 64#64) 368 3888 4256 rfl rfl (by omega) rfl (by omega)] at M1 M2
  have upre : ∀ (s : State) (m : Memory) (pm eb t lc x o : List (BitVec 8))
      (r : BitVec 5 → BitVec 64) (G : SepProp),
      s.readReg64 .x0 = a 0#5 → s.readReg64 .x1 = a 3#5 → s.readReg64 .x2 = a 4#5 →
      s.readReg64 .x3 = a 5#5 → s.sp = sp - 64#64 →
      pm.length = 88 → (a 4#5).toNat = x.length → o.length = x.length → x.length ≤ 2 ^ 36 →
      NoSignedWrap (a 3#5) x.length →
      (m ⊨ (a 0#5 ↦ₛ pm) ∗ provEng pl (a 0#5) eb ∗
        (stackFrameAt (sp - 64#64 - BitVec.ofNat 64 368) 3888 ∗
          stackFrameAt (sp - 64#64) 368) ∗
        lib.dataInit pl ∗ ((a 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗
        (a 6#5 ↦ₛ t) ∗ osSaved sp r ∗ ioPre io (a 3#5) (a 5#5) x o ∗ armcapRes pl ca cap ∗ G) →
      m ⊨ provUpdatePre pl (pm, eb, io, x, o, ca, cap) s ∗ lib.dataInit pl ∗
        (stackFrameAt (sp - 64#64 - BitVec.ofNat 64 368) 3888 ∗
          ((a 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ t) ∗
          osSaved sp r ∗ G) := by
    intro s m pm eb t lc x o r G h0 h1 h2 h3 hsp hpm hx ho hlb hns M
    unfold provUpdatePre
    dsimp only
    rw [region_frame _ 368 rfl (by omega) (by omega), h0, h1, h2, h3, hsp]
    simp only [sepConj_assoc]
    rw [sat_pure_sep]
    exact ⟨⟨hpm, hx, ho, hlb, hns, hcap⟩, Satisfies.of_eq M (by ac_rfl)⟩
  have U1 := upre (mkS s1 (pl.base + BitVec.ofNat 64 0xff40)
      (upd (upd (upd (upd (upd (upd (upd t1 4#5 (tableAddr pl)) 3#5 (a 5#5)) 2#5 (a 4#5)) 1#5
        (a 3#5)) 0#5 (a 0#5)) 4#5 (pl.base + BitVec.ofNat 64 0xff40)) 30#5
        (pl.base + BitVec.ofNat 64 (0x103c0 + 4))) (sp - 64#64) ps1 m1 v1)
    m1 pm1 eb1 t1b lc1 x1 o1 r1 G1 (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl lpm1 lx1 lo1 lb1 ns1 M1
  have U2 := upre (mkS s2 (pl.base + BitVec.ofNat 64 0xff40)
      (upd (upd (upd (upd (upd (upd (upd t2 4#5 (tableAddr pl)) 3#5 (a 5#5)) 2#5 (a 4#5)) 1#5
        (a 3#5)) 0#5 (a 0#5)) 4#5 (pl.base + BitVec.ofNat 64 0xff40)) 30#5
        (pl.base + BitVec.ofNat 64 (0x103c0 + 4))) (sp - 64#64) ps2 m2 v2)
    m2 pm2 eb2 t2b lc2 x2 o2 r2 G2 (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl lpm2 lx2 lo2 lb2 ns2 M2
  refine hupd stop1 stop2 hc _ _ (pm1, eb1, io, x1, o1, ca, cap) (pm2, eb2, io, x2, o2, ca, cap)
    _ _ ⟨rfl, rfl, g1, g2, C1, C2, rfl, hal, rfl⟩ ?_ ⟨henc, heng, rfl, rfl, rfl⟩ U1 U2 ?_
  · intro k hk4
    have : k = 0#5 ∨ k = 1#5 ∨ k = 2#5 ∨ k = 3#5 := by
      have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases this with rfl | rfl | rfl | rfl <;> simp [mkS, upd]
  intro f1 f2 R1 R2 hpost
  obtain ⟨hr0, eb1', eb2', y1, y2, ly1, ly2, heng', P1, P2⟩ := hpost
  have h1run := R1.run
  have h2run := R2.run
  have E1 := R1.code
  have E2 := R2.code
  have p1 : f1.pc = pl.base + BitVec.ofNat 64 0x103c4 := by rw [R1.pc]; simp [mkS, upd]
  have p2 : f2.pc = pl.base + BitVec.ofNat 64 0x103c4 := by rw [R2.pc]; simp [mkS, upd]
  have sp1 : f1.sp = sp - 64#64 := R1.sp
  have sp2 : f2.sp = sp - 64#64 := R2.sp
  have L1 : OsRegs f1.regs.regs r1 a := by
    refine K1.of_kept fun k h19 h30 => ?_
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [R1.kept k h19 h30]
    simp only [mkS, upd, if_neg (ne 30#5 (by decide)), if_neg (ne 0#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)),
      if_neg (ne 4#5 (by decide))]
  have L2 : OsRegs f2.regs.regs r2 a := by
    refine K2.of_kept fun k h19 h30 => ?_
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [R2.kept k h19 h30]
    simp only [mkS, upd, if_neg (ne 30#5 (by decide)), if_neg (ne 0#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)),
      if_neg (ne 4#5 (by decide))]
  have after : ∀ (s f : State) (pm eb t lc x y : List (BitVec 8))
      (r : BitVec 5 → BitVec 64) (G : SepProp),
      s.readReg64 .x0 = a 0#5 → s.readReg64 .x1 = a 3#5 → s.readReg64 .x3 = a 5#5 →
      s.sp = sp - 64#64 →
      (f.mem ⊨ ((s.readReg64 .x0 ↦ₛ pm) ∗ provEng pl (s.readReg64 .x0) eb ∗
          ioPost io (s.readReg64 .x1) (s.readReg64 .x3) x y ∗ armcapRes pl ca cap ∗
          stackFrame s 368) ∗ lib.dataInit pl ∗
        (stackFrameAt (sp - 64#64 - BitVec.ofNat 64 368) 3888 ∗
          ((a 0#5 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗ (a 6#5 ↦ₛ t) ∗
          osSaved sp r ∗ G)) →
      f.mem ⊨ osExit pl sp a r lc io x ca cap pm eb y t G := by
    intro s f pm eb t lc x y r G h0 h1 h3 hsp M
    rw [region_frame _ 368 rfl (by omega) (by omega), h0, h1, h3, hsp] at M
    unfold osExit
    rw [frame_split (sp - 64#64) 368 3888 4256 rfl rfl (by omega) rfl (by omega)]
    exact Satisfies.of_eq M (by simp only [sepConj_assoc]; ac_rfl)
  have N1 := after _ f1 pm1 eb1' t1b lc1 x1 y1 r1 G1
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl P1
  have N2 := after _ f2 pm2 eb2' t2b lc2 x2 y2 r2 G2
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl P2
  rw [← mkS_self f1, ← mkS_self f2, p1, p2, sp1, sp2]
  generalize f1.regs.regs = u1 at L1 hr0 ⊢
  generalize f2.regs.regs = u2 at L2 hr0 ⊢
  generalize f1.mem = q1 at N1 E1 ⊢
  generalize f2.mem = q2 at N2 E2 ⊢
  generalize f1.pstate = qs1
  generalize f2.pstate = qs2
  generalize f1.vregs.regs = w1
  generalize f2.vregs.regs = w2
  exact os_after_update hP hc hfinal c1 c2 r1 r2 a sp hr1 hr2 hs1 hs2 hal pm1 pm2 eb1' eb2' t1b t2b
    lc1 lc2 x1 x2 y1 y2 io ca cap G1 G2 hk f1 f2 u1 u2 qs1 qs2 q1 q2 w1 w2 h1run h2run E1 E2 hr0
    L1 L2 lpm1 lpm2 henc heng' lt1 lt2 llc1 llc2 ly1 ly2 N1 N2

end walk

/-! ## The whole function -/

/-- One run's memory work up to the first call. -/
theorem os_side {pl : Placement} {m : Memory} {sp : BitVec 64} {r : BitVec 5 → BitVec 64}
    {E AAD IO TAG CAP HW PM F : SepProp}
    (hm : m ⊨ PM ∗ HW ∗ E ∗ AAD ∗ IO ∗ TAG ∗ CAP ∗ stackFrameAt sp 4320 ∗ lib.dataInit pl ∗ F) :
    m.canWrite (sp - 64#64) 8 = true ∧ m.canWrite (sp - 56#64) 8 = true ∧
    (let m1 := (m.write64 (sp - 64#64) (r 29#5)).write64 (sp - 56#64) (r 30#5)
     m1.canWrite (sp - 48#64) 8 = true ∧ m1.canWrite (sp - 40#64) 8 = true ∧
     (let m2 := (m1.write64 (sp - 48#64) (r 19#5)).write64 (sp - 40#64) (r 20#5)
      m2.canWrite (sp - 32#64) 8 = true ∧ m2.canWrite (sp - 24#64) 8 = true ∧
      (let m3 := (m2.write64 (sp - 32#64) (r 21#5)).write64 (sp - 24#64) (r 22#5)
       (∃ Q : SepProp, m3 ⊨ HW ∗ lib.dataInit pl ∗ Q) ∧
       m3.canWrite (sp - 16#64) 8 = true ∧
       (∃ v : BitVec 64, m3.write64 (sp - 16#64) (r 23#5) ⊨ PM ∗ E ∗
          stackFrameAt (sp - 64#64) 4256 ∗ lib.dataInit pl ∗ HW ∗ TAG ∗ osSaved sp r ∗ AAD ∗ IO ∗
          CAP ∗ (((sp - 8#64) ↦₆₄ v) ∗ F))))) := by
  rw [frame_split sp 64 4256 4320 rfl rfl (by omega) rfl (by omega), frame64,
    show BitVec.ofNat 64 64 = 64#64 from rfl] at hm
  unfold osSaved
  generalize lib.dataInit pl = D at hm ⊢
  generalize stackFrameAt (sp - 64#64) 4256 = FR at hm ⊢
  have hm2 : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ((sp - 64#64) ↦₆₄ v0) ∗ ((sp - 56#64) ↦₆₄ v1) ∗ ((sp - 48#64) ↦₆₄ v2) ∗
        ((sp - 40#64) ↦₆₄ v3) ∗ ((sp - 32#64) ↦₆₄ v4) ∗ ((sp - 24#64) ↦₆₄ v5) ∗
        ((sp - 16#64) ↦₆₄ v6) ∗ ((sp - 8#64) ↦₆₄ v7)) ∗
      (FR ∗ PM ∗ HW ∗ E ∗ AAD ∗ IO ∗ TAG ∗ CAP ∗ D ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  clear hm
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2⟩ := hm2
  simp only [sepConj_assoc] at hm2
  generalize hR : ((sp - 8#64) ↦₆₄ o7) ∗ FR ∗ PM ∗ HW ∗ E ∗ AAD ∗ IO ∗ TAG ∗ CAP ∗ D ∗ F = R
    at hm2
  obtain ⟨c0, c1, h1⟩ := two_write (show m ⊨ ((sp - 64#64) ↦₆₄ o0) ∗ ((sp - 56#64) ↦₆₄ o1) ∗
    (((sp - 48#64) ↦₆₄ o2) ∗ ((sp - 40#64) ↦₆₄ o3) ∗ ((sp - 32#64) ↦₆₄ o4) ∗
      ((sp - 24#64) ↦₆₄ o5) ∗ ((sp - 16#64) ↦₆₄ o6) ∗ R) from hm2) (r 29#5) (r 30#5)
  refine ⟨c0, c1, ?_⟩
  intro m1
  have h1' : m1 ⊨ ((sp - 48#64) ↦₆₄ o2) ∗ ((sp - 40#64) ↦₆₄ o3) ∗
      (((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 32#64) ↦₆₄ o4) ∗
        ((sp - 24#64) ↦₆₄ o5) ∗ ((sp - 16#64) ↦₆₄ o6) ∗ R) := Satisfies.of_eq h1 (by ac_rfl)
  obtain ⟨c2, c3, h2⟩ := two_write h1' (r 19#5) (r 20#5)
  refine ⟨c2, c3, ?_⟩
  intro m2
  have h2' : m2 ⊨ ((sp - 32#64) ↦₆₄ o4) ∗ ((sp - 24#64) ↦₆₄ o5) ∗
      (((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
        ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 16#64) ↦₆₄ o6) ∗ R) := Satisfies.of_eq h2 (by ac_rfl)
  obtain ⟨c4, c5, h3⟩ := two_write h2' (r 21#5) (r 22#5)
  refine ⟨c4, c5, ?_⟩
  intro m3
  have h3' : m3 ⊨ ((sp - 16#64) ↦₆₄ o6) ∗
      (((sp - 64#64) ↦₆₄ r 29#5) ∗ ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗
        ((sp - 40#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗ R) :=
    Satisfies.of_eq h3 (by ac_rfl)
  refine ⟨?_, (sat64_read h3').2.2, ?_⟩
  · refine ⟨((sp - 16#64) ↦₆₄ o6) ∗ ((sp - 64#64) ↦₆₄ r 29#5) ∗
      ((sp - 56#64) ↦₆₄ r 30#5) ∗ ((sp - 48#64) ↦₆₄ r 19#5) ∗ ((sp - 40#64) ↦₆₄ r 20#5) ∗
      ((sp - 32#64) ↦₆₄ r 21#5) ∗ ((sp - 24#64) ↦₆₄ r 22#5) ∗ ((sp - 8#64) ↦₆₄ o7) ∗ FR ∗ PM ∗
      E ∗ AAD ∗ IO ∗ TAG ∗ CAP ∗ F, Satisfies.of_eq h3' (by rw [← hR]; ac_rfl)⟩
  · have h4 := sat64_write h3' (r 23#5)
    refine ⟨o7, Satisfies.of_eq h4 (by rw [← hR]; ac_rfl)⟩

theorem oneshot_call {pl : Placement} {ex : String → Option (State → State)} (hEnv : EnvOk pl ex)
    (haad : ProvAadCall2 pl ex 0x10220) (hupd : UpdateCall2 pl ex 0xff40)
    (hfinal : ProvFinalCall2 pl ex 0x102e4) : ProvOneShotCallT pl ex 0x1036c := by
  intro stop1 stop2 hc c1 c2 g1 g2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨pm1, lc1, eb1, ro1, a1, io1, x1, o1, t1, ca1, cap1⟩ := g1
  obtain ⟨pm2, lc2, eb2, ro2, a2, io2, x2, o2, t2, ca2, cap2⟩ := g2
  obtain ⟨henc, heng, hro, hio, hca, hcap⟩ := hpub
  subst hro hio hca hcap
  have hP := placeable hEnv
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  change c1.mem ⊨ (⌜pm1.length = 88 ∧ lc1.length = 8 ∧ (c1.readReg64 .x2).toNat = a1.length ∧
        (c1.readReg64 .x4).toNat = x1.length ∧ o1.length = x1.length ∧ x1.length ≤ 2 ^ 36 ∧
        NoSignedWrap (c1.readReg64 .x3) x1.length ∧ t1.length = 16 ∧ CapOk cap1⌝ ∗
      (c1.readReg64 .x0 ↦ₛ pm1) ∗
      ((c1.readReg64 .x0 + 232#64) ↦ₛ (lc1 ++ leBytes 8 (tableAddr pl))) ∗
      provEng pl (c1.readReg64 .x0) eb1 ∗ bytesIn ro1 (c1.readReg64 .x1) a1 ∗
      ioPre io1 (c1.readReg64 .x3) (c1.readReg64 .x5) x1 o1 ∗ (c1.readReg64 .x6 ↦ₛ t1) ∗
      armcapRes pl ca1 cap1 ∗ stackFrame c1 4320) ∗ lib.dataInit pl ∗ F1 at hm1
  change c2.mem ⊨ (⌜pm2.length = 88 ∧ lc2.length = 8 ∧ (c2.readReg64 .x2).toNat = a2.length ∧
        (c2.readReg64 .x4).toNat = x2.length ∧ o2.length = x2.length ∧ x2.length ≤ 2 ^ 36 ∧
        NoSignedWrap (c2.readReg64 .x3) x2.length ∧ t2.length = 16 ∧ CapOk cap1⌝ ∗
      (c2.readReg64 .x0 ↦ₛ pm2) ∗
      ((c2.readReg64 .x0 + 232#64) ↦ₛ (lc2 ++ leBytes 8 (tableAddr pl))) ∗
      provEng pl (c2.readReg64 .x0) eb2 ∗ bytesIn ro1 (c2.readReg64 .x1) a2 ∗
      ioPre io1 (c2.readReg64 .x3) (c2.readReg64 .x5) x2 o2 ∗ (c2.readReg64 .x6 ↦ₛ t2) ∗
      armcapRes pl ca1 cap1 ∗ stackFrame c2 4320) ∗ lib.dataInit pl ∗ F2 at hm2
  rw [region_frame c1 4320 rfl (by omega) (by omega)] at hm1
  rw [region_frame c2 4320 rfl (by omega) (by omega)] at hm2
  have e10 : c1.readReg64 .x0 = c1.regs.regs 0#5 := rfl
  have e11 : c1.readReg64 .x1 = c1.regs.regs 1#5 := rfl
  have e12 : c1.readReg64 .x2 = c1.regs.regs 2#5 := rfl
  have e13 : c1.readReg64 .x3 = c1.regs.regs 3#5 := rfl
  have e14 : c1.readReg64 .x4 = c1.regs.regs 4#5 := rfl
  have e15 : c1.readReg64 .x5 = c1.regs.regs 5#5 := rfl
  have e16 : c1.readReg64 .x6 = c1.regs.regs 6#5 := rfl
  have e20 : c2.readReg64 .x0 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have e21 : c2.readReg64 .x1 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have e22 : c2.readReg64 .x2 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  have e23 : c2.readReg64 .x3 = c1.regs.regs 3#5 := (hargs 3#5 (by decide)).symm
  have e24 : c2.readReg64 .x4 = c1.regs.regs 4#5 := (hargs 4#5 (by decide)).symm
  have e25 : c2.readReg64 .x5 = c1.regs.regs 5#5 := (hargs 5#5 (by decide)).symm
  have e26 : c2.readReg64 .x6 = c1.regs.regs 6#5 := (hargs 6#5 (by decide)).symm
  have b0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have b1 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have b2 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  have b3 : c2.regs.regs 3#5 = c1.regs.regs 3#5 := (hargs 3#5 (by decide)).symm
  have b4 : c2.regs.regs 4#5 = c1.regs.regs 4#5 := (hargs 4#5 (by decide)).symm
  have b5 : c2.regs.regs 5#5 = c1.regs.regs 5#5 := (hargs 5#5 (by decide)).symm
  have b6 : c2.regs.regs 6#5 = c1.regs.regs 6#5 := (hargs 6#5 (by decide)).symm
  rw [sepConj_assoc, sat_pure_sep, e10, e11, e12, e13, e14, e15, e16] at hm1
  rw [sepConj_assoc, sat_pure_sep, e20, e21, e22, e23, e24, e25, e26, ← hsp] at hm2
  obtain ⟨⟨lpm1, llc1, la1, lx1, lo1, lb1, ns1, lt1, hcapok⟩, hm1⟩ := hm1
  obtain ⟨⟨lpm2, llc2, la2, lx2, lo2, lb2, ns2, lt2, _⟩, hm2⟩ := hm2
  simp only [sepConj_assoc] at hm1 hm2
  rw [← mkS_self c1, ← mkS_self c2, hpc1, hpc2, ← hsp]
  generalize hr1 : c1.regs.regs = r1 at hm1 hm2 la1 la2 lx1 lx2 ns1 ns2 b0 b1 b2 b3 b4 b5 b6 hlr
  generalize hr2 : c2.regs.regs = r2 at b0 b1 b2 b3 b4 b5 b6 hlr
  generalize hmm1 : c1.mem = m1 at hm1 hCL1 ⊢
  generalize hmm2 : c2.mem = m2 at hm2 hCL2 ⊢
  generalize hspp : c1.sp = sp at hm1 hm2 hal ⊢
  generalize c1.pstate = ps1
  generalize c2.pstate = ps2
  generalize c1.vregs.regs = v1
  generalize c2.vregs.regs = v2
  have S1 := os_side (pl := pl) (r := r1) hm1
  have S2 := os_side (pl := pl) (r := r2) hm2
  obtain ⟨w10, w11, S1⟩ := S1
  obtain ⟨w20, w21, S2⟩ := S2
  have hal' : (sp - 64#64) &&& 0b1111#64 = 0#64 := al16_sub sp 64 rfl (by decide) hal
  have aneg : sp + 0xffffffffffffffc0#64 = sp - 64#64 := by bv_omega
  have a8 : sp - 64#64 + 8#64 = sp - 56#64 := by bv_omega
  have a16 : sp - 64#64 + 16#64 = sp - 48#64 := by bv_omega
  have a24 : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
  have a32 : sp - 64#64 + 32#64 = sp - 32#64 := by bv_omega
  have a40 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have a48 : sp - 64#64 + 48#64 = sp - 16#64 := by bv_omega
  refine rstepS hc hrun1 hrun2 hP hCL1 hCL2 sl_os 0 0x1036c 0xd503233f#32 (.hint 0x19#7)
    (by rfl) (by decide) (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_hint, ex_hint, pc4]
  refine rstepC hc hrun1 hrun2 hP hCL1 hCL2 sl_os 1 0x10370 0xa9bc7bfd#32
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffc0#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact w10)
      (by rw [aneg, a8]; exact w11),
    ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact w20)
      (by rw [aneg, a8]; exact w21), pc4, aneg, a8]
  intro C1 C2
  rw [mkS_mem] at C1 C2
  generalize (m1.write64 (sp - 64#64) (r1 29#5)).write64 (sp - 56#64) (r1 30#5) = n1 at S1 C1 ⊢
  generalize (m2.write64 (sp - 64#64) (r2 29#5)).write64 (sp - 56#64) (r2 30#5) = n2 at S2 C2 ⊢
  obtain ⟨w12, w13, S1⟩ := S1
  obtain ⟨w22, w23, S2⟩ := S2
  refine rstepS hc hrun1 hrun2 hP C1 C2 sl_os 2 0x10374 0x910003fd#32
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_add_gpr_sp 29#5 (by decide), ex_add_gpr_sp 29#5 (by decide), pc4]
  simp only [show BitVec.zeroExtend 64 (0#12) = 0#64 from rfl, BitVec.add_zero]
  refine rstepC hc hrun1 hrun2 hP C1 C2 sl_os 3 0x10378 0xa90153f3#32
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact w12)
      (by rw [a16, a24]; exact w13),
    ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact w22)
      (by rw [a16, a24]; exact w23), pc4, a16, a24]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro D1 D2
  rw [mkS_mem] at D1 D2
  generalize (n1.write64 (sp - 48#64) (r1 19#5)).write64 (sp - 40#64) (r1 20#5) = p1 at S1 D1 ⊢
  generalize (n2.write64 (sp - 48#64) (r2 19#5)).write64 (sp - 40#64) (r2 20#5) = p2 at S2 D2 ⊢
  obtain ⟨w14, w15, S1⟩ := S1
  obtain ⟨w24, w25, S2⟩ := S2
  refine rstepS hc hrun1 hrun2 hP D1 D2 sl_os 4 0x1037c 0xaa0303f4#32
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 3#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 20#5 3#5 (by decide) (by decide), ex_mov 20#5 3#5 (by decide) (by decide), pc4]
  refine rstepS hc hrun1 hrun2 hP D1 D2 sl_os 5 0x10380 0xaa0003f3#32
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 19#5 0#5 (by decide) (by decide), ex_mov 19#5 0#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  refine rstepC hc hrun1 hrun2 hP D1 D2 sl_os 6 0x10384 0xa9025bf5#32
    (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_stp64_sp 21#5 22#5 (by decide) (by decide) _ hal' (by rw [a32]; exact w14)
      (by rw [a32, a40]; exact w15),
    ex_stp64_sp 21#5 22#5 (by decide) (by decide) _ hal' (by rw [a32]; exact w24)
      (by rw [a32, a40]; exact w25), pc4, a32, a40]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro E1 E2
  rw [mkS_mem] at E1 E2
  generalize (p1.write64 (sp - 32#64) (r1 21#5)).write64 (sp - 24#64) (r1 22#5) = q1 at S1 E1 ⊢
  generalize (p2.write64 (sp - 32#64) (r2 21#5)).write64 (sp - 24#64) (r2 22#5) = q2 at S2 E2 ⊢
  obtain ⟨⟨Q1, HQ1⟩, w16, S1⟩ := S1
  obtain ⟨⟨Q2, HQ2⟩, w26, S2⟩ := S2
  refine rstepS hc hrun1 hrun2 hP E1 E2 sl_os 7 0x10388 0xaa0503f5#32
    (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 5#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 21#5 5#5 (by decide) (by decide), ex_mov 21#5 5#5 (by decide) (by decide), pc4]
  refine rstepS hc hrun1 hrun2 hP E1 E2 sl_os 8 0x1038c 0xaa0603f6#32
    (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 6#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 22#5 6#5 (by decide) (by decide), ex_mov 22#5 6#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  have slot2 := os_slot (pl := pl) 2 "ossl_gcm_aad_update" 0x10220 rfl (by decide +kernel)
  have T1 := os_table (pl := pl) (m := q1) (ctx := r1 0#5) llc1 HQ1 16 (by omega) _ slot2
  have T2 := os_table (pl := pl) (m := q2) (ctx := r1 0#5) llc2 HQ2 16 (by omega) _ slot2
  rw [show tableAddr pl + BitVec.ofNat 64 16 = tableAddr pl + 0x10#64 from rfl] at T1 T2
  refine rstepS hc hrun1 hrun2 hP E1 E2 sl_os 9 0x10390 0xf9407803#32
    (.ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0xf0#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel)
    (by simp [leakedValues, evalAddrMode, upd, b0]) ?_
  rw [ex_ldr64_gpr 3#5 0#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact T1.1),
    ex_ldr64_gpr 3#5 0#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, b0]; exact T2.1), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, b0, T1.2.1, T2.2.1]
  refine rstepS hc hrun1 hrun2 hP E1 E2 sl_os 10 0x10394 0xf9400863#32
    (.ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 3#5) 0x10#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel)
    (by simp [leakedValues, evalAddrMode, upd]) ?_
  rw [ex_ldr64_gpr 3#5 3#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_true]; exact T1.2.2.1),
    ex_ldr64_gpr 3#5 3#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_true]; exact T2.2.2.1), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, T1.2.2.2, T2.2.2.2]
  refine rstepC hc hrun1 hrun2 hP E1 E2 sl_os 11 0x10398 0xf9001bf7#32
    (.str .X64 (.gpr 23#5) (.Offset .sp 0x30#64)) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_str64_sp 23#5 (by decide) _ hal' (by rw [a48]; exact w16),
    ex_str64_sp 23#5 (by decide) _ hal' (by rw [a48]; exact w26), pc4, a48]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro H1 H2
  rw [mkS_mem] at H1 H2
  generalize q1.write64 (sp - 16#64) (r1 23#5) = u1 at S1 H1 ⊢
  generalize q2.write64 (sp - 16#64) (r2 23#5) = u2 at S2 H2 ⊢
  obtain ⟨v71, M1⟩ := S1
  obtain ⟨v72, M2⟩ := S2
  refine rstepS hc hrun1 hrun2 hP H1 H2 sl_os 12 0x1039c 0xaa0403f7#32
    (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 4#5) .LSL 0) (by rfl) (by decide)
    (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_mov 23#5 4#5 (by decide) (by decide), ex_mov 23#5 4#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  refine rstepS hc hrun1 hrun2 hP H1 H2 sl_os 13 0x103a0 0xd63f0060#32 (.blr (.gpr 3#5))
    (by rfl) (by decide) (os_noreloc _ (by decide) (by decide)) (by decide +kernel) rfl ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  -- ossl_gcm_aad_update
  rw [frame_split (sp - 64#64) 80 4176 4256 rfl rfl (by omega) rfl (by omega)] at M1 M2
  have apre : ∀ (s : State) (m : Memory) (pm eb a : List (BitVec 8)) (HW TAG SV IO CAP G : SepProp),
      s.readReg64 .x0 = r1 0#5 → s.readReg64 .x1 = r1 1#5 → s.readReg64 .x2 = r1 2#5 →
      s.sp = sp - 64#64 → (r1 2#5).toNat = a.length →
      (m ⊨ (r1 0#5 ↦ₛ pm) ∗ provEng pl (r1 0#5) eb ∗
        (stackFrameAt (sp - 64#64 - BitVec.ofNat 64 80) 4176 ∗ stackFrameAt (sp - 64#64) 80) ∗
        lib.dataInit pl ∗ HW ∗ TAG ∗ SV ∗ bytesIn ro1 (r1 1#5) a ∗ IO ∗ CAP ∗ G) →
      m ⊨ provBytesPre 80 pl (eb, ro1, a) s ∗ lib.dataInit pl ∗
        (stackFrameAt (sp - 64#64 - BitVec.ofNat 64 80) 4176 ∗ (r1 0#5 ↦ₛ pm) ∗ HW ∗ TAG ∗ SV ∗
          IO ∗ CAP ∗ G) := by
    intro s m pm eb a HW TAG SV IO CAP G h0 h1 h2 hs hl M
    rw [provBytesPre_eq, region_frame _ 80 rfl (by omega) (by omega), h0, h1, h2, hs]
    simp only [sepConj_assoc]
    rw [sat_pure_sep]
    exact ⟨hl, Satisfies.of_eq M (by simp only [sepConj_assoc]; ac_rfl)⟩
  have A1 := apre (mkS c1 (pl.base + BitVec.ofNat 64 0x10220)
      (upd (upd (upd (upd (upd (upd (upd (upd (upd r1 29#5 (sp - 64#64)) 20#5 (r1 3#5)) 19#5
        (r1 0#5)) 21#5 (r1 5#5)) 22#5 (r1 6#5)) 3#5 (tableAddr pl)) 3#5
        (pl.base + BitVec.ofNat 64 0x10220)) 23#5 (r1 4#5)) 30#5
        (pl.base + BitVec.ofNat 64 (0x103a0 + 4))) (sp - 64#64) ps1 u1 v1)
    u1 pm1 eb1 a1 _ _ _ _ _ (((sp - 8#64) ↦₆₄ v71) ∗ F1) (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl la1 M1
  have A2 := apre (mkS c2 (pl.base + BitVec.ofNat 64 0x10220)
      (upd (upd (upd (upd (upd (upd (upd (upd (upd r2 29#5 (sp - 64#64)) 20#5 (r2 3#5)) 19#5
        (r1 0#5)) 21#5 (r2 5#5)) 22#5 (r2 6#5)) 3#5 (tableAddr pl)) 3#5
        (pl.base + BitVec.ofNat 64 0x10220)) 23#5 (r2 4#5)) 30#5
        (pl.base + BitVec.ofNat 64 (0x103a0 + 4))) (sp - 64#64) ps2 u2 v2)
    u2 pm2 eb2 a2 _ _ _ _ _ (((sp - 8#64) ↦₆₄ v72) ∗ F2) (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, b0])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, b1])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, b2]) rfl la2 M2
  refine haad stop1 stop2 hc _ _ (eb1, ro1, a1) (eb2, ro1, a2) _ _
    ⟨rfl, rfl, hrun1, hrun2, H1, H2, rfl, hal', rfl⟩ ?_ ⟨heng, rfl⟩ A1 A2 ?_
  · intro k hk3
    have : k = 0#5 ∨ k = 1#5 ∨ k = 2#5 := by
      have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
    rcases this with rfl | rfl | rfl <;> simp [mkS, upd, b0, b1, b2]
  intro f1 f2 R1 R2 hpost
  obtain ⟨hr0, eb1', eb2', heng', P1, P2⟩ := hpost
  have h1run := R1.run
  have h2run := R2.run
  have J1 := R1.code
  have J2 := R2.code
  have fp1 : f1.pc = pl.base + BitVec.ofNat 64 0x103a4 := by rw [R1.pc]; simp [mkS, upd]
  have fp2 : f2.pc = pl.base + BitVec.ofNat 64 0x103a4 := by rw [R2.pc]; simp [mkS, upd]
  have sp1 : f1.sp = sp - 64#64 := R1.sp
  have sp2 : f2.sp = sp - 64#64 := R2.sp
  have L1 : OsRegs f1.regs.regs r1 r1 := by
    have K : OsRegs (upd (upd (upd (upd (upd (upd (upd (upd (upd r1 29#5 (sp - 64#64)) 20#5
        (r1 3#5)) 19#5 (r1 0#5)) 21#5 (r1 5#5)) 22#5 (r1 6#5)) 3#5 (tableAddr pl)) 3#5
        (pl.base + BitVec.ofNat 64 0x10220)) 23#5 (r1 4#5)) 30#5
        (pl.base + BitVec.ofNat 64 (0x103a0 + 4))) r1 r1 := by
      refine ⟨by simp [upd], by simp [upd], by simp [upd], by simp [upd], by simp [upd],
        fun k h1 h2 => ?_⟩
      have ne : ∀ j : BitVec 5, j.toNat < 24 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp [upd, ne 3#5 (by decide), ne 19#5 (by decide), ne 20#5 (by decide),
        ne 21#5 (by decide), ne 22#5 (by decide), ne 23#5 (by decide), ne 29#5 (by decide),
        ne 30#5 (by decide)]
    exact K.of_kept fun k h19 h30 => R1.kept k h19 h30
  have L2 : OsRegs f2.regs.regs r2 r1 := by
    have K : OsRegs (upd (upd (upd (upd (upd (upd (upd (upd (upd r2 29#5 (sp - 64#64)) 20#5
        (r2 3#5)) 19#5 (r1 0#5)) 21#5 (r2 5#5)) 22#5 (r2 6#5)) 3#5 (tableAddr pl)) 3#5
        (pl.base + BitVec.ofNat 64 0x10220)) 23#5 (r2 4#5)) 30#5
        (pl.base + BitVec.ofNat 64 (0x103a0 + 4))) r2 r1 := by
      refine ⟨by simp [upd], by simp [upd, b3], by simp [upd, b5], by simp [upd, b6],
        by simp [upd, b4], fun k h1 h2 => ?_⟩
      have ne : ∀ j : BitVec 5, j.toNat < 24 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      simp [upd, ne 3#5 (by decide), ne 19#5 (by decide), ne 20#5 (by decide),
        ne 21#5 (by decide), ne 22#5 (by decide), ne 23#5 (by decide), ne 29#5 (by decide),
        ne 30#5 (by decide)]
    exact K.of_kept fun k h19 h30 => R2.kept k h19 h30
  have after : ∀ (s f : State) (pm eb a : List (BitVec 8)) (HW TAG SV IO CAP G : SepProp),
      s.readReg64 .x0 = r1 0#5 → s.readReg64 .x1 = r1 1#5 → s.sp = sp - 64#64 →
      (f.mem ⊨ (provEng pl (s.readReg64 .x0) eb ∗ bytesIn ro1 (s.readReg64 .x1) a ∗
          stackFrame s 80) ∗ lib.dataInit pl ∗
        (stackFrameAt (sp - 64#64 - BitVec.ofNat 64 80) 4176 ∗ (r1 0#5 ↦ₛ pm) ∗ HW ∗ TAG ∗ SV ∗
          IO ∗ CAP ∗ G)) →
      f.mem ⊨ (r1 0#5 ↦ₛ pm) ∗ provEng pl (r1 0#5) eb ∗ stackFrameAt (sp - 64#64) 4256 ∗
        lib.dataInit pl ∗ HW ∗ TAG ∗ SV ∗ IO ∗ CAP ∗ (bytesIn ro1 (r1 1#5) a ∗ G) := by
    intro s f pm eb a HW TAG SV IO CAP G h0 h1 hs M
    rw [region_frame _ 80 rfl (by omega) (by omega), h0, h1, hs] at M
    rw [frame_split (sp - 64#64) 80 4176 4256 rfl rfl (by omega) rfl (by omega)]
    exact Satisfies.of_eq M (by simp only [sepConj_assoc]; ac_rfl)
  have N1 := after _ f1 pm1 eb1' a1 _ _ _ _ _ (((sp - 8#64) ↦₆₄ v71) ∗ F1)
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false]) rfl P1
  have N2 := after _ f2 pm2 eb2' a2 _ _ _ _ _ (((sp - 8#64) ↦₆₄ v72) ∗ F2)
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, b0])
    (by simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, b1]) rfl P2
  rw [← mkS_self f1, ← mkS_self f2, fp1, fp2, sp1, sp2]
  generalize f1.regs.regs = z1 at L1 hr0 ⊢
  generalize f2.regs.regs = z2 at L2 hr0 ⊢
  generalize f1.mem = k1 at N1 J1 ⊢
  generalize f2.mem = k2 at N2 J2 ⊢
  generalize f1.pstate = qs1
  generalize f2.pstate = qs2
  generalize f1.vregs.regs = w1
  generalize f2.vregs.regs = w2
  have hx1 : ∀ k : BitVec 5, k.toNat < 7 → c1.regs.regs k = r1 k := fun k _ => by rw [hr1]
  have hx2 : ∀ k : BitVec 5, k.toNat < 7 → c2.regs.regs k = r1 k := fun k hk7 => by
    rw [← hargs k (by omega), hr1]
  have hk' : ∀ f1 f2, Ret pl ex c1 f1 → Ret pl ex c2 f2 →
      OsPost pl sp r1 r1 r2 lc1 lc2 io1 x1 x2 ca1 cap1 pm1 pm2
        (bytesIn ro1 (r1 1#5) a1 ∗ ((sp - 8#64) ↦₆₄ v71) ∗ F1)
        (bytesIn ro1 (r1 1#5) a2 ∗ ((sp - 8#64) ↦₆₄ v72) ∗ F2) f1.mem f2.mem →
      ObsEquiv (P pl ex) arity stop1 stop2 f1 f2 := by
    intro f1 f2 A B hq
    obtain ⟨q1, q2, e1, e2, y1, y2, u1, u2, he, Q1, Q2, X1, X2⟩ := hq
    exact hk f1 f2 A B ⟨q1, q2, e1, e2, y1, y2, u1, u2, he,
      os_back (eb := eb1) (o := o1) (t := t1) hx1 hspp Q1 X1,
      os_back (eb := eb2) (o := o2) (t := t2) hx2 (hsp.symm.trans hspp) Q2 X2⟩
  exact os_after_aad hP hc hupd hfinal c1 c2 r1 r2 r1 sp hr1 hr2 hspp (hsp.symm.trans hspp)
    hal' pm1 pm2 eb1' eb2' t1 t2 lc1 lc2 x1 x2 o1 o2 io1 ca1 cap1 _ _ hk' f1 f2 z1 z2 qs1 qs2
    k1 k2 w1 w2 h1run h2run J1 J2 hr0 L1 L2 lpm1 lpm2 henc heng' lt1 lt2 llc1 llc2 lx1 lx2
    lo1 lo2 lb1 lb2 ns1 ns2 hcapok N1 N2

/-- `ossl_gcm_one_shot` meets its call contract with the post `provOneShotExitsPost`, given the
contracts (with the goal's posts) of the three functions it calls through the provider table. -/
theorem oneshot_ct (haad : ∀ pl ex, EnvOk pl ex → ProvAadCall2 pl ex 0x10220)
    (hupd : ∀ pl ex, EnvOk pl ex → UpdateCall2 pl ex 0xff40)
    (hfinal : ∀ pl ex, EnvOk pl ex → ProvFinalCall2 pl ex 0x102e4) :
    ctPublicCallOk "ossl_gcm_one_shot" 8 provOneShotPre provOneShotPub provOneShotExitsPost :=
  ⟨by unfold lib opensslDebianAesGcmCtLib; decide +kernel,
    ctCallOk_of_call 0x1036c 8 (by decide +kernel) (by decide +kernel)
      fun pl ex hE => oneshot_call hE (haad pl ex hE) (hupd pl ex hE) (hfinal pl ex hE)⟩

end AesCtGoal
end

section
/-! # Piece: `ossl_gcm_one_shot` from the pieces on `ossl_gcm_aad_update` and `ossl_gcm_cipher_final`
and the milestone on `generic_aes_gcm_cipher_update` -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw

theorem piece_oneshot :
    ctPublicCallOk "ossl_gcm_one_shot" 8 provOneShotPre provOneShotPub provOneShotExitsPost :=
  oneshot_ct
    (fun pl ex hE => callCT_of_bundle (name := "ossl_gcm_aad_update") (by decide)
      (ctPublicCallOk_ossl_gcm_aad_update.2.2 pl ex hE))
    (fun pl ex hE => callCT_of_bundle
      (name := "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]") (by decide)
      (ctCallOk_generic_aes_gcm_cipher_update.2 pl ex hE))
    (fun pl ex hE => callCT_of_bundle (name := "ossl_gcm_cipher_final") (by decide)
      (ctPublicCallOk_ossl_gcm_cipher_final.2.2 pl ex hE))

end AesCtGoal
end

open AesGcmDebianCt Arm64 Arm64.Obj in
theorem solution : type_of% @AesCtGoal.piece_oneshot := @AesCtGoal.piece_oneshot
