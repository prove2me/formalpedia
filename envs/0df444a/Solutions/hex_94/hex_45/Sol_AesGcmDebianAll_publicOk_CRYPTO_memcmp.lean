-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_CRYPTO_memcmp
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:16:34.334158+00:00
-- url     : https://prove2.me/submissions/0a8a1eaf-979e-44d1-8182-2ff462757cf7

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Definitions.hex_51.hex_35.Def_Musl_ExternHooks
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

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
end SepProp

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

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

end Memory

namespace Heap

end Heap

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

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

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64

end
end

section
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

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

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

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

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

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmAllFw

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

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmAllLib.Placeable pl := h.1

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
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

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

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_orr_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ||| shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, hd, hn, hk]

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

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw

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

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

theorem internalOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R := by
    have h1 : s0.mem ⊨ (UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl)) ∗ R := hpre
    have h2 := sat_sep_mono h1 (show UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ⊢
      ((spec cpu pl).pre x s0 ∗ roData pl) from
        SepProp.entails_iff.mpr fun _ hh => hh.1)
    exact Satisfies.of_eq h2 (by simp only [sepConj_assoc])
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩

theorem publicOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmAllLib.exports)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    publicOk name spec :=
  ⟨hexp, internalOk_of off hsym hmem h⟩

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
/-! Shared lemmas for the `memcpy` and `CRYPTO_memcmp` hooks: writing bytes given by a function of
the address (`writeFn`), the heaps `fHeap` it produces, reading a byte string out of `↦ₛ`/`↦ᵣ`. -/

open Arm64

namespace AesGcmDebianAllNonvac.Hk

/-! ## Single-byte writes -/

/-! ## Writing `f x` at each address `x` of a region -/

/-! ## Heaps -/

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

theorem stack_phys (sp : BitVec 64) (m : Memory) :
    (regionHeap (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack m).phys
        (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) =
      some (.rw (m.read8 (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack))) := by
  simp [regionHeap, InRegion, VerifiedLibraries.Musl.externStack]

/-! ## Register writes -/

end AesGcmDebianAllNonvac.Hk

end
end

section
section
/-! # `CRYPTO_memcmp` meets the constant-time comparison contracts (total correctness)

`CRYPTO_memcmp(p, q, n)` (`arm64cpuid`, text offset `0x10570`): returns `0` at once for `n = 0`,
compares two 64-bit pairs for `n = 16`, and otherwise ORs the byte differences in a loop. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Memcmp

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebianAllNonvac.Hk

/-! ## Code -/

def words : List (BitVec 32) :=
  [0xd503245f#32, 0x4a030063#32, 0xb4000282#32, 0xf100405f#32, 0x54000181#32, 0xa9402408#32,
   0xa9402c2a#32, 0xca0a0108#32, 0xca0b0129#32, 0xaa090108#32, 0xd2800020#32, 0xf100011f#32,
   0x9a8003e0#32, 0xd65f03c0#32, 0xd503201f#32, 0xd503201f#32, 0x38401404#32, 0x38401425#32,
   0x4a050084#32, 0x2a040063#32, 0xf1000442#32, 0x54ffff61#32, 0x4b0303e0#32, 0x531f7c00#32,
   0xd65f03c0#32]

abbrev F : Nat := 0x10570

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel

theorem noreloc : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F ∨ F + 100 ≤ r.off)) = true := by decide +kernel

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat) (hk : k < 25)
    (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F + 4 * k)) = some ins := by
  have hk' : k < words.length := hk
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk'
  rw [hw] at hd
  exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
    ⟨rfl, by unfold F; omega, by unfold F; omega⟩
    (relocAt_none_of_range noreloc (by unfold F; omega) (by unfold F; omega)) hd

end

/-! ## Instructions not in the framework -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_eor_shift32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ^^^ (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn, hk]

theorem ex_orr_shift32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ||| (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn, hk]

theorem ex_eor_shift64 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ^^^ r k)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn, hk]

theorem ex_csel_xzr (c : CondCode) (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps then 0#64 else r k)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hk]

theorem ex_ldrb_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n)
    (off : BitVec 64) (hr : m.canRead (r n) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t ((m.read8 (r n)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn, htn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_neg32 (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((0#32 - (r k).truncate 32).zeroExtend 64)) sp ps m v := by
  have e : ∀ x y : BitVec 32, (AddWithCarry32 x (~~~y) true).1 = x - y := by
    intro x y
    have : (AddWithCarry32 x (~~~y) true).1 =
        ((1#33 + ((~~~y).zeroExtend 33 + x.zeroExtend 33)).truncate 32) := rfl
    rw [this]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_sub]
    have hx := x.isLt; have hy := y.isLt
    omega
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift32,
    State.readReg32, e, hd, hk]

theorem ex_ubfm32 (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W32 .UBFM (.gpr d) (.gpr d) 31 31) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d ((((r d).truncate 32) >>> 31).zeroExtend 64)) sp ps m v := by
  have e : ∀ x y : BitVec 64, evalBitfield .W32 .UBFM x y 31 31 =
      ((y.truncate 32) >>> 31).zeroExtend 64 := by
    intro x y
    have : (BitVec.truncate 32 ((y.truncate 32).zeroExtend 64)) = y.truncate 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi] <;> omega
    show (BitVec.truncate 32 ((y.truncate 32).zeroExtend 64 >>> 31)).zeroExtend 64 = _
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, BitVec.getLsbD_ushiftRight]
    intro _ _; omega
  simp only [execInstWithSvc, execBitfield, State.readReg, State.writeReg, mkS_readGpr, hd, if_false, e,
    mkS_writeGpr, mkS_advancePC, State.readReg32]
  have k : ∀ w : BitVec 32, BitVec.truncate 32 (w.zeroExtend 64) = w := by
    intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi] <;> omega
  simp only [k]

end exec

/-! ## Flags and comparisons -/

theorem cmp64_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have : (AddWithCarry64 x (~~~y) true).2.z =
      ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) := rfl
  rw [this, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

theorem or_xor_byte (a b c : BitVec 8) :
    (((a.zeroExtend 64).truncate 32 |||
      ((((b.zeroExtend 64).truncate 32 ^^^ (c.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32)).zeroExtend 64)
      = (a ||| (b ^^^ c)).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h : i < 8
  · simp [h, hi, show i < 32 by omega]
  · simp [BitVec.getLsbD_of_ge a i (by omega), BitVec.getLsbD_of_ge b i (by omega),
      BitVec.getLsbD_of_ge c i (by omega), BitVec.getLsbD_of_ge (a ||| (b ^^^ c)) i (by omega)]

theorem take_step (bs cs : List (BitVec 8)) (i : Nat) (hb : i < bs.length) (hc : i < cs.length) :
    bs.take (i + 1) = cs.take (i + 1) ↔ bs.take i = cs.take i ∧ bs[i] = cs[i] := by
  rw [List.take_succ_eq_append_getElem hb, List.take_succ_eq_append_getElem hc]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem w0_byte : ∀ a : BitVec 8,
    ((0#32 - (a.zeroExtend 64).truncate 32) >>> 31 = 0#32) ↔ a = 0#8 := by decide +kernel

theorem add_add_ofNat' (a : BitVec 64) (i : Nat) :
    a + 8#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (8 + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem read64_byte (m : Memory) (a : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.read64 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  unfold Memory.read64
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb']
  interval_cases i <;> interval_cases j <;>
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> rfl

theorem read64_eq_iff (m : Memory) (a b : BitVec 64) :
    m.read64 a = m.read64 b ↔
      ∀ i < 8, m.read8 (a + BitVec.ofNat 64 i) = m.read8 (b + BitVec.ofNat 64 i) := by
  constructor
  · intro h i hi
    rw [← read64_byte m a i hi, ← read64_byte m b i hi, h]
  · intro h
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
    have h6 := h 6 (by omega); have h7 := h 7 (by omega)
    unfold Memory.read64
    rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## The runs -/

/-- What a run leaves: back at `x30`, memory and stack unchanged, callee-saved registers kept, and
`w0 = 0` exactly when `Eq`. -/
def Done (s0 : State) (Eq : Prop) (sf : State) : Prop :=
  ∃ (r : BitVec 5 → BitVec 64) (ps : PState),
    sf = mkS s0 (s0.regs.regs 30#5) r s0.sp ps s0.mem s0.vregs.regs ∧
    (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r i = s0.regs.regs i) ∧
    ((r 0#5).truncate 32 = 0#32 ↔ Eq)

section run
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- `pc` at instruction `k` of the function. -/
def A (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

theorem A4 (k : Nat) : A pl k + 4#64 = A pl (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

/-- Branch targets. -/
theorem br (k k' : Nat) (off : BitVec 64) (h : BitVec.ofNat 64 (F + 4 * k) + off =
    BitVec.ofNat 64 (F + 4 * k')) : A pl k + off = A pl k' := by
  unfold A; rw [BitVec.add_assoc, h]

/-- The state at instruction `k` with registers `r` and flags `ps`. -/
abbrev St (pl : Placement) (s0 : State) (k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) : State :=
  mkS s0 (A pl k) r s0.sp ps s0.mem s0.vregs.regs

theorem go (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) {k : Nat} (hk : k < 25) {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} (ins : Instr) (hd : words[k]?.bind decode = some ins)
    {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 k r ps) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r ps) Q :=
  Reach.step hrun (ft hE hC k hk ins hd) he h hg

theorem done_of {s0 : State} {Eq : Prop} (g : BitVec 5 → BitVec 64) (ps : PState)
    (hk : ∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → g i = s0.regs.regs i)
    (h0 : (g 0#5).truncate 32 = 0#32 ↔ Eq) :
    Reach cpu (P pl ex) (mkS s0 (g 30#5) g s0.sp ps s0.mem s0.vregs.regs) (Done s0 Eq) := by
  refine Reach.done ⟨g, ps, ?_, hk, h0⟩
  rw [hk 30#5 (by decide)]

/-- The end of the loop and of the empty case: `neg w0, w3; lsr w0, w0, #31; ret`. -/
theorem tail (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (r : BitVec 5 → BitVec 64) (ps : PState) (a : BitVec 8)
    (h3 : r 3#5 = a.zeroExtend 64)
    (hk : ∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r i = s0.regs.regs i)
    (Eq : Prop) (ha : a = 0#8 ↔ Eq) :
    Reach cpu (P pl ex) (St pl s0 22 r ps) (Done s0 Eq) := by
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_neg32 0#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide) (ex_ubfm32 0#5 (by decide)) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide) ex_ret ?_
  have e30 : ∀ x y : BitVec 64, upd (upd r 0#5 x) 0#5 y 30#5 = s0.regs.regs 30#5 := by
    intro x y
    simp [upd]; exact hk 30#5 (by decide)
  rw [e30]
  refine Reach.done ⟨_, ps, rfl, ?_, ?_⟩
  · intro i hi
    have : i ≠ 0#5 := by rintro rfl; simp at hi
    simp [upd, this]; exact hk i hi
  · simp only [upd_same, h3, ← ha]
    rw [← w0_byte a]
    have e : ∀ w : BitVec 32, ((w.zeroExtend 64).truncate 32) = w := by
      intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi] <;> omega
    simp only [e]

/-- One pass of the byte loop up to its branch. -/
theorem body (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (r : BitVec 5 → BitVec 64) (ps : PState) (a b c : BitVec 8)
    (rb : s0.mem.canRead (r 0#5) 1 = true) (rc : s0.mem.canRead (r 1#5) 1 = true)
    (vb : s0.mem.read8 (r 0#5) = b) (vc : s0.mem.read8 (r 1#5) = c)
    (h3 : r 3#5 = a.zeroExtend 64) :
    Reach cpu (P pl ex) (St pl s0 16 r ps) (fun s => ∃ r' ps', s = St pl s0 21 r' ps' ∧
      r' 0#5 = r 0#5 + 1#64 ∧ r' 1#5 = r 1#5 + 1#64 ∧ r' 2#5 = r 2#5 - 1#64 ∧
      r' 3#5 = (a ||| (b ^^^ c)).zeroExtend 64 ∧
      (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r' i = r i) ∧
      ps'.z = decide (r 2#5 = 1#64)) := by
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_ldrb_post 4#5 0#5 (by decide) (by decide) (by decide) 1#64 rb) ?_
  rw [A4]
  have rc' : s0.mem.canRead
      ((upd (upd r 0#5 (r 0#5 + 1#64)) 4#5 ((s0.mem.read8 (r 0#5)).zeroExtend 64)) 1#5) 1 = true := by
    simpa [upd] using rc
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_ldrb_post 5#5 1#5 (by decide) (by decide) (by decide) 1#64 rc') ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_eor_shift32 4#5 4#5 5#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_orr_shift32 3#5 3#5 4#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_subs_imm 2#5 2#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  refine Reach.done ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, vb, vc, h3]
    exact or_xor_byte a b c
  · intro i hi
    have : ∀ k : BitVec 5, k.toNat < 6 → i ≠ k := by
      rintro k hk rfl; omega
    simp [upd, this 0#5 (by decide), this 1#5 (by decide), this 2#5 (by decide),
      this 3#5 (by decide), this 4#5 (by decide), this 5#5 (by decide)]
  · have hz := cmp64_z (r 2#5) ((0x001#12).zeroExtend 64)
    simpa [upd] using hz

/-- The byte loop, from `i` bytes done with `k + 1` left; `a` is the OR of the differences. -/
theorem loop (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (p q : BitVec 64) (bs cs : List (BitVec 8))
    (hl : cs.length = bs.length) (hn : bs.length < 2 ^ 64)
    (hb : Readable s0.mem p bs) (hc : Readable s0.mem q cs) :
    ∀ (k i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (a : BitVec 8),
      i + (k + 1) = bs.length →
      r 0#5 = p + BitVec.ofNat 64 i → r 1#5 = q + BitVec.ofNat 64 i →
      r 2#5 = BitVec.ofNat 64 (k + 1) → r 3#5 = a.zeroExtend 64 →
      (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r i = s0.regs.regs i) →
      (a = 0#8 ↔ bs.take i = cs.take i) →
      Reach cpu (P pl ex) (St pl s0 16 r ps) (Done s0 (bs = cs)) := by
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro i r ps a hik h0 h1 h2 h3 hsv ha
    have hib : i < bs.length := by omega
    have hic : i < cs.length := by omega
    have rb : s0.mem.canRead (r 0#5) 1 = true := by
      rw [h0]; exact canRead_slice hb i 1 (by omega)
    have rc : s0.mem.canRead (r 1#5) 1 = true := by
      rw [h1]; exact canRead_slice hc i 1 (by omega)
    have vb : s0.mem.read8 (r 0#5) = bs[i] := by rw [h0]; exact read8_of hb i hib
    have vc : s0.mem.read8 (r 1#5) = cs[i] := by rw [h1]; exact read8_of hc i hic
    have hacc : a ||| (bs[i] ^^^ cs[i]) = 0#8 ↔ bs.take (i + 1) = cs.take (i + 1) := by
      rw [take_step bs cs i hib hic, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, ha]
    refine Reach.trans (body hE hrun hC r ps a bs[i] cs[i] rb rc vb vc h3) ?_
    rintro _ ⟨r', ps', rfl, e0, e1, e2, e3, ek, ez⟩
    refine go hE hrun hC (by omega) _ (by decide) (ex_bcond .NE 0xffffffffffffffec#64) ?_
    have hcond : ConditionHolds .NE ps' ↔ r 2#5 ≠ 1#64 := by
      simp [ConditionHolds, ez]
  · -- last pass
    have h21 : r 2#5 = 1#64 := by rw [h2]
    rw [if_neg (fun h => (hcond.1 h) h21), A4]
    refine tail hE hrun hC r' ps' (a ||| (bs[i] ^^^ cs[i])) e3
      (fun j hj => (ek j hj).trans (hsv j hj)) _ ?_
    rw [hacc, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  · have h21 : r 2#5 ≠ 1#64 := by
      rw [h2]; intro h
      have := congrArg BitVec.toNat h
      simp at this
      omega
    rw [if_pos (hcond.2 h21), br 21 16 _ (by decide)]
    refine ih (i + 1) r' ps' _ (by omega) ?_ ?_ ?_ e3
      (fun j hj => (ek j hj).trans (hsv j hj)) hacc
    · rw [e0, h0, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [e1, h1, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [e2, h2, show k + 1 + 1 = (k + 1) + 1 from rfl, BitVec.ofNat_add (k + 1) 1,
        BitVec.add_sub_cancel]

/-- All lengths. `bs`, `cs` readable at `x0`, `x1`; `x2` their length. -/
theorem all (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (hpc : s0.pc = A pl 0) (bs cs : List (BitVec 8))
    (hl : cs.length = bs.length) (hn : bs.length < 2 ^ 64)
    (h2 : s0.regs.regs 2#5 = BitVec.ofNat 64 bs.length)
    (hb : Readable s0.mem (s0.regs.regs 0#5) bs) (hc : Readable s0.mem (s0.regs.regs 1#5) cs) :
    Reach cpu (P pl ex) s0 (Done s0 (bs = cs)) := by
  have e0 : s0 = St pl s0 0 s0.regs.regs s0.pstate := by
    unfold St
    rw [← hpc]; exact (mkS_self s0).symm
  suffices Reach cpu (P pl ex) (St pl s0 0 s0.regs.regs s0.pstate) (Done s0 (bs = cs)) by
    rwa [← e0] at this
  generalize hr : s0.regs.regs = r
  have hk : ∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r i = s0.regs.regs i := by
    intro i _; rw [hr]
  rw [hr] at h2 hb hc
  refine go hE hrun hC (by omega) _ (by decide) (ex_hint 0x22#7) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_eor_shift32 3#5 3#5 3#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  simp only [BitVec.xor_self]
  generalize hr1 : upd r 3#5 ((0#32).zeroExtend 64) = r1
  have a2 : r1 2#5 = BitVec.ofNat 64 bs.length := by rw [← hr1, ← h2]; simp [upd]
  have a0 : r1 0#5 = r 0#5 := by rw [← hr1]; simp [upd]
  have a1 : r1 1#5 = r 1#5 := by rw [← hr1]; simp [upd]
  have a3 : r1 3#5 = (0#8).zeroExtend 64 := by rw [← hr1]; simp [upd]
  have ak : ∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r1 i = s0.regs.regs i := by
    intro i hi
    have : i ≠ 3#5 := by rintro rfl; simp at hi
    rw [← hr1, ← hk i hi]; simp [upd, this]
  refine go hE hrun hC (by omega) _ (by decide) (ex_cbz 2#5 (by decide) 0x50#64) ?_
  have hzero : r1 2#5 = 0#64 ↔ bs.length = 0 := by
    rw [a2]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp at this
      omega
    · intro h; rw [h]
  by_cases h0 : bs.length = 0
  · rw [if_pos (hzero.2 h0), br 2 22 _ (by decide)]
    refine tail hE hrun hC r1 _ 0#8 a3 ak _ ?_
    have b0 : bs = [] := List.length_eq_zero_iff.mp h0
    have c0 : cs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [b0, c0]
  rw [if_neg (fun h => h0 (hzero.1 h)), A4]
  refine go hE hrun hC (by omega) _ (by decide) (ex_cmp_imm 2#5 (by decide) 0x010#12) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide) (ex_bcond .NE 0x30#64) ?_
  have h16 : ConditionHolds .NE
      (AddWithCarry64 (r1 2#5) (~~~((0x010#12).zeroExtend 64)) true).2 ↔ bs.length ≠ 16 := by
    have : r1 2#5 = ((0x010#12).zeroExtend 64) ↔ bs.length = 16 := by
      rw [a2]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp at this
        omega
      · intro h; rw [h]; rfl
    simp only [ConditionHolds, cmp64_z]
    simpa using not_congr this
  by_cases h : bs.length = 16
  swap
  · rw [if_pos (h16.2 h), br 4 16 _ (by decide)]
    refine loop hE hrun hC (r 0#5) (r 1#5) bs cs hl hn hb hc (bs.length - 1) 0 r1 _ 0#8
      (by omega) ?_ ?_ ?_ a3 ak (by simp)
    · rw [a0]; simp
    · rw [a1]; simp
    · rw [a2, show bs.length - 1 + 1 = bs.length by omega]
  rw [if_neg (fun h' => (h16.1 h') h), A4]
  have c1 : s0.mem.canRead (r1 0#5 + 0#64) 8 = true := by
    rw [a0]; exact canRead_slice hb 0 8 (by omega)
  have c2 : s0.mem.canRead (r1 0#5 + 0#64 + 8#64) 8 = true := by
    rw [a0, BitVec.add_zero]; exact canRead_slice hb 8 8 (by omega)
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_ldp64_gpr 8#5 9#5 0#5 (by decide) (by decide) (by decide) 0#64 c1 c2) ?_
  rw [A4]
  generalize hr2 : upd (upd r1 8#5 (s0.mem.read64 (r1 0#5 + 0#64))) 9#5
    (s0.mem.read64 (r1 0#5 + 0#64 + 8#64)) = r2
  have b1' : r2 1#5 = r 1#5 := by rw [← hr2, ← a1]; simp [upd]
  have d1 : s0.mem.canRead (r2 1#5 + 0#64) 8 = true := by
    rw [b1']; exact canRead_slice hc 0 8 (by omega)
  have d2 : s0.mem.canRead (r2 1#5 + 0#64 + 8#64) 8 = true := by
    rw [b1', BitVec.add_zero]; exact canRead_slice hc 8 8 (by omega)
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_ldp64_gpr 10#5 11#5 1#5 (by decide) (by decide) (by decide) 0#64 d1 d2) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_eor_shift64 8#5 8#5 10#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_eor_shift64 9#5 9#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_orr_shift 8#5 8#5 9#5 (by decide) (by decide) (by decide) .LSL 0) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide) (ex_movz64 0#5 (by decide) 1#16) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide) (ex_cmp_imm 8#5 (by decide) 0x000#12) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide)
    (ex_csel_xzr .EQ 0#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hE hrun hC (by omega) _ (by decide) ex_ret ?_
  -- the value left in `x8`
  have hx : ((s0.mem.read64 (r 0#5) ^^^ s0.mem.read64 (r 1#5)) |||
      (s0.mem.read64 (r 0#5 + 8#64) ^^^ s0.mem.read64 (r 1#5 + 8#64)) = 0#64) ↔ bs = cs := by
    rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff,
      read64_eq_iff, read64_eq_iff]
    constructor
    · rintro ⟨u, w⟩
      refine List.ext_getElem hl.symm (fun i hi hi' => ?_)
      rw [← read8_of hb i hi, ← read8_of hc i hi']
      by_cases h8 : i < 8
      · exact u i h8
      · have := w (i - 8) (by omega)
        rw [add_add_ofNat' , add_add_ofNat', show 8 + (i - 8) = i by omega] at this
        exact this
    · intro e
      have key : ∀ i < 16, s0.mem.read8 (r 0#5 + BitVec.ofNat 64 i) =
          s0.mem.read8 (r 1#5 + BitVec.ofNat 64 i) := by
        intro i hi
        rw [read8_of hb i (by omega), read8_of hc i (by omega)]
        simp only [e]
      refine ⟨fun i hi => key i (by omega), fun i hi => ?_⟩
      rw [add_add_ofNat', add_add_ofNat']
      exact key (8 + i) (by omega)
  have e30 : ∀ (g : BitVec 5 → BitVec 64), (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) →
      g i = s0.regs.regs i) → g 30#5 = s0.regs.regs 30#5 := fun g hg => hg _ (by decide)
  refine done_of _ _ ?_ ?_
  · intro i hi
    have : ∀ k : BitVec 5, k.toNat < 12 → i ≠ k := by
      rintro k hk' rfl; omega
    simp only [upd, this 0#5 (by decide), this 8#5 (by decide), this 9#5 (by decide),
      this 10#5 (by decide), this 11#5 (by decide), if_false, ← hr2]
    exact ak i hi
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ← hr2, a0, a1, BitVec.add_zero,
      ConditionHolds, cmp64_z, shift64]
    rw [← hx]
    simp
    split_ifs with h' <;> simp [h']

end run

/-! ## The contracts -/

open VerifiedLibraries.Musl

/-- The comparison contract with the assertions `P0`, `P1` on the two strings. -/
def bcmpSpec (P0 P1 : BitVec 64 → List (BitVec 8) → SepProp) :
    Spec (BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8)) :=
  cExtern
    (fun (p, q, bs, cs) s =>
      s.readReg64 .x0 = p ∧ s.readReg64 .x1 = q ∧
      s.readReg64 .x2 = BitVec.ofNat 64 bs.length ∧ cs.length = bs.length)
    (fun (p, q, bs, cs) => P0 p bs ∗ P1 q cs)
    (fun (p, q, bs, cs) sf =>
      ⌜(sf.readReg32 .x0 = 0#32 ↔ bs = cs)⌝ ∗ P0 p bs ∗ P1 q cs)

theorem readable_of_pred (P : BitVec 64 → List (BitVec 8) → SepProp)
    (hP : ∀ a bs h, (P a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.rw bs[i]) ∨
      h.phys (a + BitVec.ofNat 64 i) = some (.ro bs[i]))
    {s0 : State} {H : Heap} (hM : H.Matches s0.mem) (a : BitVec 64) (l : List (BitVec 8)) (h : Heap)
    (hh : (P a l).holds h) (hs : Sub h H) : Readable s0.mem a l := by
  intro i hi
  rcases hP a l h hh i hi with c | c
  · have := hM.1 _ _ (hs _ _ c)
    simp only at this
    exact ⟨this.1, by rw [this.2.1]; rfl, this.2.2⟩
  · have := hM.1 _ _ (hs _ _ c)
    simp only at this
    exact this

theorem ok (P0 P1 : BitVec 64 → List (BitVec 8) → SepProp)
    (hP0 : ∀ a bs h, (P0 a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.rw bs[i]) ∨
      h.phys (a + BitVec.ofNat 64 i) = some (.ro bs[i]))
    (hP1 : ∀ a bs h, (P1 a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.rw bs[i]) ∨
      h.phys (a + BitVec.ofNat 64 i) = some (.ro bs[i]))
    {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (p q : BitVec 64) (bs cs : List (BitVec 8)) (R : SepProp) {s0 : State}
    (hpc : s0.pc = A pl 0) (hrun : s0.status = .Running) (hC : (P pl ex).CodeLoaded s0.mem)
    (hE : EnvOk pl ex)
    (hpre : s0.mem ⊨ (bcmpSpec P0 P1).pre (p, q, bs, cs) s0 ∗ R) :
    Reach cpu (P pl ex) s0 (fun sf => Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
      (sf.mem ⊨ (bcmpSpec P0 P1).post (p, q, bs, cs) s0 sf ∗ R)) := by
  obtain ⟨H, hH, hM⟩ := hpre
  obtain ⟨H1, hR, d1, rfl, ⟨hP0', H2, -, rfl, ⟨rfl, hx0, hx1, hx2, hlen⟩,
    ⟨hPre, hS, d2, rfl, ⟨hp, hq, d3, rfl, hpH, hqH⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have sub_p : Sub hp (((hp.union hq).union hS).union hR) :=
    Sub.left _ (Sub.left _ (Sub.left _ (Sub.refl _)))
  have sub_q : Sub hq (((hp.union hq).union hS).union hR) :=
    Sub.left _ (Sub.left _ (Sub.right d3 (Sub.refl _)))
  have rb := readable_of_pred P0 hP0 hM p bs hp hpH sub_p
  have rc := readable_of_pred P1 hP1 hM q cs hq hqH sub_q
  have hn : bs.length < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun hle => ?_
    have hs := stack_phys s0.sp mS
    rw [← hS_eq] at hs
    generalize s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack = x at hs
    have hx : p + BitVec.ofNat 64 (x - p).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
      exact BitVec.sub_add_cancel x p
    have c := hP0 p bs hp hpH (x - p).toNat (Nat.lt_of_lt_of_le (BitVec.isLt _) hle)
    rw [hx] at c
    have e : ∃ b, (hp.union hq).phys x = some (.rw b) ∨ (hp.union hq).phys x = some (.ro b) := by
      rcases c with c | c
      · exact ⟨_, Or.inl (union_phys_left c)⟩
      · exact ⟨_, Or.inr (union_phys_left c)⟩
    obtain ⟨b, e⟩ := e
    rcases d2.1 x with n | n | ⟨b', n1, n2⟩
    · rcases e with e | e <;> rw [n] at e <;> cases e
    · rw [n] at hs; cases hs
    · rw [n2] at hs; cases hs
  have rd : ∀ i : BitVec 5, i ≠ 31#5 → s0.readReg64 (.gpr i) = s0.regs.regs i :=
    fun i hi => readGpr_eq s0 i hi
  have e0 : s0.regs.regs 0#5 = p := by rw [← rd 0#5 (by decide)]; exact hx0
  have e1 : s0.regs.regs 1#5 = q := by rw [← rd 1#5 (by decide)]; exact hx1
  have e2 : s0.regs.regs 2#5 = BitVec.ofNat 64 bs.length := by
    rw [← rd 2#5 (by decide)]; exact hx2
  rw [← e0] at rb
  rw [← e1] at rc
  obtain ⟨sf, hst, r, ps, rfl, hk, h0⟩ :=
    all (cpu := cpu) hE hrun hC hpc bs cs hlen hn e2 rb rc
  have h30 : s0.readReg64 .lr = s0.regs.regs 30#5 := rd 30#5 (by decide)
  refine ⟨_, hst, ⟨h30.symm, rfl, hrun⟩, ⟨rfl, ?_⟩, ?_⟩
  · have k : ∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → i ≠ 31#5 →
        (mkS s0 (s0.regs.regs 30#5) r s0.sp ps s0.mem s0.vregs.regs).readReg64 (.gpr i) =
          s0.readReg64 (.gpr i) := by
      intro i hi h31
      rw [mkS_readGpr, if_neg h31, rd i h31, hk i hi]
    exact ⟨k 19#5 (by decide) (by decide), k 20#5 (by decide) (by decide),
      k 21#5 (by decide) (by decide), k 22#5 (by decide) (by decide),
      k 23#5 (by decide) (by decide), k 24#5 (by decide) (by decide),
      k 25#5 (by decide) (by decide), k 26#5 (by decide) (by decide),
      k 27#5 (by decide) (by decide), k 28#5 (by decide) (by decide),
      k 29#5 (by decide) (by decide), rfl⟩
  have hres : ((mkS s0 (s0.regs.regs 30#5) r s0.sp ps s0.mem s0.vregs.regs).readReg32 .x0 =
      0#32 ↔ bs = cs) := by
    show ((mkS s0 (s0.regs.regs 30#5) r s0.sp ps s0.mem s0.vregs.regs).readReg64
      (.gpr 0#5)).truncate 32 = 0#32 ↔ bs = cs
    rw [mkS_readGpr, if_neg (by decide)]
    exact h0
  exact ⟨((hp.union hq).union hS).union hR,
    ⟨(hp.union hq).union hS, hR, d1, rfl,
      ⟨hp.union hq, hS, d2, rfl,
        ⟨Heap.empty, hp.union hq, empty_disjoint _, rfl, ⟨rfl, hres⟩,
          ⟨hp, hq, d3, rfl, hpH, hqH⟩⟩, ⟨mS, hSh⟩⟩, hRh⟩, hM⟩

theorem lookup_memcmp : lookup "CRYPTO_memcmp" opensslDebianAesGcmAllText.symbols = some F := by
  unfold opensslDebianAesGcmAllText F; decide +kernel

theorem bytesIn_phys (ro : Bool) : ∀ a bs h, (AesGcmDebian.bytesIn ro a bs).holds h →
    ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.rw bs[i]) ∨
      h.phys (a + BitVec.ofNat 64 i) = some (.ro bs[i]) := by
  intro a bs h hh i hi
  cases ro
  · exact Or.inl (pts_phys bs a h hh i hi)
  · exact Or.inr (pts_phys_ro bs a h hh i hi)

theorem memcmp_ok (roA roB : Bool) :
    AesGcmDebianAll.publicOk "CRYPTO_memcmp" (fun _ _ => bcmpSpecRO roA roB) := by
  refine AesGcmAllFw.publicOk_of F (by unfold opensslDebianAesGcmAllLib; decide +kernel)
    lookup_memcmp (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE x R s0 hpc hrun hpre hal hCL => ?_
  obtain ⟨p, q, bs, cs⟩ := x
  have hpc' : s0.pc = A pl 0 := by rw [hpc]; simp [A]
  have hpre' : s0.mem ⊨ (bcmpSpec (AesGcmDebian.bytesIn roA) (AesGcmDebian.bytesIn roB)).pre
      (p, q, bs, cs) s0 ∗ (roData pl ∗ R) :=
    Satisfies.of_eq hpre (by simp only [bcmpSpecRO, bcmpSpec, sepConj_assoc])
  have := ok (AesGcmDebian.bytesIn roA) (AesGcmDebian.bytesIn roB) (bytesIn_phys roA) (bytesIn_phys roB)
    (cpu := cpu) p q bs cs (roData pl ∗ R) hpc' hrun hCL hE hpre'
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := this
  exact ⟨sf, hst, hr, hcc, Satisfies.of_eq hpost (by simp only [bcmpSpecRO, bcmpSpec, sepConj_assoc])⟩

end AesGcmDebianAll.Memcmp

alias AesGcmDebianAll.publicOk_CRYPTO_memcmp_dev := AesGcmDebianAll.Memcmp.memcmp_ok

end
end

section
open AesGcmDebianAll

theorem solution :
    ∀ roA roB : Bool, publicOk "CRYPTO_memcmp" (fun _ _ => bcmpSpecRO roA roB) := by
  apply AesGcmDebianAll.publicOk_CRYPTO_memcmp_dev <;> assumption

end
