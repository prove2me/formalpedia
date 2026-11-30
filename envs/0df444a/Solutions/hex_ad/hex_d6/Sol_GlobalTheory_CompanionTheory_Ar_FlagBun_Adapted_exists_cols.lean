-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:46.027393+00:00
-- url     : https://prove2.me/submissions/b03fba5c-31d5-4dd5-bf31-c8fc824090da

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral
import Theorems.hex_74.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_linearIndependent_of_red
import Theorems.hex_c9.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_red_indep
import Theorems.hex_9e.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_exists_notMem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
open IsLocalRing
variable {K : Type} [Field K] (R : Subring K) [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
theorem _root_.solution {r : ℕ} (g : Fin r → Fin r → K)
    (H : ∀ k : Fin r, ∃ D Ee : Fin ((k : ℕ) + 1) → Fin r → K, (∀ l i, D l i ∈ R) ∧ (∀ l i, Ee l i ∈ R) ∧
      (∀ l l', ∑ i, Ee l i * D l' i = if l = l' then 1 else 0) ∧ ∀ l, D l ∈ flagStep K g ((k : ℕ) + 1))
    (k : ℕ) (hk : k ≤ r) :
    ∃ p : Fin r → Fin r → R,
      LinearIndepOn (ResidueField R) (fun a i => residue R (p a i)) {a : Fin r | (a : ℕ) < k} ∧
      ∀ i ≤ k, flagStep K (fun a j => (p a j : K)) i = flagStep K g i := by
  induction k with
  | zero =>
    have e : {a : Fin r | (a : ℕ) < 0} = ∅ := by
      ext a
      simp
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · rw [e]
      exact linearIndepOn_empty _ _
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      show Submodule.span K (_ '' {a : Fin r | (a : ℕ) < 0}) = Submodule.span K (g '' {a : Fin r | (a : ℕ) < 0})
      rw [e, Set.image_empty, Set.image_empty]
  | succ k ih =>
    have hkr : k < r := hk
    have hk1 : k + 1 ≤ r := hk
    obtain ⟨p, hind, hfl⟩ := ih hkr.le
    obtain ⟨D, Ee, hD, hE, hDE, hspan⟩ := H ⟨k, hkr⟩
    let D' : Fin (k + 1) → Fin r → R := fun l i => ⟨D l i, hD l i⟩
    let E' : Fin (k + 1) → Fin r → R := fun l i => ⟨Ee l i, hE l i⟩
    have hDE' : ∀ l l', ∑ i, E' l i * D' l' i = if l = l' then 1 else 0 := by
      intro l l'
      apply Subtype.ext
      have hll := hDE l l'
      calc ((∑ i, E' l i * D' l' i : R) : K) = ∑ i, Ee l i * D l' i := by simp [E', D']
        _ = _ := by
          rw [hll]
          split_ifs <;> simp
    have hred : LinearIndependent (ResidueField R) (fun l i => residue R (D' l i)) :=
      red_indep R D' E' hDE'
    obtain ⟨l, hl⟩ := exists_notMem_span (fun a i => residue R (p a i)) (fun l i => residue R (D' l i)) hred
    let kk : Fin r := ⟨k, hkr⟩
    let p' : Fin r → Fin r → R := Function.update p kk (D' l)
    have hold : ∀ a : Fin r, (a : ℕ) < k → p' a = p a := by
      intro a ha
      apply Function.update_of_ne
      intro hak
      rw [hak] at ha
      exact lt_irrefl k ha
    have hnew : p' kk = D' l := Function.update_self kk (D' l) p
    have heq : Set.EqOn (fun a i => residue R (p' a i)) (fun a i => residue R (p a i))
        {a : Fin r | (a : ℕ) < k} := by
      intro a ha
      simp only [hold a ha]
    have hset : {a : Fin r | (a : ℕ) < k + 1} = insert kk {a : Fin r | (a : ℕ) < k} := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, kk, Fin.ext_iff]
      omega
    have hon : LinearIndepOn (ResidueField R) (fun a i => residue R (p' a i)) {a : Fin r | (a : ℕ) < k + 1} := by
      rw [hset]
      apply LinearIndepOn.insert
      · exact hind.congr heq.symm
      · rw [heq.image_eq]
        show (fun i => residue R (p' kk i)) ∉ _
        rw [hnew]
        exact hl
    refine ⟨p', hon, ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hi' | rfl
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hi'
      rw [← hfl i hik]
      show Submodule.span K ((fun a j => (p' a j : K)) '' {a : Fin r | (a : ℕ) < i}) =
        Submodule.span K ((fun a j => (p a j : K)) '' {a : Fin r | (a : ℕ) < i})
      congr 1
      apply Set.EqOn.image_eq
      intro a ha
      have ha' : (a : ℕ) < k := lt_of_lt_of_le ha hik
      simp only [hold a ha']
    · have hsub : {x : Fin r | (x : ℕ) < k} ⊆ {x : Fin r | (x : ℕ) < k + 1} :=
        fun x hx => Nat.lt_succ_of_lt hx
      have hle : flagStep K (fun a j => (p' a j : K)) (k + 1) ≤ flagStep K g (k + 1) := by
        show Submodule.span K ((fun a j => (p' a j : K)) '' {a : Fin r | (a : ℕ) < k + 1}) ≤ _
        apply Submodule.span_le.mpr
        rintro _ ⟨a, ha, rfl⟩
        have ha' : (a : ℕ) < k + 1 := ha
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha') with hak | hak
        · have h1 : (fun j => (p' a j : K)) ∈ flagStep K (fun a j => (p a j : K)) k := by
            rw [hold a hak]
            exact Submodule.subset_span ⟨a, hak, rfl⟩
          rw [hfl k le_rfl] at h1
          have himg : g '' {x : Fin r | (x : ℕ) < k} ⊆ g '' {x : Fin r | (x : ℕ) < k + 1} :=
            by
              rintro _ ⟨x, hx, rfl⟩
              exact ⟨x, hsub hx, rfl⟩
          exact Submodule.span_mono himg h1
        · have hakk : a = kk := Fin.ext hak
          have hD := hspan l
          show (fun j => (p' a j : K)) ∈ flagStep K g (k + 1)
          rw [hakk, hnew]
          exact hD
      have hrg : g '' {a : Fin r | (a : ℕ) < k + 1} =
          Set.range (fun j : Fin (k + 1) => g ⟨j, lt_of_lt_of_le j.2 hk1⟩) := by
        ext x
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨a, ha⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨_, j.2, rfl⟩
      have hg_le : Module.finrank K (flagStep K g (k + 1)) ≤ k + 1 := by
        have hc := finrank_range_le_card (R := K) (fun j : Fin (k + 1) => g ⟨j, lt_of_lt_of_le j.2 hk1⟩)
        rw [Fintype.card_fin] at hc
        show Module.finrank K (Submodule.span K (g '' {a : Fin r | (a : ℕ) < k + 1})) ≤ k + 1
        rw [hrg]
        exact hc
      have hrp : (fun a j => (p' a j : K)) '' {a : Fin r | (a : ℕ) < k + 1} =
          Set.range (fun j : Fin (k + 1) => fun i => (p' ⟨j, lt_of_lt_of_le j.2 hk1⟩ i : K)) := by
        ext x
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨a, ha⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨_, j.2, rfl⟩
      have hindK : LinearIndependent K
          (fun j : Fin (k + 1) => fun i => (p' ⟨j, lt_of_lt_of_le j.2 hk1⟩ i : K)) := by
        apply linearIndependent_of_red R (fun j : Fin (k + 1) => p' ⟨j, lt_of_lt_of_le j.2 hk1⟩)
        have hsubt := hon.linearIndependent
        refine hsubt.comp (fun j : Fin (k + 1) =>
          (⟨⟨j, lt_of_lt_of_le j.2 hk1⟩, j.2⟩ : {a : Fin r | (a : ℕ) < k + 1})) ?_
        intro x y hxy
        exact Fin.ext (congrArg (fun z : {a : Fin r | (a : ℕ) < k + 1} => ((z : Fin r) : ℕ)) hxy)
      have hp_eq : Module.finrank K (flagStep K (fun a j => (p' a j : K)) (k + 1)) = k + 1 := by
        show Module.finrank K (Submodule.span K ((fun a j => (p' a j : K)) '' {a : Fin r | (a : ℕ) < k + 1})) = k + 1
        rw [hrp, finrank_span_eq_card hindK, Fintype.card_fin]
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [hp_eq]
      exact hg_le
end GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
