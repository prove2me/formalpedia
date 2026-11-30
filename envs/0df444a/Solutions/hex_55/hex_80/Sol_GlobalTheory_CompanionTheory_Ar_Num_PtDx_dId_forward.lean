-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtDx.dId_forward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:06:55.965458+00:00
-- url     : https://prove2.me/submissions/bbda1884-0453-4c89-b24d-4eda06a2fe92

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
import Theorems.hex_1d.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_flagSub_iff
import Theorems.hex_db.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_stdLat
import Theorems.hex_d8.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_pInt
import Theorems.hex_d0.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_dId
import Theorems.hex_a4.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_pInt_le_RC
import Theorems.hex_ea.hex_27.Thm_UpperTheory_Reformulated_B_Qi34_mem_flagSub_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtDx
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
  {F : Type} [Field F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}
variable [DecidableEq F]
namespace GlobalTheory.CompanionTheory.Ar.Num.PtDx
theorem _root_.solution (D : LieLatticeData C F n Sg r s) (M : Submodule RC ((Fin n → F) → C))
    (hM : M.toAddSubgroup = D.M) (hint : D.M ≤ stdLat RC _) (p : ℕ) (ψ : MulChar F RC)
    (hψ : IsFund p ψ) (χ : F → C) (hχ : ∀ a, χ a = ((ψ a : RC) : C)) (i : Fin n) (c : C)
    (hc : c ∈ D.dId RC p χ i) :
    ∃ c' ∈ idealD p M (flagSub (Pi.basisFun F (Fin n)) (i : ℕ)) (Pi.basisFun F (Fin n) i) ψ,
      (c' : C) = c := by
  obtain ⟨l, ⟨m, hm, hd⟩, h0, rfl⟩ := (mem_dId RC D p χ i c).1 hc
  have hχ0 : χ 0 = 0 := by simp [hχ, MulChar.map_zero]
  have hχ1 : χ 1 = 1 := by simp [hχ]
  have hχm : ∀ a b, χ (a * b) = χ a * χ b := fun a b => by simp [hχ]
  have hχadd : ∀ a b, χ (a + b) - χ a - χ b ∈ pInt (C := C) RC p := by
    intro a b
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (hψ a b)
    refine (mem_pInt RC p _).2 ⟨t, ?_⟩
    have := congrArg (fun y : RC => (y : C)) ht
    simp only [hχ]
    simpa using this.symm
  have hmM : m ∈ M := by
    have : m ∈ M.toAddSubgroup := hM ▸ hm
    exact this
  set S : (Fin n → F) → C := fun x => ∑ j, l j * χ (x j) with hS
  have hSe : ∀ j, S (Pi.basisFun F (Fin n) j) = l j := by
    intro j
    simp only [hS, Pi.basisFun_apply]
    rw [Finset.sum_eq_single j]
    · simp [hχ1]
    · intro b _ hb
      simp [Pi.single_apply, hb, hχ0]
    · simp
  have hl : ∀ j, l j ∈ RC := by
    intro j
    have h1 := pInt_le_RC RC p (hd (Pi.basisFun F (Fin n) j))
    have h2 := (mem_stdLat RC m).1 (hint hm) (Pi.basisFun F (Fin n) j)
    have h3 := RC.add_mem h1 h2
    rw [sub_add_cancel] at h3
    have h4 : S (Pi.basisFun F (Fin n) j) ∈ RC := h3
    rwa [hSe] at h4
  have hSadd : ∀ x y, S (x + y) - S x - S y ∈ pInt (C := C) RC p := by
    intro x y
    have e : S (x + y) - S x - S y =
        ∑ j, (⟨l j, hl j⟩ : RC) • (χ (x j + y j) - χ (x j) - χ (y j)) := by
      simp only [hS, Pi.add_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Algebra.smul_def]
      change _ = l j * _
      ring
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hχadd _ _)
  have hSsmul : ∀ (a : F) x, S (a • x) = χ a * S x := by
    intro a x
    simp only [hS, Pi.smul_apply, smul_eq_mul, hχm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hSK : ∀ k ∈ flagSub (Pi.basisFun F (Fin n)) (i : ℕ), S k = 0 := by
    intro k hk
    have hk' := (mem_flagSub_iff _ k).1 hk
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) < (i : ℕ)
    · simp [h0 j hj]
    · simp [hk' j (not_lt.mp hj), hχ0]
  have hneg : ∀ x, m x - S x ∈ pInt (C := C) RC p := fun x => by
    have := Submodule.neg_mem _ (hd x)
    simpa using this
  refine ⟨⟨l i, hl i⟩, ⟨m, ⟨hmM, fun x y => ?_⟩, fun a x => ?_, fun k hk => ?_, ?_⟩, rfl⟩
  · have h := Submodule.add_mem _
      (Submodule.sub_mem _ (hneg (x + y)) (Submodule.add_mem _ (hneg x) (hneg y))) (hSadd x y)
    show m (x + y) - m x - m y ∈ pInt (C := C) RC p
    convert h using 1
    ring
  · have h := Submodule.sub_mem _ (hneg (a • x)) (Submodule.smul_mem _ (ψ a) (hneg x))
    convert h using 1
    have e : algebraMap RC C (ψ a) = χ a := (hχ a).symm
    rw [hSsmul, Algebra.smul_def (ψ a) (m x - S x), e]
    ring
  · have := hneg k
    rwa [hSK k hk, sub_zero] at this
  · have := hneg (Pi.basisFun F (Fin n) i)
    rwa [hSe] at this
end GlobalTheory.CompanionTheory.Ar.Num.PtDx
