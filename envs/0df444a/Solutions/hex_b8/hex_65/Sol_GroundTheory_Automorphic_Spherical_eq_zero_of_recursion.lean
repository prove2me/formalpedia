-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.eq_zero_of_recursion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:07.567969+00:00
-- url     : https://prove2.me/submissions/e0996bee-8e15-4799-87f1-1e7b6038af56

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Theorems.hex_e1.hex_93.Thm_GroundTheory_Automorphic_Spherical_lamS_apply
import Theorems.hex_54.hex_1c.Thm_GroundTheory_Automorphic_Spherical_mem_initSeg
import Theorems.hex_22.hex_37.Thm_GroundTheory_Automorphic_Spherical_card_initSeg
import Theorems.hex_0e.hex_94.Thm_GroundTheory_Automorphic_Spherical_domLE_rearrangement
import Theorems.hex_43.hex_fe.Thm_GroundTheory_Automorphic_Spherical_defect_add
import Theorems.hex_ae.hex_47.Thm_GroundTheory_Automorphic_Spherical_defect_lamS_initSeg_pos
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_2b.hex_3b.Thm_GroundTheory_Automorphic_Spherical_defect_lt
import Theorems.hex_c2.hex_e2.Thm_GroundTheory_Automorphic_Spherical_defect_nonneg
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (κ : Finset (Fin n) → ℝ) (hκ : ∀ S, 0 < κ S) (E : ℕ → ℂ)
    (hE : E n ≠ 0) (f : (Fin n → ℤ) → ℂ)
    (hrec : ∀ l : Fin n → ℤ, Antitone l → ∀ r ≤ n,
      E r * f l = ∑ S ∈ Finset.univ.powersetCard r, (κ S : ℂ) * f (l + lamS S))
    (hsort : ∀ l : Fin n → ℤ, Antitone l → ∀ S : Finset (Fin n),
      f (l + lamS S) = 0 ∨ ∃ σ : Equiv.Perm (Fin n), Antitone ((l + lamS S) ∘ σ) ∧
        f (l + lamS S) = f ((l + lamS S) ∘ σ))
    (h0 : f 0 = 0) : ∀ l : Fin n → ℤ, Antitone l → f l = 0 := by

  have hconst : ∀ c : ℤ, f (fun _ => c) = 0 := by
    have hstep : ∀ c : ℤ, E n * f (fun _ => c) = (κ Finset.univ : ℂ) * f (fun _ => c + 1) := by
      intro c
      have := hrec (fun _ => c) (fun _ _ _ => le_rfl) n le_rfl
      have hp : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
        simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
      rw [this, hp, Finset.sum_singleton]
      congr 2
      funext i
      simp [lamS_apply]
    have hκu : (κ Finset.univ : ℂ) ≠ 0 := by exact_mod_cast (hκ _).ne'
    intro c
    induction c using Int.induction_on with
    | zero => exact h0
    | succ c ih =>
      have := hstep c
      rw [ih, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hκu
    | pred c ih =>
      have := hstep (-(c : ℤ) - 1)
      rw [show -(c : ℤ) - 1 + 1 = -c by ring, ih, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hE

  suffices key : ∀ d : ℕ, ∀ ν : Fin n → ℤ, Antitone ν → (defect ν).toNat = d → f ν = 0 from
    fun ν hν => key _ ν hν rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro ν hν hd
    by_cases hc : ∀ i j, ν i = ν j
    · rcases n.eq_zero_or_pos with hn | hn
      · subst hn
        rw [show ν = 0 from funext fun i => i.elim0]
        exact h0
      · have : ν = fun _ => ν ⟨0, hn⟩ := funext fun i => hc i _
        rw [this]
        exact hconst _
    push Not at hc
    have hn : 0 < n := by
      obtain ⟨i, -, -⟩ := hc
      exact Fin.pos i
    set i0 : Fin n := ⟨0, hn⟩
    have hex : ∃ k, ∃ hk : k < n, ν ⟨k, hk⟩ ≠ ν i0 := by
      obtain ⟨i, j, hij⟩ := hc
      by_cases hi : ν i = ν i0
      · exact ⟨j, j.2, fun h => hij (hi.trans h.symm)⟩
      · exact ⟨i, i.2, hi⟩
    classical
    obtain ⟨r, hrn, hr0, hbefore, hrν⟩ : ∃ r, ∃ hrn : r < n, 0 < r ∧
        (∀ i : Fin n, (i : ℕ) < r → ν i = ν i0) ∧ ν ⟨r, hrn⟩ ≠ ν i0 := by
      obtain ⟨hrn, hrν⟩ := Nat.find_spec hex
      refine ⟨Nat.find hex, hrn, ?_, fun i hi => ?_, hrν⟩
      · by_contra h
        apply hrν
        congr 1
        exact Fin.ext (by simp only [i0]; omega)
      · have := Nat.find_min hex hi
        push Not at this
        exact this i.2
    obtain ⟨T, hT⟩ : ∃ T, T = initSeg hrn.le := ⟨_, rfl⟩
    obtain ⟨l, hl_def⟩ : ∃ l, l = ν - lamS T := ⟨_, rfl⟩
    have hνl : ν = l + lamS T := by rw [hl_def]; abel
    have hνr : ν ⟨r, hrn⟩ < ν i0 := lt_of_le_of_ne (hν (Fin.le_def.2 (Nat.zero_le _))) hrν
    have hl : Antitone l := by
      intro i j hij
      have hij' := Fin.le_def.1 hij
      rw [hl_def]
      simp only [Pi.sub_apply, lamS_apply, hT, mem_initSeg]
      have := hν hij
      by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp only [hi, hj, if_true, if_false]
      · have := hbefore i hi
        have := hbefore j hj
        linarith
      · have hi' := hbefore i hi
        have hj' : ν j ≤ ν ⟨r, hrn⟩ := hν (Fin.le_def.2 (by simp only; omega))
        linarith
      · omega
      · linarith
    have hdef : defect ν = defect l + defect (lamS T) := by rw [hνl, defect_add]
    have hpos := defect_lamS_initSeg_pos hrn hr0
    rw [← hT] at hpos
    have hl0 : f l = 0 := by
      refine ih (defect l).toNat ?_ l hl rfl
      have := defect_nonneg hl
      omega
    have hterm : ∀ S ∈ Finset.univ.powersetCard r, f (l + lamS S) = 0 ∨ f (l + lamS S) = f ν := by
      intro S hS
      have hSr := (Finset.mem_powersetCard.1 hS).2
      rcases hsort l hl S with h | ⟨σ, hσ, hfσ⟩
      · exact Or.inl h
      · have hdom : DomLE ((l + lamS S) ∘ σ) ν := by
          rw [hνl, hT]
          exact domLE_rearrangement hl hrn.le hSr σ
        by_cases heq : (l + lamS S) ∘ σ = ν
        · exact Or.inr (hfσ.trans (by rw [heq]))
        · left
          rw [hfσ]
          have hlt := defect_lt hdom heq
          have hnn := defect_nonneg hσ
          exact ih _ (by omega) _ hσ rfl
    by_contra hfν
    have hsum := hrec l hl r hrn.le
    rw [hl0, mul_zero] at hsum
    have hsplit : ∑ S ∈ Finset.univ.powersetCard r, (κ S : ℂ) * f (l + lamS S) =
        (∑ S ∈ (Finset.univ.powersetCard r).filter (fun S => f (l + lamS S) = f ν), (κ S : ℂ)) *
          f ν := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S hS => ?_
      split_ifs with h
      · rw [h]
      · rw [(hterm S hS).resolve_right h, mul_zero]
    have hTmem : T ∈ (Finset.univ.powersetCard r).filter (fun S => f (l + lamS S) = f ν) := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by rw [hT, card_initSeg]⟩, by rw [← hνl]⟩
    have hκsum : (0 : ℝ) <
        ∑ S ∈ (Finset.univ.powersetCard r).filter (fun S => f (l + lamS S) = f ν), κ S :=
      Finset.sum_pos (fun S _ => hκ S) ⟨T, hTmem⟩
    rw [hsplit] at hsum
    have hne : (∑ S ∈ (Finset.univ.powersetCard r).filter (fun S => f (l + lamS S) = f ν),
        (κ S : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sum]
      exact_mod_cast hκsum.ne'
    exact hfν ((mul_eq_zero.1 hsum.symm).resolve_left hne)
end GroundTheory.Automorphic.Spherical
