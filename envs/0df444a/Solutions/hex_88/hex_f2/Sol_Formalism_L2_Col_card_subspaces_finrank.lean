-- Prove2me | solution 1 for Formalism.L2.Col.card_subspaces_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:46:40.420863+00:00
-- url     : https://prove2.me/submissions/5f49e0b6-0742-412a-a7da-82c1d09f6041

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Theorems.hex_ea.hex_81.Thm_Formalism_L2_Col_gaussBin_mul_prod
import Theorems.hex_3b.hex_24.Thm_Formalism_L2_Col_hcnt_cast_prod
import Theorems.hex_ac.hex_7c.Thm_Formalism_L2_Col_hcnt_card_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


section
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section GaussProd
end GaussProd
section Subspaces
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
private theorem gaussBin_eq_zero_of_lt (q : ℕ) {n i : ℕ} (h : n < i) : gaussBin q n i = 0 := by
  induction n generalizing i with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    show gaussBin q n k + q ^ (k + 1) * gaussBin q n (k + 1) = 0
    rw [ih (by omega), ih (by omega), mul_zero, add_zero]
end Subspaces
section RedLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end RedLat
section Transfer
end Transfer
section CardNbr
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end CardNbr
section FamCount
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
variable (K) (E) (n) (ST) (SG)
end FamCount
end Formalism.L2.Col
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) :
    Nat.card {U : Submodule K V // finrank K U = i} = gaussBin (Fintype.card K) (finrank K V) i := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  by_cases hi : i ≤ finrank K V
  · have h1 := hcnt_card_mul (K := K) (V := V) i hi
    have h2 := gaussBin_mul_prod (Fintype.card K) (finrank K V) i
    have hP : (∏ j ∈ Finset.range i, ((Fintype.card K : ℤ) ^ i - (Fintype.card K : ℤ) ^ j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 (fun j hj => sub_ne_zero.2 (ne_of_gt ?_))
      exact pow_lt_pow_right₀ (by exact_mod_cast hq) (Finset.mem_range.1 hj)
    have h3 := congrArg (fun x : ℕ => (x : ℤ)) h1
    simp only [Nat.cast_mul] at h3
    rw [hcnt_cast_prod _ _ _ hq.le le_rfl, hcnt_cast_prod _ _ _ hq.le hi] at h3
    have h4 : (Nat.card {U : Submodule K V // finrank K U = i} : ℤ) =
        gaussBin (Fintype.card K) (finrank K V) i :=
      mul_right_cancel₀ hP (h3.trans h2.symm)
    exact_mod_cast h4
  · rw [gaussBin_eq_zero_of_lt _ (not_le.1 hi), Nat.card_eq_zero]
    left
    exact ⟨fun ⟨U, hU⟩ => by have := Submodule.finrank_le U; have := not_le.1 hi; omega⟩
end Formalism.L2.Col
