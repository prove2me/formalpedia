-- Prove2me | solution 1 for GlobalTheory.ProdLevCompactC.exists_bd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:23:04.154487+00:00
-- url     : https://prove2.me/submissions/4e8d5b69-ab83-456d-b6f4-35c12b74393d

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_9b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactEntriesBd
import Theorems.hex_8a.hex_ff.Thm_GlobalTheory_IdemSupport_eq_or_eq_cP
import Theorems.hex_3e.hex_09.Thm_GlobalTheory_ProdLevCompactC_BdAt_dvd
import Theorems.hex_86.hex_da.Thm_GlobalTheory_ProdLevCompactC_BdAt_mul
import Theorems.hex_b0.hex_91.Thm_GlobalTheory_ProdLevCompactC_BdAt_of_int
import Theorems.hex_0a.hex_12.Thm_GlobalTheory_ProdLevCompactC_bdAt_cP
import Theorems.hex_f4.hex_ca.Thm_GlobalTheory_ProdLevCompactC_bdAt_mem
import Theorems.hex_39.hex_c8.Thm_GlobalTheory_ProdLevCompactC_exists_bdAt
import Theorems.hex_93.hex_60.Thm_GlobalTheory_ProdLevCompactC_int_off

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory.StdFrames (cpt sg OA mem_OA_iff)
open GlobalTheory.IdemSupport (cP)
open GlobalTheory GlobalTheory.ProdLevCompactC
variable {D : D7}
theorem solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (P : Finset (Pl D.host.E)) {n' : P → ℕ}
    (h : ∀ w, n' w = V.rank) (K : ∀ w : P, Subgroup (GL (Fin (n' w)) (Kw w.1)))
    (hK : ∀ w, ∃ C : Set (GL (Fin (n' w)) (Kw w.1)), IsCompact C ∧ (K w : Set (GL (Fin (n' w)) (Kw w.1))) ⊆ C) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ z ∈ GlobalTheory.FunObj.prodLev β P h K, z ∈ UA D.sp.cm V.gram →
      ∀ Q : Pl D.host.E, BdAt Q N (β⁻¹ * z * β).val := by
  choose N₁ hN₁ hb₁ using fun w : P => bdAt_mem β P h K w (hK w)
  choose Nb hNb hbb using fun w : P => exists_bdAt w.1 β.val
  choose Nb' hNb' hbb' using fun w : P => exists_bdAt w.1 (β⁻¹).val
  choose M hM hbM using fun w : P => bdAt_cP V w.1
  choose Nc hNc hbc using fun w : P => exists_bdAt (cP w.1) (β⁻¹).val
  choose Nc' hNc' hbc' using fun w : P => exists_bdAt (cP w.1) β.val
  let B : P → ℕ := fun w => Nc w * (M w * (Nb w * N₁ w * Nb' w)) * Nc' w
  refine ⟨∏ w : P, N₁ w * B w, Finset.prod_ne_zero_iff.2 fun w _ => mul_ne_zero (hN₁ w)
    (mul_ne_zero (mul_ne_zero (hNc w) (mul_ne_zero (hM w) (mul_ne_zero (mul_ne_zero (hNb w) (hN₁ w)) (hNb' w))))
      (hNc' w)), fun z hz hu Q => ?_⟩
  have hd : ∀ w : P, N₁ w * B w ∣ ∏ w : P, N₁ w * B w := fun w => Finset.dvd_prod_of_mem _ (Finset.mem_univ w)
  have hy : ∀ w : P, BdAt (cP w.1) (B w) (β⁻¹ * z * β).val := fun w => by
    have e1 : (z⁻¹).val = β.val * (β⁻¹ * z⁻¹ * β).val * (β⁻¹).val := by
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      group
    have h1 : BdAt w.1 (Nb w * N₁ w * Nb' w) (z⁻¹).val := by
      rw [e1]
      exact ((hbb w).mul (hb₁ w _ (inv_mem hz))).mul (hbb' w)
    have h2 := hbM w _ z hu h1
    have e2 : (β⁻¹ * z * β).val = (β⁻¹).val * z.val * β.val := by rw [Units.val_mul, Units.val_mul]
    rw [e2]
    exact ((hbc w).mul h2).mul (hbc' w)
  by_cases hQ : ∃ w ∈ P, Q.under (𝓞 D.host.F) = w.under (𝓞 D.host.F)
  · obtain ⟨w, hw, e⟩ := hQ
    rcases GlobalTheory.IdemSupport.eq_or_eq_cP e with rfl | rfl
    · exact (hb₁ ⟨Q, hw⟩ z hz).dvd ((dvd_mul_right _ _).trans (hd ⟨Q, hw⟩))
    · exact (hy ⟨w, hw⟩).dvd ((dvd_mul_left _ _).trans (hd ⟨w, hw⟩))
  · push Not at hQ
    exact BdAt.of_int (int_off β P h K Q hQ z hz) _
