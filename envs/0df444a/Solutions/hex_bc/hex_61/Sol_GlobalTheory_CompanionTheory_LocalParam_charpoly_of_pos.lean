-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalParam.charpoly_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:45.164275+00:00
-- url     : https://prove2.me/submissions/b7b17c99-650f-487d-96a1-ae1283ad32c8

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Theorems.hex_80.hex_f0.Thm_GlobalTheory_CompanionTheory_LocalParam_charpoly_coeff_zero_ne
import Theorems.hex_e1.hex_6a.Thm_GlobalTheory_CompanionTheory_LocalParam_index_ne_zero_of_sub
import Theorems.hex_dd.hex_13.Thm_GlobalTheory_CompanionTheory_LocalParam_trace_eq_of_pos
import Theorems.hex_3b.hex_db.Thm_GlobalTheory_CompanionTheory_LocalParam_trace_eq_roots_sum
import Theorems.hex_34.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow__c929c6106285
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
theorem solution {n : ℕ} (a b : WDRep h (Fin n → ℂ)) {U : Subgroup ↥(Weil h)} (hU : LocalGlobalAboveLAlt.Sub U)
    (hpos : ∀ t ∈ U, deg t ≠ 0 → (a.ρ t).charpoly = (b.ρ t).charpoly)
    {g : ↥(Weil h)} (hg : g ∈ U) : (a.ρ g).charpoly = (b.ρ g).charpoly := by
  by_cases hd : deg g = 0
  · obtain ⟨k0, hk0, -, hΦ⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (index_ne_zero_of_sub hU) (frob h)
    set Φ := frob h ^ k0 with hΦdef
    have hdΦ : deg Φ = k0 := by simp [hΦdef]
    have hΦ0 : deg Φ ≠ 0 := by rw [hdΦ]; exact_mod_cast hk0.ne'
    refine charpoly_eq_of_trace_pow' _ _ fun j _ => ?_
    rw [← map_pow, ← map_pow]
    refine trace_eq_of_pos _ (a.ρ Φ) _ (b.ρ Φ) (hpos Φ hΦ hΦ0)
      (charpoly_coeff_zero_ne _ ((Group.isUnit Φ).map a.ρ)) fun k hk => ?_
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, trace_eq_roots_sum, trace_eq_roots_sum,
      hpos _ (U.mul_mem (U.pow_mem hg j) (U.pow_mem hΦ k)) ?_]
    simp only [deg_mul, deg_pow, hd, mul_zero, zero_add]
    exact mul_ne_zero (by exact_mod_cast hk.ne') hΦ0
  · exact hpos g hg hd
