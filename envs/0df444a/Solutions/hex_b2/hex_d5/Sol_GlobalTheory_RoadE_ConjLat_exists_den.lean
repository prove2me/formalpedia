-- Prove2me | solution 1 for GlobalTheory.RoadE.ConjLat.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:23:20.987339+00:00
-- url     : https://prove2.me/submissions/02a72ef7-fc28-43a8-b0d6-8660528ba17a

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Theorems.hex_7a.hex_22.Thm_GlobalTheory_RoadE_ConjLat_exists_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_74.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_nat_mul_integral
import Theorems.hex_03.hex_81.Thm_GlobalTheory_Ex_IntVal_exists_int
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e5.hex_66.Thm_GlobalTheory_IntegralMultipleClearDenominators_exists_nat_mul_integral
import Theorems.hex_fd.hex_bc.Thm_GlobalTheory_NatSmulIntegral_exists_nat_mul_integral
import Theorems.hex_ab.hex_7c.Thm_GlobalTheory_SectionAut_mem_one
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ce.hex_72.Thm_GlobalTheory_ZH_LocThetaConv_mem_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.RoadE.ConjLat
theorem _root_.solution (x : Fin 2 → F) : ∃ d : ℕ, d ≠ 0 ∧ (d : 𝓞 F) • x ∈ stdLat F := by
  have h : ∀ i, ∃ d : ℕ, d ≠ 0 ∧ (d : 𝓞 F) • x i ∈ (1 : Submodule (𝓞 F) F) := fun i => by
    obtain ⟨d, hd0, hd⟩ := GlobalTheory.LatDecomp.exists_nat_mul_integral (algebraMap F (Af F) (x i))
    obtain ⟨r, hr⟩ := exists_int (K := F) (z := d * x i) (by rw [map_mul, map_natCast]; exact hd)
    exact ⟨d, hd0, Submodule.mem_one.2 ⟨r, by rw [hr, Algebra.smul_def, map_natCast]⟩⟩
  obtain ⟨a, ha0, ha⟩ := h 0
  obtain ⟨b, hb0, hb⟩ := h 1
  refine ⟨a * b, mul_ne_zero ha0 hb0, fun j _ => ?_⟩
  fin_cases j
  · show ((a * b : ℕ) : 𝓞 F) • x 0 ∈ _
    rw [Nat.cast_mul, mul_comm, mul_smul]; exact Submodule.smul_mem _ _ ha
  · show ((a * b : ℕ) : 𝓞 F) • x 1 ∈ _
    rw [Nat.cast_mul, mul_smul]; exact Submodule.smul_mem _ _ hb
end GlobalTheory.RoadE.ConjLat
