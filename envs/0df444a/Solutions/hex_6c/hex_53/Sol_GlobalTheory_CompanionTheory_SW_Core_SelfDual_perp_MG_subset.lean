-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.SelfDual.perp_MG_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:24:17.592559+00:00
-- url     : https://prove2.me/submissions/ecda12d5-122b-455a-9777-24318d5687da

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_64.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHI
import Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
import Theorems.hex_07.hex_b1.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_mem_oG
import Theorems.hex_f2.hex_4d.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_mem_oG_of_dual
import Theorems.hex_71.hex_50.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_ohG_le_MG
import Theorems.hex_eb.hex_ad.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_algebraMap_mem_MG_iff
import Theorems.hex_54.hex_f5.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_MG_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups nonZeroDivisors Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable {ψ : AddChar (A F) ℂ}
namespace GlobalTheory.CompanionTheory.SW.Core.SelfDual
theorem _root_.solution (hψ : IsStdChar F ψ) :
    perp (fun x y => ψ (x * y)) (MG ψ : Set (A F)) ⊆ Oh F := by
  obtain ⟨-, -, -, -, -, -, hint, -⟩ := GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F
  intro y hy
  have hyM : y ∈ MG ψ := fun z hz => hy z (ohG_le_MG hψ hz)
  rw [MG_eq hψ] at hyM
  obtain ⟨u, hu, o, ho, rfl⟩ := AddSubgroup.mem_sup.1 hyM
  obtain ⟨b, hb, rfl⟩ := hu
  have hbO : b ∈ oG F := by
    refine mem_oG_of_dual fun d hd => ?_
    have hd' : algebraMap F (A F) d ∈ MG ψ := (algebraMap_mem_MG_iff hψ).2 hd
    have h1 : ψ (algebraMap F (A F) d * (fr F b + o)) = 1 := hy _ hd'
    have h2 : ψ (o * algebraMap F (A F) d) = 1 := hd' o ho
    have e : fr F b = algebraMap F (A F) b := rfl
    rw [e, mul_add, AddChar.map_add_eq_mul, mul_comm (algebraMap F (A F) d) o, h2, mul_one,
      ← map_mul, hψ.2] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨-n, ?_⟩
    have h3 : ((Algebra.trace ℚ F (d * b) : ℚ) : ℂ) = ((-n : ℤ) : ℂ) := by
      refine mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_
      push_cast
      linear_combination -hn
    exact_mod_cast h3
  exact (ohG F).add_mem ((hint b).2 (mem_oG.1 hbO)) ho
end GlobalTheory.CompanionTheory.SW.Core.SelfDual
