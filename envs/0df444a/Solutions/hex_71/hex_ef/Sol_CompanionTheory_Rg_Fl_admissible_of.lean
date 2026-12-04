-- Prove2me | solution 1 for CompanionTheory.Rg.Fl.admissible_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:18:42.5042+00:00
-- url     : https://prove2.me/submissions/54958317-1c01-48bf-8cbb-f67411a88a80

import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_75.hex_25.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_AdmissibleOf
import Theorems.hex_26.hex_e0.Thm_CompanionTheory_D_gk_admitted_finite_rank_of_irreducible_unitary
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_e1.hex_a0.Thm_GlobalTheory_OpTrace_mem_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult
open GlobalTheory.PRep (fixed)
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.Fl
namespace CompanionTheory.Rg.Fl
theorem _root_.solution (hL : LocPI) (hP : StProj) : GlobalTheory.Published.UnitaryIrreducibleAdmissible := by
  intro F E _ _ _ _ _ σ hc n J hJ v H _ _ π hπ U ho _
  haveI := hπ.complete
  obtain ⟨K, hKU, M, hM⟩ := hL F E σ hc n J hJ v U ho
  obtain ⟨P, hP1, -⟩ := hP _ H π hπ.unitary.norm_apply K
  have hfin := (CompanionTheory.D.gk.admitted.finite_rank_of_irreducible_unitary _ H π hπ.unitary.norm_apply (fun S hS h => hπ.irred.2 S ⟨hS, h⟩) P M
    (hM H π hπ.unitary.norm_apply P hP1)).1
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (P : H →ₗ[ℂ] H)) fun x hx => ⟨x, ?_⟩
  exact hP1.2.1 x fun k hk => GlobalTheory.LGrp.mem_fixed.1 hx k (hKU hk)
end CompanionTheory.Rg.Fl
