-- Prove2me | solution 1 for GlobalTheory.HolDict.TransvGroup.transvection_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:43:52.943113+00:00
-- url     : https://prove2.me/submissions/b65faf08-fa39-44b9-b52e-c7219f67be60

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_d3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponents
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Theorems.hex_c3.hex_89.Thm_GlobalTheory_HolDict_TransvGroup_exists_equiv
import Theorems.hex_ea.hex_52.Thm_GlobalTheory_HolDict_TransvGroup_nilM_ne
import Theorems.hex_e0.hex_d2.Thm_GlobalTheory_HolDict_TransvGroup_mem_ZI
import Theorems.hex_6d.hex_00.Thm_GlobalTheory_HolDict_TransvGroup_inZe_archM
import Theorems.hex_e5.hex_0c.Thm_GlobalTheory_HolDict_TransvGroup_exists_lift
import Theorems.hex_4f.hex_ea.Thm_GlobalTheory_HolDict_TransvGroup_fixes
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_f6.hex_45.Thm_GlobalTheory_AdelicUnitaryTop_lcsc_adelicUnitary
import Theorems.hex_33.hex_f3.Thm_GlobalTheory_FockCompare_RealChart_sqrtMinusD_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvGroup
open GlobalTheory.FockCompare
variable {D : D7}
namespace GlobalTheory.HolDict.TransvGroup
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ ξ, IsoVec V ξ → (∃ e : Multiplicative (AF D.host.F) ≃ₜ* ZI V ξ, (∀ a, ((e a : ZI V ξ) : GA D V) ∈ GQ V ↔ Multiplicative.toAdd a ∈ Set.range (algebraMap D.host.F (AF D.host.F)))) ∧ IsClosed (ZI V ξ : Set (GA D V)) ∧ (∀ z ∈ ZI V ξ, ∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (archM V (θ τ) z)) ∧ (∀ m : D.what₂.Tau → Mt V.rank, (∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (m τ)) → ∃ z ∈ ZI V ξ, z ∈ GinfC V ∧ ∀ τ, archM V (θ τ) z = m τ) ∧ ∀ z ∈ ZI V ξ, (matHom V z).1.mulVec (fun i => incA D (ξ i)) = fun i => incA D (ξ i) := by
  intro D θ V hθ ξ h
  haveI : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI : T2Space (HA (AF D.host.F) D.sp.cm.sig V.gram) :=
    (GlobalTheory.AdelicUnitaryTop.lcsc_adelicUnitary D.host.F D.host.E D.sp.cm.sig V.rank V.gram).2.2
  obtain ⟨i, j, hij⟩ := nilM_ne h
  obtain ⟨h1, h2⟩ := exists_equiv (AF D.host.F) D.sp.cm.sig (nilM_sq h) (nilM_adj V ξ) (sig_sqrt D)
    (RealChart.sqrtMinusD_ne D) hij (ZI V ξ) (mem_ZI h)
  exact ⟨h1, h2, fun z hz τ => inZe_archM hθ h hz τ, exists_lift hθ h, fun z hz => fixes h hz⟩
end GlobalTheory.HolDict.TransvGroup
