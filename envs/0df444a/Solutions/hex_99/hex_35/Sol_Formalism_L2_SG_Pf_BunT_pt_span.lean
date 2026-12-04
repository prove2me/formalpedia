-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunT.pt_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:38:31.648331+00:00
-- url     : https://prove2.me/submissions/ce47e95c-644b-49db-8d68-0447bc33efe2

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_a2.hex_ce.Thm_Formalism_L2_SG_Pf_BunT_pt_congr
import Theorems.hex_d1.hex_56.Thm_Formalism_L2_SG_Pf_BunT_span_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunT
attribute [instance] IPS.n IPS.i
variable {V : Type} (H : V → Type) [∀ v, NormedAddCommGroup (H v)] [∀ v, InnerProductSpace ℂ (H v)]
namespace Formalism.L2.SG.Pf.BunT
theorem _root_.solution [DecidableEq V] (l : List V) (hl : l.Nodup) :
    Submodule.span ℂ (Set.range (pt H l)) = ⊤ := by
  induction l with
  | nil => exact span_one (∀ v, H v)
  | cons v l ih =>
    obtain ⟨hv, hl'⟩ := List.nodup_cons.1 hl
    have ih' := ih hl'
    have key : ∀ (a : (tw H l).C) (b : H v),
        (a ⊗ₜ[ℂ] b : (tw H l).C ⊗[ℂ] H v) ∈ Submodule.span ℂ (Set.range (pt H (v :: l))) := by
      intro a b
      have hspan : Submodule.span ℂ (Set.range (pt H l)) ≤ Submodule.comap
          ((TensorProduct.mk ℂ (tw H l).C (H v)).flip b) (Submodule.span ℂ (Set.range (pt H (v :: l)))) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        show (pt H l x ⊗ₜ[ℂ] b : (tw H l).C ⊗[ℂ] H v) ∈ Submodule.span ℂ (Set.range (pt H (v :: l)))
        refine Submodule.subset_span ⟨Function.update x v b, ?_⟩
        show (pt H l (Function.update x v b) ⊗ₜ[ℂ] Function.update x v b v : (tw H l).C ⊗[ℂ] H v) = _
        rw [Function.update_self, pt_congr H l (x := Function.update x v b) (y := x)
          (fun w hw => Function.update_of_ne (fun e : w = v => hv (e ▸ hw)) b x)]
      have ha : a ∈ Submodule.span ℂ (Set.range (pt H l)) := by rw [ih']; trivial
      exact hspan ha
    rw [eq_top_iff]
    intro t ht
    clear ht
    change (tw H l).C ⊗[ℂ] H v at t
    induction t using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul a b => exact key a b
    | add s t hs ht => exact Submodule.add_mem _ hs ht
end Formalism.L2.SG.Pf.BunT
