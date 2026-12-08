-- Prove2me | solution 1 for GlobalTheory.VacFix.eventually_locOp_rho_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:43:04.820595+00:00
-- url     : https://prove2.me/submissions/5c6911cd-3df4-47f1-9322-b36b6ed61274

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramified
import Definitions.hex_2b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorFixesIntegralIndicator
import Theorems.hex_e8.hex_bb.Thm_GlobalTheory_VacFix_eventually_evFin_mem
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_VacFix_schr_indicator
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_Orb_indicator_mem_SB
import Theorems.hex_43.hex_52.Thm_GlobalTheory_PsiStdCond_psi_std_conductor
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_SplitWeil_Model_indicator_mem_SB
import Theorems.hex_06.hex_ac.Thm_GlobalTheory_StdVacuum_indicator_mem_SB
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_c5.hex_e4.Thm_GlobalTheory_ThK_locOp_rho
import Theorems.hex_a0.hex_d9.Thm_GlobalTheory_VacAny_evFin_invOf_two
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.VacFix
open scoped GlobalTheory.VacAny
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.VacFix
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
    {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ u : Matrix (Fin n) (Fin d) (AE F E), ∀ᶠ v in cofinite,
      locOp v (M.co.rho ψ (partFin v u)) (Set.indicator {x : Fin n × Fin d → Fv F v | ∀ i, x i ∈ v.adicCompletionIntegers F} 1) =
        Set.indicator {x : Fin n × Fin d → Fv F v | ∀ i, x i ∈ v.adicCompletionIntegers F} 1 := by
  intro F E _ _ _ _ _ σ n d X W M ψ hψ u
  have hO := (GlobalTheory.PsiStdCond.psi_std_conductor F ψ hψ).1
  have h2 := eventually_evFin_mem (F := F) (⅟(2 : AF F))
  have hc1 : ∀ᶠ v in cofinite, ∀ k, evFin F v ((M.co.e u).1 k) ∈ v.adicCompletionIntegers F :=
    eventually_all.2 fun k => eventually_evFin_mem _
  have hc2 : ∀ᶠ v in cofinite, ∀ k, evFin F v ((M.co.e u).2 k) ∈ v.adicCompletionIntegers F :=
    eventually_all.2 fun k => eventually_evFin_mem _
  filter_upwards [hO, h2, hc1, hc2] with v hv h2v h1v h2v'
  rw [(locOp_rho M.co hψ.1 v u (GlobalTheory.StdVacuum.indicator_mem_SB v)).2]
  refine schr_indicator v _ (fun y hy => ?_) (by rwa [GlobalTheory.VacAny.evFin_invOf_two] at h2v) _ h1v h2v'
  have h := (hv 1).2 (one_mem _) y hy
  rw [one_mul] at h
  exact h
end GlobalTheory.VacFix
