-- Prove2me | solution 1 for GlobalTheory.ConstTermSmooth.isSm_of_isConstTermOn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:45.96603+00:00
-- url     : https://prove2.me/submissions/18b47e88-a819-4a06-bec2-0b846fb2ed26

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_32.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealOneParamProductChartAdelicUnitaryStatement
import Definitions.hex_28.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivRealOneParamProductLevelStatement
import Definitions.hex_89.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffConstantTermCocompactSmoothParameterFamiStatement
import Definitions.hex_91.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSmoothParabolic
import Theorems.hex_a5.hex_05.Thm_GlobalTheory_Cusp_constTermOn_mul_right
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_T_contDiff_constantTermCocompact_smoothParameterFamily
import Theorems.hex_9d.hex_2e.Thm_GlobalTheory_T_continuous_iteratedFDeriv_realOneParamProduct_levelFunction
import Theorems.hex_ff.hex_a5.Thm_GlobalTheory_T_exists_realOneParamProduct_chart_adelicUnitary
import Theorems.hex_84.hex_c2.Thm_GlobalTheory_UAut_IsConstTermOn_eq_constTermOn_par
import Theorems.hex_1a.hex_27.Thm_GlobalTheory_UAut_locallyCompact_unipFlag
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
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.ConstTermSmooth
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ)
    (C : Matrix (Fin n) (Fin r) E) (d : Fin r → ℕ), IsIsoCols σ J C → ∀ (H K : Subgroup (GAd σ J)) (φ c : GAd σ J → ℂ),
    ratPts σ J ⊓ parFlag σ J C d ≤ H → IsAutOn σ J H K φ → IsConstTermOn σ J (unipFlag σ J C d) φ c → IsSm σ J c := by
  intro F E _ _ _ _ _ σ h n J hJ r C d hC H K φ c hH hφ hc
  haveI := locallyCompact_unipFlag hJ (sigma_sigma h) hC d
  have hl : GlobalTheory.AutomorphicL2Unitary.LeftInv (ratPts σ J ⊓ parFlag σ J C d) φ := fun γ hγ => hφ.left γ (hH hγ)
  obtain ⟨hco, e⟩ := hc.eq_constTermOn_par h hJ hC hl
  obtain ⟨dd, δ, hδ, hW⟩ := GlobalTheory.T.exists_realOneParamProduct_chart_adelicUnitary F E σ h n J hJ
  intro k γ hγ g
  have := GlobalTheory.T.contDiff_constantTermCocompact_smoothParameterFamily hco (fun x t => φ (x * (List.ofFn fun i => γ i (t i)).prod))
    (fun γ' hγ' x t => by simp only [mul_assoc]; exact hl γ' hγ' _) (fun x => hφ.smooth k γ hγ x)
    (GlobalTheory.T.continuous_iteratedFDeriv_realOneParamProduct_levelFunction F E σ h n J hJ dd δ hδ hW φ hφ.level hφ.smooth k γ hγ) g
  simpa [e, GlobalTheory.Cusp.constTermOn_mul_right] using this
