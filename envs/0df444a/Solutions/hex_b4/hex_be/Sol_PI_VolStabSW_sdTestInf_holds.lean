-- Prove2me | solution 1 for PI.VolStabSW.sdTestInf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:31:02.851042+00:00
-- url     : https://prove2.me/submissions/c86c97e8-26bf-44cb-8ec0-3807fb1e347e

import Mathlib
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_11.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfAll
import Definitions.hex_24.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GradedPowerSeriesLemmas
import Definitions.hex_fd.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdTestInf
import Theorems.hex_31.hex_dd.Thm_P2M_PI_VolStabSW_SdTestInfW_BR_add_right__a05ea832e692
import Theorems.hex_50.hex_ad.Thm_P2M_PI_VolStabSW_SdTestInfW_pairHerm_add_right__b2d376f96e9a
import Theorems.hex_87.hex_e9.Thm_PI_VolStabSW_SdTestInfW_continuous_BR_left
import Theorems.hex_fb.hex_e9.Thm_PI_VolStabSW_SdTestInfW_continuous_pairHerm_left
import Theorems.hex_2f.hex_af.Thm_P2M_PI_VolStabSW_SdTestInfW_continuous_psiInf__f949c00eefa3
import Theorems.hex_2b.hex_5b.Thm_PI_VolStabSW_SdTestInfW_testEx_coord
import Theorems.hex_1b.hex_2e.Thm_PI_VolStabSW_SdUniqW_BR_add
import Theorems.hex_a2.hex_bd.Thm_PI_VolStabSW_SdUniqW_continuous_BR_right
import Theorems.hex_fb.hex_40.Thm_PI_VolStabSW_SdUniqW_continuous_pairHerm_right
import Theorems.hex_9d.hex_24.Thm_PI_VolStabSW_SdUniqW_pairHerm_add
import Theorems.hex_5a.hex_71.Thm_PI_VolStabSW_SdUniqW_psiInf_add
import Theorems.hex_76.hex_18.Thm_PI_VolStabSW_tensR_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation PI.VolFromSW SdUniqW SdTestInfW
namespace PI.VolStabSW
theorem _root_.solution : SdTestInf := by
  intro F E _ _ _ _ _ σ hCM M J hJ h1 h2 a h3 h4 X0 hT hdet ψ hψ
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  obtain ⟨n, m, eV, eH, hV, hH⟩ := tensR_holds F E σ hCM M J hJ h1 h2 a h3 h4 X0 hT hdet
  have : SecondCountableTopology (HermR (Ainf F) σ a) :=
    have : SecondCountableTopology (Matrix (Fin a) (Fin a) (Ainf F ⊗[F] E)) :=
      inferInstanceAs (SecondCountableTopology (Fin a → Fin a → Ainf F ⊗[F] E))
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have hpc := continuous_psiInf' ψ hψ.1
  have hpn : ∀ r, ‖psiInf F ψ r‖ = 1 := fun r => hψ.2.1 _
  refine ⟨fun μ hμ => ?_, fun ν hν => ?_⟩
  · have := hμ.1
    exact testEx_coord μ _ eV hV (fun X X' Y => by rw [BR_add, psiInf_add])
      (fun X Y Y' => by rw [BR_add_right', psiInf_add]) (fun X Y => hpn _)
      (fun Y => hpc.comp (continuous_BR_left (Ainf F) σ J Y))
      (fun X => hpc.comp (continuous_BR_right (Ainf F) σ J X))
  · have := hν.1
    exact testEx_coord ν _ eH hH (fun S S' T => by rw [pairHerm_add, psiInf_add])
      (fun S T T' => by rw [pairHerm_add_right', psiInf_add]) (fun S T => hpn _)
      (fun T => hpc.comp (continuous_pairHerm_left (Ainf F) σ a T))
      (fun S => hpc.comp (continuous_pairHerm_right (Ainf F) σ a S))
end PI.VolStabSW
