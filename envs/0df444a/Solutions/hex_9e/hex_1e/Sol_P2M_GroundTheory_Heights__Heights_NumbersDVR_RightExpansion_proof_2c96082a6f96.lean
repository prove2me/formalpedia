-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_RightExpansion_proof_2c96082a6f96
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:04:45.205004+00:00
-- url     : https://prove2.me/submissions/34224f22-678e-410d-9c07-8bc5f4e86bd0

import Mathlib
import Definitions.hex_24.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivisorIdealBotUniformiser
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_3a.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IdealCycleSupportFinite
import Theorems.hex_4e.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_idealCycle_support_finite_a8ba89d912ff
import Theorems.hex_49.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_finsum_mul_finsum_comm_695f77cd28bc
import Theorems.hex_1a.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleFiniteSupport_proof_010201f3d63e
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_1c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_proof_5536281ab8d6
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3
import Theorems.hex_5b.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_le_and_isRelevant_of_divCycle_ne_zero_6b368bc3dee6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace RightExpansion
theorem _root_.solution (hV : VertCutEff.Statement.{u})
    (hD : DivisorIdealCycle.Statement.{u}) : RightExpansion.Statement.{u} := by
  classical
  intro O _ _ _ ϖ hϖ K _ _ ι _ P d hmodel b f g heff c s hs hsP hhor hnc L
  have hPmh : IsMultiHomogIdeal (P ⊔ Ideal.span {s}) :=
    SupSpanMultiHomog.proof O K ι P s c hmodel.multiProj.multiHomog hs
  have key : ∀ W : Ideal (MRing ι O),
      divCycle P s W * (if (C ϖ : MRing ι O) ∈ W then vNum W (Matrix.vecCons b L)
          else cycEval (fun G => vNum G L) (ratDiv W f g)) =
        divCycle P s W * cycEval (fun U => vNum U L) (idealCycle (W ⊔ divisorIdeal P f g)) := by
    intro W
    by_cases hW : divCycle P s W = 0
    · rw [hW, zero_mul, zero_mul]
    congr 1
    obtain ⟨hWp, hPW, hWrel⟩ := le_and_isRelevant_of_divCycle_ne_zero hW
    have hWmin : W ∈ (P ⊔ Ideal.span {s}).minimalPrimes := by
      unfold divCycle at hW
      split_ifs at hW with h
      · exact h.1
      · exact absurd rfl hW
    split_ifs with hϖW
    · exact hV O ϖ hϖ K ι P d hmodel b f g heff W s hsP hWmin hWrel
        (MinimalPrimeMultiHomog.proof O K ι _ W hPmh hWmin) hϖW (hnc W hϖW hW) L
    · have hv := hhor W hW hϖW
      have hP : P.IsPrime := hmodel.multiProj.isPrime
      rw [hD O K ι P W f g g f hP hWp hPW heff.1.den_not_mem
        (fun U hU hWU hUrel => heff.2 U hU (hPW.trans hWU) hUrel)
        hv.den_not_mem hv.num_not_mem (by rw [mul_comm, sub_self]; exact P.zero_mem)]
  exact (finsum_congr key).trans <| finsum_mul_finsum_comm _ (fun W U => idealCycle (W ⊔ divisorIdeal P f g) U) _
    (DivCycleFiniteSupport.proof O K ι P s) (fun W => idealCycle_support_finite _)
end RightExpansion
end GroundTheory.Heights₂.Heights.NumbersDVR
