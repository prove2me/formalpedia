-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.indA_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:29:36.478362+00:00
-- url     : https://prove2.me/submissions/6e0dbbd3-8cb1-4883-9d47-5950c7c792a6

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_2b.hex_fb.Thm_Formalism_MainNotions_Gaps_CC_Surj_indA_mem
import Theorems.hex_82.hex_6c.Thm_Formalism_MainNotions_Gaps_CC_Surj_indA_notMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d1.hex_e4.Thm_Formalism_UG_P_levelaf_algebraMap_ne_zero
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F : Type} [Field F] [NumberField F]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution (T : Set (HeightOneSpectrum (𝓞 F))) (d : 𝓞 F) (hd : ∀ w ∈ T, d ∉ w.asIdeal) :
    ∃ c ∈ intAd F, indA T = algebraMap F 𝔸 (d : F) * c := by
  classical
  have hint : ∀ w : HeightOneSpectrum (𝓞 F),
      (if w ∈ T then (algebraMap F (w.adicCompletion F) (d : F))⁻¹ else 0) ∈
        w.adicCompletionIntegers F := by
    intro w
    split_ifs with h
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, levelaf_valued_algebraMap,
        show ((d : F)) = algebraMap (𝓞 F) F d from rfl,
        (HeightOneSpectrum.valuation_eq_one_iff_notMem w).2 (hd w h), inv_one]
    · exact zero_mem _
  refine ⟨⟨fun w => if w ∈ T then (algebraMap F (w.adicCompletion F) (d : F))⁻¹ else 0,
    Filter.Eventually.of_forall hint⟩, hint, ?_⟩
  refine DFunLike.ext _ _ fun w => ?_
  show indA T w = algebraMap F (w.adicCompletion F) (d : F) *
    (if w ∈ T then (algebraMap F (w.adicCompletion F) (d : F))⁻¹ else 0)
  by_cases h : w ∈ T
  · rw [indA_mem h, if_pos h, mul_inv_cancel₀]
    have hd0 : d ≠ 0 := fun h0 => hd w h (h0 ▸ zero_mem _)
    exact levelaf_algebraMap_ne_zero w d hd0
  · rw [indA_notMem h, if_neg h, mul_zero]
end Formalism.MainNotions.Gaps.CC.Surj
