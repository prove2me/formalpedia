-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.half_mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:24:21.451508+00:00
-- url     : https://prove2.me/submissions/055a3cb3-e085-4b30-bc04-dc1cae5cdcc9

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_4a.hex_e1.Thm_Formalism_IndefR_Fin_VacEx_sndA_pairA
import Theorems.hex_aa.hex_68.Thm_Formalism_IndefR_Fin_VacEx_finPart_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3b.hex_56.Thm_Formalism_IndefR_Fin_algebraMap_adic_eq
import Theorems.hex_ba.hex_7f.Thm_Formalism_IndefR_Fin_val_coe_le_one
import Theorems.hex_ef.hex_d6.Thm_Formalism_IndefR_Fin_val_coe_lt_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution {v : HeightOneSpectrum (𝓞 D.host.F)} (h2 : (2 : 𝓞 D.host.F) ∉ v.asIdeal) {ε : AF D.host.F}
    (hε : IsPlaceIdem D v ε) :
    finPart D (algebraMap (AF D.host.F) (AE D) (algebraMap D.host.F (AF D.host.F) (1 / 2) * ε)) ∈ intAE D := by
  obtain ⟨α, rfl, h1, h0⟩ := hε
  refine AddSubgroup.subset_closure ⟨sndA D.host.F (algebraMap D.host.F (AF D.host.F) (1 / 2) * pairA D.host.F 0 α), ?_,
    1, ?_⟩
  · intro w
    rw [map_mul, sndA_pairA, map_mul]
    have e : evalV D.host.F w (sndA D.host.F (algebraMap D.host.F (AF D.host.F) (1 / 2))) =
        algebraMap D.host.F (w.adicCompletion D.host.F) (1 / 2) := by
      rw [AlgHom.commutes, AlgHom.commutes]
    rw [e]
    by_cases hw : w = v
    · subst hw
      rw [h1, mul_one]
      have hv2 : Valued.v (((2 : 𝓞 D.host.F) : D.host.F) : w.adicCompletion D.host.F) = 1 := by
        refine le_antisymm (Formalism.IndefR.Fin.val_coe_le_one w 2) ?_
        exact not_lt.1 fun h => h2 ((Formalism.IndefR.Fin.val_coe_lt_one_iff w 2).1 h)
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      have hprod : algebraMap D.host.F (w.adicCompletion D.host.F) (1 / 2) *
          (((2 : 𝓞 D.host.F) : D.host.F) : w.adicCompletion D.host.F) = 1 := by
        have hc2 : (((2 : 𝓞 D.host.F) : D.host.F)) = 2 := by norm_cast
        rw [← Formalism.IndefR.Fin.algebraMap_adic_eq (D := D) w, hc2, ← map_mul]; norm_num
      have hv := congrArg Valued.v hprod
      rw [map_mul, hv2, mul_one, map_one] at hv
      rw [hv]
    · rw [h0 w hw, mul_zero]
      exact zero_mem _
  · rw [finPart_algebraMap]; rfl
end Formalism.IndefR.Fin.VacEx
