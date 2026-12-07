-- Prove2me | solution 1 for GlobalTheory.intAf_div_prime_to_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:57:07.477631+00:00
-- url     : https://prove2.me/submissions/777259ca-9b13-4774-a7ef-533623e64fb4

import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_cb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFiniteAdeleSupportedDivPrimeToPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
namespace GlobalTheory
theorem _root_.solution (D : D7) (v : GlobalTheory.FinPl.Pl D) (d : 𝓞 D.host.F) (hd : d ∉ v.asIdeal)
    (α : Af D.host.F) (hα : α ∈ intAf D.host.F) (hsupp : ∀ w, ¬ w = v → evalV D.host.F w α = 0) :
    ∃ α' ∈ intAf D.host.F, (∀ w, ¬ w = v → evalV D.host.F w α' = 0) ∧
      α = α' * algebraMap D.host.F (Af D.host.F) (d : D.host.F) := by
  have hd0 : ((d : D.host.F)) ≠ 0 := by
    intro h
    apply hd
    have : d = 0 := by exact_mod_cast h
    rw [this]; exact v.asIdeal.zero_mem
  have hval : v.valuation D.host.F (d : D.host.F) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hd
  refine ⟨α * algebraMap D.host.F (Af D.host.F) (d : D.host.F)⁻¹, ?_, ?_, ?_⟩
  · intro w
    rw [map_mul, AlgHom.commutes]
    by_cases hw : w = v
    · subst hw
      refine (HeightOneSpectrum.adicCompletionIntegers D.host.F w).mul_mem _ _ (hα w) ?_
      have hv : Valued.v (algebraMap D.host.F (HeightOneSpectrum.adicCompletion D.host.F w) (d : D.host.F)⁻¹)
          = w.valuation D.host.F (d : D.host.F)⁻¹ :=
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      refine le_of_eq ?_
      refine hv.trans ?_
      rw [map_inv₀, hval, inv_one]
    · rw [hsupp w hw, zero_mul]
      exact (HeightOneSpectrum.adicCompletionIntegers D.host.F w).zero_mem
  · intro w hw
    rw [map_mul, hsupp w hw, zero_mul]
  · rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hd0, map_one, mul_one]
end GlobalTheory
