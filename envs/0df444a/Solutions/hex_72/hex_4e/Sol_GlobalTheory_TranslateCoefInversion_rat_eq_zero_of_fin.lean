-- Prove2me | solution 1 for GlobalTheory.TranslateCoefInversion.rat_eq_zero_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:58:40.987477+00:00
-- url     : https://prove2.me/submissions/6d0c4317-559a-4a53-b4f6-bdd9dca7fbac

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_11.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotientSummable
import Definitions.hex_28.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotient
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionThetaMatrixCoeffRationalTranslat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.TranslateCoefInversion
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.TranslateCoefInversion
theorem _root_.solution {x : WO S T} (hx : x ∈ ratL T S) (h0 : ∀ i j, finPart D (x i j) = 0) : x = 0 := by
  obtain ⟨m, rfl⟩ := hx
  ext i j
  have h : (1 : Af D.host.F) ⊗ₜ[D.host.F] m i j = 0 := h0 i j
  haveI : Nontrivial (FiniteAdeleRing (𝓞 D.host.F) D.host.F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 D.host.F)
    let v : HeightOneSpectrum (𝓞 D.host.F) :=
      ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField D.host.F)⟩
    refine ⟨0, 1, fun h => ?_⟩
    have h2 : (0 : v.adicCompletion D.host.F) = 1 := congrArg (fun x : FiniteAdeleRing (𝓞 D.host.F) D.host.F => x v) h
    exact zero_ne_one h2
  have e : m i j = 0 := by
    apply Algebra.TensorProduct.includeRight_injective (R := D.host.F) (A := Af D.host.F) (B := D.host.E)
      (algebraMap D.host.F (Af D.host.F)).injective
    rw [map_zero]
    exact h
  show incA D (m i j) = 0
  rw [e, map_zero]
end GlobalTheory.TranslateCoefInversion
