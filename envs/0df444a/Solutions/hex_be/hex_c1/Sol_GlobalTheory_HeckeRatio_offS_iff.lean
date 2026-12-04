-- Prove2me | solution 1 for GlobalTheory.HeckeRatio.offS_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:29:29.033711+00:00
-- url     : https://prove2.me/submissions/c5d82f56-1d0e-49cf-980b-692af5e5cbcf

import Mathlib
import Definitions.hex_e2.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PartialLFunctionCharacter
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealPosAtOneOfRight
import Definitions.hex_00.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneSubRePosOfNormLeHalf
import Definitions.hex_e8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmConjugationOnPrimesProperties
import Definitions.hex_c0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmLocalCharacterValueBounded
import Definitions.hex_06.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmCharacterConjugateInverse
import Definitions.hex_a2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmCharacterConjugationSymmetry
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_06.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_InputsHecke
import Definitions.hex_d6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeRatioPosOfPublished
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_a9.hex_b4.Thm_GlobalTheory_UnitaryHeckeBaseChange_eq_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRatio
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter
variable {D : D7}
namespace GlobalTheory.HeckeRatio
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) (w : HeightOneSpectrum (𝓞 D.host.E)) :
    OffS D S w ↔ w.under (𝓞 D.host.F) ∉ S := by
  constructor
  · intro h hw
    obtain ⟨x, hx, hy⟩ := h _ hw
    exact hy (algebraMap _ _ x) rfl hx
  · intro h u hu
    have : ¬ u.asIdeal ≤ (w.under (𝓞 D.host.F)).asIdeal := fun hle =>
      h (HeightOneSpectrum.ext (u.isMaximal.eq_of_le (w.under _).isPrime.ne_top hle) ▸ hu)
    obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 this
    refine ⟨x, hx, fun y hy hw => hx' ?_⟩
    obtain rfl : y = algebraMap _ _ x := RingOfIntegers.ext hy
    exact hw
end GlobalTheory.HeckeRatio
