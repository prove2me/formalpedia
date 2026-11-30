-- Prove2me | solution 1 for GlobalTheory.LocalDensityValue.continuous_placeHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:28:49.991393+00:00
-- url     : https://prove2.me/submissions/9c82ddbc-8ecf-4ec7-a822-b812feba8fc2

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedAdditiveCharacterConductor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocalDensityValue
namespace GlobalTheory.LocalDensityValue
theorem _root_.solution (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (placeHom F v) :=
  Continuous.prodMk continuous_const (GlobalTheory.AdelicU.continuous_singleFin v)
end GlobalTheory.LocalDensityValue
