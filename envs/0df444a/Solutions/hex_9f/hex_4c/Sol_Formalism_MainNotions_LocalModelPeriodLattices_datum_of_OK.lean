-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.datum_of_OK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:27:46.357882+00:00
-- url     : https://prove2.me/submissions/8e97e860-df1f-4ef4-954f-ea764715f9d0

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Theorems.hex_91.hex_cf.Thm_Formalism_MainNotions_LocalModelPeriodLattices_selfDual_of_core
import Theorems.hex_f9.hex_4b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_t2Space_of_model_ok
import Theorems.hex_61.hex_70.Thm_Formalism_MainNotions_LocalModelPeriodLattices_unitRep_of_OK
import Theorems.hex_5a.hex_ec.Thm_Formalism_MainNotions_LocalModelPeriodLattices_unitary_of
import Theorems.hex_c0.hex_46.Thm_Formalism_MainNotions_LocalModelPeriodLattices_R_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution (M : Model F E) (hOK : M.OK) :
    haveI := top_of_OK M hOK; A5.LocalDatum E M.R M.psiR := by
  obtain ⟨hO, hC, hU⟩ := R_top M hOK
  haveI := top_of_OK M hOK
  haveI := finite_E M
  have hart : IsArtinianRing E := by
    first
      | exact IsArtinianRing.of_finite F E
      | infer_instance
  exact {
    t2 := t2Space_of_model_ok M hOK
    isOpen := hO
    isCompact := hC
    unif := hU
    artin := hart
    red := M.L.reduced
    unitRep := unitRep_of_OK M hOK
    unitary := unitary_of M hOK hO hC hU
    selfDual := selfDual_of_core M hOK }
end Formalism.MainNotions.LocalModelPeriodLattices
