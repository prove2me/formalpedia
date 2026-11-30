-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.redMap_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:35:13.155136+00:00
-- url     : https://prove2.me/submissions/83a08cf8-23f9-42e0-83ee-ee0a837ffb81

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_ed.hex_76.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_intMap_coe
import Theorems.hex_08.hex_a1.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_res_eq_zero_iff
import Theorems.hex_f6.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_vFp_eq_one
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_BridgeLemma_val_eq_one
import Theorems.hex_e3.hex_65.Thm_Formalism_MainNotions_BridgeLemma_val_iff
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open Formalism.MainNotions.S.Loc Formalism.MainNotions.BridgeLemma ValuativeRel IsDedekindDomain NumberField Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution : RingHom.ker (redMap A) = p.asIdeal := by
  ext a
  rw [RingHom.mem_ker]
  show (have := A.lf; IsLocalRing.residue 𝒪[A.Fp] (intMap A a) = 0) ↔ _
  rw [res_eq_zero_iff, intMap_coe]
  constructor
  · intro h
    by_contra ha
    rw [vFp_eq_one A _ (val_eq_one a ha)] at h
    exact lt_irrefl _ h
  · intro ha
    have h1 : p.valuation F (a : F) < 1 := (p.valuation_lt_one_iff_mem a).2 ha
    by_contra h
    have h2 : valuation A.Fp (A.ιF 1) ≤ valuation A.Fp (A.ιF (a : F)) := by
      rw [map_one, map_one]; exact not_lt.1 h
    have h3 := (val_iff A 1 (a : F)).1 h2
    rw [map_one] at h3
    exact absurd h1 (not_lt.2 h3)
end Formalism.MainNotions.SchurRelationsDiscreteSeries
