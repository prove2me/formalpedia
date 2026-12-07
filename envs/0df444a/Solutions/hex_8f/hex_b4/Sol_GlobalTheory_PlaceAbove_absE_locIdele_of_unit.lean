-- Prove2me | solution 1 for GlobalTheory.PlaceAbove.absE_locIdele_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:57:53.407806+00:00
-- url     : https://prove2.me/submissions/9be2a810-f070-4ef8-90f1-9621fcdb1c83

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Theorems.hex_02.hex_0b.Thm_GlobalTheory_PlaceAbove_eq_one_of_isCompact
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_Doubling_continuous_absE
import Theorems.hex_33.hex_c7.Thm_GlobalTheory_LFun_continuous_locIdele
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaceAbove
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaceAbove
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (u : (w.adicCompletion E)ˣ)
    (hu : (u : w.adicCompletion E) ∈ w.adicCompletionIntegers E)
    (hu' : ((u⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) ∈ w.adicCompletionIntegers E) :
    absE F E (locIdele F w u) = 1 := by
  let S : Submonoid (w.adicCompletion E) := (w.adicCompletionIntegers E).toSubring.toSubmonoid
  have hS : IsCompact (S : Set (w.adicCompletion E)) :=
    isCompact_iff_compactSpace.2 (GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers E w)
  exact eq_one_of_isCompact ((absE F E).comp (locIdele F w))
    (GlobalTheory.Doubling.continuous_absE.comp (continuous_locIdele w)) S.units (Submonoid.units_isCompact hS)
    ((Submonoid.mem_units_iff _ _).2 ⟨hu, hu'⟩)
end GlobalTheory.PlaceAbove
