-- Prove2me | solution 1 for GroundTheory.Global.artinExponent_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:44:44.370787+00:00
-- url     : https://prove2.me/submissions/b9062207-2f8c-4df9-98ac-18cb06fcd212

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Theorems.hex_64.hex_f8.Thm_GroundTheory_Global_natCast_artinExponent_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
variable (H : Subgroup Gal(L/K)) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ Gal(L/fixedField H) V)
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    artinExponent v (ρ.ind (AlgEquiv.restrictScalarsHom K)) =
      ∑ u : SemiLocal.PlacesOver (fixedField H) v, u.1.asIdeal.inertiaDeg (𝓞 K) *
        (differentExponent (v.adicCompletion K) (u.1.adicCompletion (fixedField H)) * finrank ℂ V +
          artinExponent u.1 ρ) := by
  apply Nat.cast_injective (R := ℂ)
  rw [natCast_artinExponent_ind]
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← inertiaDeg_integer v u.1]
end GroundTheory.Global
