-- Prove2me | solution 1 for GroundTheory.Global.multiplicity_artinConductorIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:41:29.647987+00:00
-- url     : https://prove2.me/submissions/67a5b979-8371-43a8-bc33-add803380289

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Theorems.hex_65.hex_63.Thm_GroundTheory_Global_finite_support_artinExponent
import Theorems.hex_e4.hex_7e.Thm_GroundTheory_Global_multiplicity_finprod_asIdeal_pow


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
omit [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution [IsGalois K L] {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ Gal(L/K) W) (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal (artinConductorIdeal σ) = artinExponent v σ :=
  multiplicity_finprod_asIdeal_pow (finite_support_artinExponent K σ) v
end GroundTheory.Global
