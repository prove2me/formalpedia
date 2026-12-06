-- Prove2me | solution 1 for GroundTheory.Global.artinExponent_comp_restrictNormalHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:39:32.114454+00:00
-- url     : https://prove2.me/submissions/acf4c52f-bd00-4ff0-bd94-876b0836e28e

import Mathlib
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Theorems.hex_7c.hex_4b.Thm_P2M_GroundTheory_Global_charArtinConductor_comp_restrictNormalHom__6b7c341d3068
import Theorems.hex_7e.hex_b9.Thm_GroundTheory_Global_restrictNormalHom_localToGlobal
import Theorems.hex_7d.hex_28.Thm_GroundTheory_Global_IsArithFrobAt_restrictNormalHom
import Theorems.hex_4d.hex_44.Thm_GroundTheory_Global_natCast_artinExponent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
variable {K F L : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Field L]
  [NumberField L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
variable [IsGalois K F] [IsGalois K L]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (ρ : Representation ℂ Gal(F/K) V) :
    artinExponent v (ρ.comp (AlgEquiv.restrictNormalHom F : Gal(L/K) →* Gal(F/K))) =
      artinExponent v ρ := by
  let w := placeAbove (L := L) v
  let u : HeightOneSpectrum (𝓞 F) := HeightOneSpectrum.under (𝓞 F) w
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have : u.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot w.asIdeal u.asIdeal v.asIdeal
  have := isScalarTower_adicCompletion v u w
  apply Nat.cast_injective (R := ℂ)
  rw [natCast_artinExponent v _ w, natCast_artinExponent v ρ u,
    ← charArtinConductor_comp_restrictNormalHom' (L := w.adicCompletion L)
      (M := u.adicCompletion F)]
  congr 1
  funext T
  show ρ.character (AlgEquiv.restrictNormalHom F (localToGlobal v w T)) = _
  rw [restrictNormalHom_localToGlobal v u w]
end GroundTheory.Global
