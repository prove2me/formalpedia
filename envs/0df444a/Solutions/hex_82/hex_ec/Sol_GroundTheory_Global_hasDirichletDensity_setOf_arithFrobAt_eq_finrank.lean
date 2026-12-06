-- Prove2me | solution 1 for GroundTheory.Global.hasDirichletDensity_setOf_arithFrobAt_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:28:22.904635+00:00
-- url     : https://prove2.me/submissions/86bb6617-d99a-4c5a-9753-4cde2ce4dddf

import Mathlib
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Theorems.hex_b4.hex_02.Thm_GroundTheory_Global_hasDirichletDensity_setOf_arithFrobAt_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set GroundTheory.LocalField
open scoped WithZero
open GroundTheory GroundTheory.Global
open IdeleGroup SemiLocal ValuativeRel
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative Gal(L/K)]
attribute [local instance] galCommGroup
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) :
    {v : HeightOneSpectrum (𝓞 K) | ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = σ}.HasDirichletDensity
      (1 / Module.finrank K L) := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact hasDirichletDensity_setOf_arithFrobAt_eq σ
end GroundTheory.Global
