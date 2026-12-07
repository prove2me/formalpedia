-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_isArithFrobAt_galRestrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:54:54.633892+00:00
-- url     : https://prove2.me/submissions/dcbd50a3-4049-43e2-961b-dc4495fc0f99

import Mathlib
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Theorems.hex_7d.hex_28.Thm_GroundTheory_Global_IsArithFrobAt_restrictNormalHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {H L : IntermediateField K ℂ} [NumberField H]
    [NumberField L] [IsGalois K H] [IsGalois K L] (h : H ≤ L) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] (σ : L ≃ₐ[K] L)
    (hσ : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    ∃ w' : HeightOneSpectrum (𝓞 H), w'.asIdeal.LiesOver v.asIdeal ∧
      IsArithFrobAt (𝓞 K) (galRestrict h σ) w'.asIdeal := by
  letI : Algebra H L := (inclusion h).toAlgebra
  haveI : IsScalarTower K H L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨HeightOneSpectrum.under (𝓞 H) w, ?_, ?_⟩
  · have : w.asIdeal.LiesOver (HeightOneSpectrum.under (𝓞 H) w).asIdeal :=
      ⟨by rw [HeightOneSpectrum.under_asIdeal]⟩
    exact Ideal.LiesOver.tower_bot w.asIdeal _ v.asIdeal
  · rw [HeightOneSpectrum.under_asIdeal]
    exact IsArithFrobAt.restrictNormalHom (F := H) hσ
end GroundTheory.Global.Elliptic
