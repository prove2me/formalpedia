-- Prove2me | solution 1 for GlobalTheory.GlobalAllLevels.exists_sys_global_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:45:48.745264+00:00
-- url     : https://prove2.me/submissions/8af87d70-3dbb-4227-82db-c32948c47697

import Mathlib
import Definitions.hex_0c.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostRootComplexEqPmSqrt
import Definitions.hex_10.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelDominatedOfMapToBaseModel
import Definitions.hex_f3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlobalModelOfLocalModels
import Definitions.hex_72.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTransitionMapRaisedModels
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_c0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNormalModelAboveFiniteCover
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModelBaseChangeOverring
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_59.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSysGlobalModels
import Theorems.hex_5b.hex_13.Thm_GlobalTheory_GlobalAllLevels_dominates_up
import Theorems.hex_68.hex_7e.Thm_GlobalTheory_GlobalAllLevels_exists_model_above
import Theorems.hex_16.hex_da.Thm_GlobalTheory_GlobalAllLevels_firstPart_dvd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e2.hex_ca.Thm_GlobalTheory_moduliScheme_levelMaps_heckePoints
import Theorems.hex_a2.hex_4f.Thm_GlobalTheory_partI_closed
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.Models GlobalTheory.Models.Domination
open GlobalTheory GlobalTheory.GlobalAllLevels
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.GlobalAllLevels
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H),
    1 ≤ Dw.p + Dw.q → ∀ Xo : ∀ l : Level H, Moduli Dw l, ∃ s : GlobalTheory.ShFam.Sys Xo,
      ∀ (l : Level H) (c : Coeff l) (hg : ∀ p : ℕ, p.Prime → l.GoodAt p),
        ∃ Ygl : Model (Xo l) c (algebraMap (𝓞 c.F) c.F), (l.A = 1 → Ygl.Descends) ∧
          ∀ (p : ℕ) (W : ValuationSubring ℂ) (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (b : 𝓞 c.F →+* c.V W),
            (∀ x, ((b x : c.V W) : c.F) = (x : c.F)) → Dominates Ygl (s.Y p W hp hW ⟨l, c, hg p hp⟩) b := by
  intro E _ _ _ H D hD Xo
  obtain ⟨Y, hY, h6⟩ := GlobalTheory.partI_closed.2 E H D hD Xo
  refine ⟨⟨Y, hY⟩, fun l c hg => ?_⟩
  by_cases hA : l.A = 1
  · obtain ⟨Z, h₁, h₂⟩ := h6 l c hg hA
    exact ⟨Z, fun _ => h₁, h₂⟩
  obtain ⟨Z₁, -, hZ₁⟩ := h6 (firstPart l) (coeffFirst c) hg rfl
  obtain ⟨hdO, -, -, hV⟩ := GlobalTheory.CoeffRings.coeff_isDedFrac E H l c
  obtain ⟨Z, r, ν, hr, hl, ⟨A⟩⟩ := exists_model_above (c₁ := coeffFirst c) (c := c) Xo
    (GlobalTheory.moduliScheme_levelMaps_heckePoints.2 E H D hD).1 (firstPart_dvd l) le_rfl (algebraMap (𝓞 c.F) c.F) Z₁
    (RingHom.id _) hdO hdO rfl
  refine ⟨Z, fun h => (hA h).elim, fun p W hp hW b hb => ?_⟩
  obtain ⟨-, π, hπ, -⟩ := (hY p W hp hW).1
  have hdV := (hV p W hp hW).1
  exact dominates_up Z₁ (Y p W hp hW ⟨firstPart l, coeffFirst c, hg p hp⟩) Z _ _ (RingHom.id _) b b (RingHom.id _)
    hdO hdV hdO hdV (RingHom.ext hb) (RingHom.ext hb) rfl rfl hr hl A (hZ₁ p W hp hW b hb)
    (hπ ⟨firstPart l, coeffFirst c, hg p hp⟩ ⟨l, c, hg p hp⟩ (firstPart_dvd l) le_rfl (RingHom.id _) fun _ => rfl)
end GlobalTheory.GlobalAllLevels
