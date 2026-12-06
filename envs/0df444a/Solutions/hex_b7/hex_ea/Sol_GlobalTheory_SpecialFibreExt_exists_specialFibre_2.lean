-- Prove2me | solution 2 for GlobalTheory.SpecialFibreExt.exists_specialFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:52:57.179281+00:00
-- url     : https://prove2.me/submissions/eef45bed-a621-422e-9063-17590cc9939b

import Mathlib
import Definitions.hex_16.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_PsJetEqToJetOfNonempty
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeConclusionIff
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_74.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsoIffAt
import Definitions.hex_b2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleOfGenericIso
import Definitions.hex_ad.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsExtBaseChange
import Theorems.hex_09.hex_be.Thm_GlobalTheory_SpecialFibreExt_exists_fib
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_CubeFib_CubeSer_isUnit
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.Pj Formalism.L2.FormalSeriesBounds
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpecialFibreExt
namespace GlobalTheory.SpecialFibreExt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (T : CDVR) (t : SAB H (Sp T.V)) (P : PELUnif (maximalIdeal T.V) t) (k : Type) [Field k] (r : T.V →+* k), IsLocalHom r → ∃ (φ : Fib k) (m : CubeMap φ.G t.G), IsGrpPullback φ.G t.G (spMap r) m.F ∧ m.e = spMap r ∧ m.IsPullCubical φ.cub t.cub := by
  intro E _ _ _ H T t P k _ r hr
  have h₀ : ∀ a ∈ maximalIdeal T.V ^ (0 + 1), r a = 0 := fun a ha => by
    rw [zero_add, pow_one] at ha
    by_contra h
    exact ha (hr.map_nonunit a (Ne.isUnit h))
  have hs : spMap (Ideal.Quotient.lift _ r h₀) ≫ thick T.V (maximalIdeal T.V) 0 = spMap r := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  obtain ⟨φ, m, h₁, h₂, h₃⟩ := exists_fib P.U.toUnifPre 0 (spMap (Ideal.Quotient.lift _ r h₀))
  refine ⟨φ, m, h₁.congr hs rfl, h₂.trans hs, ?_⟩
  have key : ∀ (M : RigLB t.G) (c : CubicalStr t.G M), M = t.PP → HEq c t.cub → m.IsPullCubical φ.cub c →
      m.IsPullCubical φ.cub t.cub := by
    rintro M c rfl h h'
    exact eq_of_heq h ▸ h'
  exact key _ _ P.bundle (PelUnifCompare.cubG_heq P) h₃
end GlobalTheory.SpecialFibreExt
