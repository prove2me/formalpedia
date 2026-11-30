-- Prove2me | solution 1 for GlobalTheory.RegularGerm.isGerm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:24:50.959306+00:00
-- url     : https://prove2.me/submissions/80d4fc5d-cf62-486a-9809-686644211834

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FrameTieHolds
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_9f.hex_11.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDVal
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_50.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScale
import Theorems.hex_c7.hex_f2.Thm_GlobalTheory_RegularGerm_psJet_smul
import Theorems.hex_ae.hex_24.Thm_P2M_GlobalTheory_RegularGerm_gs_spMap_to__55b452829e56
import Theorems.hex_96.hex_63.Thm_GlobalTheory_RegularGerm_sv_scale
import Theorems.hex_e7.hex_aa.Thm_GlobalTheory_RegularGerm_jetPt_fst
import Theorems.hex_98.hex_fb.Thm_GlobalTheory_RegularGerm_sv_of_isGerm
import Theorems.hex_18.hex_c2.Thm_GlobalTheory_RegularGerm_isGerm_of_sv
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} {t : SAB H X}
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X} {d : ℕ}
variable {x : ∀ m, jOG x0 d m 1 ⟶ t.G} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {e : ∀ m, FrTyG t x0 d x m} {wP : PrimTyG t} {k : ℕ} {s : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))}
  {f : MvPowerSeries (Fin 1 × Fin d) S}
namespace GlobalTheory.RegularGerm
theorem _root_.solution {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {κ : Type} [Fintype κ]
    {tg : κ → (Sp (DualNumber S) ⟶ t.G.left)} {uvec : κ → Fin d → S} (hc : IsChartG t x0 d F act tg uvec x)
    (hP : wP.IsGen) (hg : ∀ m, (e m).IsGen) {s' : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))} {a : S}
    (hs : ∀ j, s'.f j = liftFun t.G _ (T := Over.mk x0) (toΓ S a) * s.f j) (h : IsGermG t x0 d x act e wP k s f) :
    IsGermG t x0 d x act e wP k s' (a • f) := by
  refine isGerm_of_sv hc hP hg fun m z J hJ => ?_
  refine (sv_scale hs _ z hJ).trans ?_
  rw [sv_of_isGerm h m (𝟙 _) z hJ, Category.assoc, jetPt_fst, psJet_smul, map_mul, ← _root_.mul_assoc]
  refine congrArg₂ (· * ·) ?_ rfl
  exact (congrArg₂ (· * ·) (gs_spMap_toΓ _ _ z a) rfl).trans (gs_mul _ z ⊤ trivial _ _).symm
end GlobalTheory.RegularGerm
