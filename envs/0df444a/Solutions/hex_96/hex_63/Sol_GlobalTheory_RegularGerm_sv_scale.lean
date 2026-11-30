-- Prove2me | solution 1 for GlobalTheory.RegularGerm.sv_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:23:55.643134+00:00
-- url     : https://prove2.me/submissions/a97278d5-fde2-4652-97db-5f78080ea608

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FrameTieHolds
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_9f.hex_11.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDVal
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_50.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScale
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
namespace GlobalTheory.RegularGerm
theorem _root_.solution {n : ℤ} {T : Over X} {s s' : LB.Sec (LPow t.G t.PP.L n T)} {c : Γ(T.left, ⊤)}
    (h : ∀ j, s'.f j = liftFun t.G _ c * s.f j) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ t.G).left) (z : Z) {J}
    (hJ : Good t.PP.L z J) : sv t s' r z J = gs (r ≫ (fst T t.G).left) z ⊤ c * sv t s r z J := by
  have hm := hJ.mem (fun _ : Fin 1 => (snd T t.G).left) r
  exact (congrArg (gs r z _) (h _)).trans ((gs_mul r z _ hm _ _).trans (congrArg₂ (· * ·)
    ((gs_res r z le_top hm _).trans (gs_pull r (fst T t.G).left z ⊤ trivial c)) rfl))
end GlobalTheory.RegularGerm
