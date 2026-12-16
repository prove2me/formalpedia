-- Prove2me | solution 1 for GlobalTheory.Mum.IntFam.exists_lead_of_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:18.799326+00:00
-- url     : https://prove2.me/submissions/36f211ef-5a6e-4cdd-955f-b145f0e01433

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_1f.hex_7c.Thm_GlobalTheory_ThetaSectionTest_exists_isTheta_of_dvr
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_a5.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_injective_of_flat_surj
import Theorems.hex_61.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_integral_exp
import Theorems.hex_70.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_leading_expansion_term_ne_zero
import Theorems.hex_b0.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_nonzero_of_isTheta
import Theorems.hex_03.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_terms_vanish
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
attribute [instance] Trait.grp Trait.comm
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
namespace GlobalTheory.Mum
namespace IntFam
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {D : DegData V (maximalIdeal V)} {A : PolAV (Sp (FractionRing V))} {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G]
    (U : Unif (maximalIdeal V) D A G) :
    ∃ F : IntFam (maximalIdeal V) D.toPre 1, F.Lead 0 (F.f 0) ∧ ¬ VanMod (maximalIdeal V) (F.f 0) 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨ϑ, hϑ, -⟩ := GlobalTheory.ThetaSectionTest.exists_isTheta_of_dvr GlobalTheory.allSixLaws.1 V D A G U
  obtain ⟨F, g, -, x, f⟩ := integral_exp rfl U ϑ
  have hv := terms_vanish hϖ rfl F g f
  have h1 : Out.scal (DegPre.BF D.toPre (FractionRing V)).hom (1 : V) = 1 := by unfold Out.scal; rw [map_one, map_one]
  refine ⟨⟨F, g, fun α => h1 ▸ f α, fun e => ?_⟩, ⟨rfl, hv⟩, leading_expansion_term_ne_zero rfl U ϑ (nonzero_of_isTheta rfl U hϑ) g (x 0) hv⟩
  obtain ⟨S, hS, -⟩ := x e
  refine S.finite_toSet.subset fun α hα => by_contra fun h => hα fun j => ?_
  have := (U.gt e).q_flat
  have := (U.gt e).q_surj
  apply app_injective_of_flat_surj (U.gt e).q.left
  rw [map_zero]
  have h' := hS α h j
  have e' : (U.gt e).pG.left = (U.gt e).q.left ≫ pullback.fst D.toPre.P.A.hom (thick V (maximalIdeal V) e) := rfl
  rw [e', Scheme.Hom.comp_app] at h'
  exact h'
end IntFam
end GlobalTheory.Mum
