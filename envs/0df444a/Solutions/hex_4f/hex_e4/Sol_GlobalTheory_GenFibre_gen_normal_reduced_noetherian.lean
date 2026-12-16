-- Prove2me | solution 1 for GlobalTheory.GenFibre.gen_normal_reduced_noetherian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:22:42.013861+00:00
-- url     : https://prove2.me/submissions/75aaeb80-05ea-458e-901a-803c058f658f

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesExist
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusOpenFamilyOverLevel
import Definitions.hex_94.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsLocallyNoetherianOfIsQProjOver
import Definitions.hex_6e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFiberNormalReduced
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9f.hex_40.Thm_GlobalTheory_AbelianLocusNormalisation_isNormalScheme_of_open
import Theorems.hex_b2.hex_f1.Thm_GlobalTheory_AbelianLocusNormalisation_isReduced_of_normal
import Theorems.hex_d9.hex_94.Thm_GlobalTheory_BaseTransition_isReduced_of_normal
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_09.hex_f5.Thm_GlobalTheory_TopOfFamily_isReduced_of_normal
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_a6.hex_78.Thm_GlobalTheory_ZM_isLocallyNoetherian_of_isQProjOver
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GenFibre
namespace GlobalTheory.GenFibre
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)),
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme (gen Y) ∧ IsReduced (gen Y) ∧ IsLocallyNoetherian (gen Y) := by
  intro E _ _ _ H D l Xo c Y
  have hn : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme (gen Y) :=
    GlobalTheory.AbelianLocusNormalisation.isNormalScheme_of_open (genι Y) Y.normal
  refine ⟨hn, GlobalTheory.AbelianLocusNormalisation.isReduced_of_normal hn, ?_⟩
  have hq : IsQProjOver Y.s := by
    obtain ⟨N, i, hi, hs⟩ := Y.proj
    exact ⟨N, i, inferInstance, inferInstance, hs⟩
  have : IsLocallyNoetherian Y.X := GlobalTheory.ZM.isLocallyNoetherian_of_isQProjOver hq
  exact isLocallyNoetherian_of_isOpenImmersion (genι Y)
end GlobalTheory.GenFibre
