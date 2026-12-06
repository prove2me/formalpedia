-- Prove2me | solution 2 for GlobalTheory.AutMult.Model.mCuspT_one_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:01.588823+00:00
-- url     : https://prove2.me/submissions/4310e208-1c96-4be3-ae8f-1c9bffa61097

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Theorems.hex_02.hex_30.Thm_GlobalTheory_AutMult_Model_multTensor_one
import Theorems.hex_76.hex_2d.Thm_GlobalTheory_AutMult_Model_mCusp_one_of_iso
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_aa.hex_df.Thm_GlobalTheory_AutMult_toInf_mul_toFin
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {χ : GA D V →* Circle}
namespace GlobalTheory.AutMult.Model
theorem _root_.solution (h : 0 < wittIndex V) : mCuspT V μ (Representation.trivial ℂ (GfC V) ℂ) (charRep 1) = 0 :=
  (multTensor_one (GfC V).subtype (GinfC V).subtype (fun g => ⟨toInf V g, toFin V g, toInf_mul_toFin g⟩) _ _).trans (mCusp_one_of_iso μ h)
end GlobalTheory.AutMult.Model
