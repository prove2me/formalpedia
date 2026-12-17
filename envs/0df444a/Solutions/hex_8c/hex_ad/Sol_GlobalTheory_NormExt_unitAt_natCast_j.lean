-- Prove2me | solution 1 for GlobalTheory.NormExt.unitAt_natCast_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:17:32.734329+00:00
-- url     : https://prove2.me/submissions/77b583c0-f150-4e5a-a015-801bb9cec01c

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_d2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormShiftRationalMultipleLog
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointClosureExtension
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRational
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_be.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndex
import Definitions.hex_53.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBound
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e8.hex_ab.Thm_GlobalTheory_CoverNorm_Isom_asIdeal_p_j
import Theorems.hex_30.hex_96.Thm_GlobalTheory_Mean4O_Cover_RegOverP_isUnit_natCast_stalk_iff
import Theorems.hex_93.hex_17.Thm_GlobalTheory_TrueGeo_SmallSec_asIdeal_p_j
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormExt
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.NormExt
theorem _root_.solution (V : Cover Y) (x : V.G) {n : ℕ} (hn : n ≠ 0) :
    UnitAt (V.j x) (n : V.X.functionField) := by
  refine ⟨(n : V.X.presheaf.stalk (V.j x)), ?_, map_natCast _ n⟩
  rw [Cover.RegOverP.isUnit_natCast_stalk_iff, Isom.asIdeal_p_j, Ideal.mem_bot]
  exact_mod_cast hn
end GlobalTheory.NormExt
