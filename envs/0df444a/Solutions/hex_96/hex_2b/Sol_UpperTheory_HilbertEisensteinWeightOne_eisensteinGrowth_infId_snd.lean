-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.infId_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T14:10:25.588714+00:00
-- url     : https://prove2.me/submissions/65a5bf58-2d54-464b-ab79-84d3f9612c22

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_e4.hex_07.Def_GroundTheory_IdeleRoots_ClassicalIdeles_FinOrdValGenProof
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_91.hex_11.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IdeleModuleInfIdDetLe
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
theorem _root_.solution (d : (UpperTheory.V.TR.Rinf F)ˣ) :
    ((UpperTheory.V.TR.infId F d : Ideles F) : Ad F).2 = 1 := by
  change (1 : Af F) - 0 + 0 = 1
  rw [sub_zero, add_zero]
end UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
