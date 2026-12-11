-- Prove2me | solution 1 for GlobalTheory.AdForm.RatMove.moves_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:00:40.770486+00:00
-- url     : https://prove2.me/submissions/21aed946-99f9-4942-8963-63bb368f4fb7

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_7a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairAlongChainStatement
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLaws
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveRationalInvariant
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ed.hex_9b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_mem_lat
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bb.hex_52.Thm_Formalism_L2_Ker_Seam_mem_lat
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_HyperbolicCusp_mem_lat
import Theorems.hex_26.hex_6f.Thm_GlobalTheory_NormSum_AdLattice_mem_lat
import Theorems.hex_9c.hex_23.Thm_GlobalTheory_Proof_boxSum_ne_zero_invariant_affineChange_mem_lat
import Theorems.hex_e0.hex_ce.Thm_PI_Residue_mem_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.RatMove
variable {D : D7}
namespace GlobalTheory.AdForm.RatMove
theorem _root_.solution (V : HSp D) (g : GA D V) (N : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) :
    Moves V rfl g N ↔ N = GlobalTheory.NormSum.AdLattice.lat (finG V g) := by
  rw [Submodule.ext_iff]
  refine forall_congr' fun x => iff_congr Iff.rfl ?_
  rw [GlobalTheory.NormSum.AdLattice.mem_lat, ← map_inv]
  rfl
end GlobalTheory.AdForm.RatMove
