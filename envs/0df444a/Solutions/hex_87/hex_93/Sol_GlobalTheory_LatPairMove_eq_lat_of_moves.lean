-- Prove2me | solution 1 for GlobalTheory.LatPairMove.eq_lat_of_moves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T12:51:29.406689+00:00
-- url     : https://prove2.me/submissions/10e773a2-0ae0-4b47-b444-492e999abdb2

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_ce.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionMovesByTranslatePair
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_ed.hex_9b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_mem_lat
import Theorems.hex_bb.hex_52.Thm_Formalism_L2_Ker_Seam_mem_lat
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_HyperbolicCusp_mem_lat
import Theorems.hex_26.hex_6f.Thm_GlobalTheory_NormSum_AdLattice_mem_lat
import Theorems.hex_9c.hex_23.Thm_GlobalTheory_Proof_boxSum_ne_zero_invariant_affineChange_mem_lat
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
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
open GlobalTheory GlobalTheory.LatPairMove
variable {D : D7}
namespace GlobalTheory.LatPairMove
theorem _root_.solution (V : HSp D) (g : GA D V) (N : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (hN : Moves V rfl g N) : N = GlobalTheory.NormSum.AdLattice.lat (finGL V g) := by
  ext x
  rw [GlobalTheory.NormSum.AdLattice.mem_lat, hN x]
  rfl
end GlobalTheory.LatPairMove
