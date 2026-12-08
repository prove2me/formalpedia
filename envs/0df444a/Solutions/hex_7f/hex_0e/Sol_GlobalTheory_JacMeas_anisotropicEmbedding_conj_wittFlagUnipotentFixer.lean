-- Prove2me | solution 1 for GlobalTheory.JacMeas.anisotropicEmbedding_conj_wittFlagUnipotentFixer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:12:18.626448+00:00
-- url     : https://prove2.me/submissions/3ef3d255-f988-40f3-beb4-9c9aa18d5188

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_80.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicProjectionUnitaryInvEq
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
import Definitions.hex_e8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiMeasureUnitriangularCoordinates
import Theorems.hex_49.hex_88.Thm_GlobalTheory_MixPer_flag_jacobi_structure
import Theorems.hex_45.hex_ea.Thm_GlobalTheory_MixPer_wittSmallGroupEmbedding_mem_pointwiseStabilizerIsotropic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.JacMeas
open GlobalTheory.SemiHaar
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.JacMeas
theorem _root_.solution (n : GA D S) (hn : n ∈ radX d) (h : GA D S₀) : d.emb0 h * n * (d.emb0 h)⁻¹ ∈ radX d :=
  ⟨(flag_jacobi_structure D S S₀ ρ d).2.2.2.2.1 n hn.1 h,
    (stabX d).mul_mem ((stabX d).mul_mem (wittSmallGroupEmbedding_mem_pointwiseStabilizerIsotropic d h) hn.2) ((stabX d).inv_mem (wittSmallGroupEmbedding_mem_pointwiseStabilizerIsotropic d h))⟩
end GlobalTheory.JacMeas
