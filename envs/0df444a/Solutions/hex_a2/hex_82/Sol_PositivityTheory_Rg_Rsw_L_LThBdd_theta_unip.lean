-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LThBdd.theta_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T06:40:37.272525+00:00
-- url     : https://prove2.me/submissions/b5534b9c-ad8b-4016-9d09-aef8caeaa949

import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolution
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_89.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalGroupLeOfGeneratorsMemStatement
import Definitions.hex_7f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstMemAndComm
import Definitions.hex_d6.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThBddA
import Theorems.hex_a4.hex_b9.Thm_GlobalTheory_CompanionTheory_ThetaInv_psi_unip_rat
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThBdd
variable {D : D7} {n : ℕ}
namespace PositivityTheory.Rg.Rsw.L.LThBdd
theorem _root_.solution {V : HSp D} {ψ χ θ μ} {ω : G D n →* Module.End ℂ (schwartzA θ V.rank n)}
    (hψ : IsCharAF D.host.F ψ) (hω : IsWeilSch ψ χ θ V μ ω)
    (g : G D n) (b : Matrix (Fin n) (Fin n) D.host.E) (hg : mat g = blk4 1 (b.map (incA D)) 0 1)
    (Φ : schwartzA θ V.rank n) :
    ∑' ξ : Matrix (Fin V.rank) (Fin n) D.host.E, (ω g Φ).1 (ξ.map (incA D)) =
      ∑' ξ : Matrix (Fin V.rank) (Fin n) D.host.E, Φ.1 (ξ.map (incA D)) := by
  refine tsum_congr fun ξ => ?_
  rw [hω.unip g (b.map (incA D)) hg Φ (ξ.map (incA D)), GlobalTheory.CompanionTheory.ThetaInv.psi_unip_rat hψ, one_mul]
end PositivityTheory.Rg.Rsw.L.LThBdd
