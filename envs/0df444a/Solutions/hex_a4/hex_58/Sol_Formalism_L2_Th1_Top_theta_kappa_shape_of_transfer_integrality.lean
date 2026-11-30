-- Prove2me | solution 1 for Formalism.L2.Th1.Top.theta_kappa_shape_of_transfer_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:26:28.463079+00:00
-- url     : https://prove2.me/submissions/9f83bfe2-64ac-4752-86b0-099da3614653

import Definitions.hex_a3.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelConditionEquivalent
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Definitions.hex_f1.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OrthogonalShapeOneLetter
import Definitions.hex_d3.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_FourthPowerStandardLattice
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_4a.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaKappaShapeOfTransferIntegrality
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_0f.hex_8a.Thm_Formalism_L2_Th1_H_quadraticSemicharacters_of_fact
import Theorems.hex_36.hex_b1.Thm_Formalism_L2_Th1_Top_ConjugatePartitionShape_cc_ph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4
  LocalStandard KappaExists TransInt)
open AlgebraicValuationTrichotomy
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hT : TransIntLT) : uniformGaussModelConditionEquivalent := by
  intro hL hκ a₀ b₀ c₀ dK ha hdK lam hlam hok n _ _ h Λ g₀ hLat
  obtain ⟨κ, hκ0, hκa, hκn, hrest⟩ := Formalism.L2.Th1.H.quadraticSemicharacters_of_fact hL hκ a₀ b₀ c₀ dK ha hdK lam hlam hok n h Λ g₀
    hLat.1 hLat.2.1 hLat.2.2.1 hLat.2.2.2.1 hLat.2.2.2.2
  refine ⟨κ, hκ0, hκa, hκn, ?_⟩
  intro θ hθ htens l _ hl ι
  obtain ⟨g₁, hI, hidx, -, -, hsh⟩ := hrest θ hθ htens l ι
  refine ⟨g₁, hI, hidx, ?_⟩
  intro g2 g3 ε s2 hN hg2 hg3 hD hε hth t N hN0 hlN ht σ γ B' hF
  have hH := Formalism.L2.Th1.F.homogeneity (Formalism.L2.Th1.F.cmPair a₀ b₀ dK ha hdK) lam hlam
  have hω : lam * (a₀ : ℂ) ∈ (cmL a₀ b₀ dK ha hdK lam hlam).lattice := by
    unfold cmL
    rw [hH.1, inv_mul_cancel_left₀ hlam]
    exact (Formalism.L2.Th1.F.cmPair a₀ b₀ dK ha hdK).ω₁_mem_lattice
  have hω2 : lam * (a₀ : ℂ) / 2 ∉ (cmL a₀ b₀ dK ha hdK lam hlam).lattice := by
    unfold cmL
    rw [hH.1, mul_div_assoc, inv_mul_cancel_left₀ hlam]
    exact (Formalism.L2.Th1.F.cmPair a₀ b₀ dK ha hdK).ω₁_div_two_notMem_lattice
  exact hsh (lgF ℂ_[l] l) (expF ℂ_[l] l) (phL l g2 g3 s2 ε)
    (BrC.logPair (by omega)) (ConjugatePartitionShape.cc_ph l (by omega) g2 g3 s2 ε)
    (hT l hl _ ι g2 g3 ε s2 hN hg2 hg3 hD hε hth (lam * a₀) hω hω2)
    t N hN0 hlN ht (MaximalUnramifiedExtension l) (MaximalUnramifiedExtension l).subtype γ B' hF.2
end Formalism.L2.Th1.Top
