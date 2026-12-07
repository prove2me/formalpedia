-- Prove2me | solution 1 for GlobalTheory.SWLink.LeviChart.siegel_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:53.510371+00:00
-- url     : https://prove2.me/submissions/e300a9fd-f589-4321-8a07-b97fa24a1a38

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviChartBlockDiagonalAdjoint
import Theorems.hex_73.hex_01.Thm_GlobalTheory_SWLink_LeviChart_exists_blockMatrixTwoByTwoFin_eq
import Theorems.hex_38.hex_09.Thm_GlobalTheory_SWLink_LeviChart_diag_blocks
import Theorems.hex_68.hex_b1.Thm_GlobalTheory_SWLink_LeviChart_anti_blocks
import Theorems.hex_dd.hex_a4.Thm_GlobalTheory_SWLink_LeviChart_adj_mul_eq_one
import Theorems.hex_14.hex_d7.Thm_GlobalTheory_SWLink_LeviChart_rat_witt
import Theorems.hex_5f.hex_96.Thm_GlobalTheory_DiscSpec_IsSpehOf_mul_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_19.hex_65.Thm_GlobalTheory_SWLink_IsChartW_mul_eq
import Theorems.hex_40.hex_83.Thm_GlobalTheory_SWLink_eq_zero_of_add_self
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.LeviChart
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model
variable {D : D7} {n : ℕ}
variable {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E} {T : GL (Fin (n + n)) D.host.E} {κ : UD D J₂ ≃* G D n}
  {J : Matrix (Fin n) (Fin n) D.host.E}
namespace GlobalTheory.SWLink.LeviChart
theorem _root_.solution (hκ : IsChartW T κ) (hT : IsWittBasis D.sp.cm.sig J 1 T) {g : UD D J₂}
    (hk : KeepsDiag finSumFinEquiv (umat g)) : ∃ b d : Mx D n n,
      mat (κ g) = blk4 (leviMat finSumFinEquiv (umat g)) b 0 d ∧ adj (leviMat finSumFinEquiv (umat g)) * d = 1 ∧
      ((∀ w ∈ antiSub (AE D) finSumFinEquiv, umat g *ᵥ w ∈ antiSub (AE D) finSumFinEquiv) → b = 0) := by
  obtain ⟨Z, Z', hZ, hT⟩ := rat_witt hT
  obtain ⟨a, b, c, d, h⟩ := exists_blockMatrixTwoByTwoFin_eq (mat (κ g))
  have h1 := hκ.mul_eq g
  rw [hT, h] at h1
  have h2 : ∀ z : Mx D n n, z + z = 0 → z = 0 := fun z hz => eq_zero_of_add_self hz
  obtain ⟨hc, ha⟩ := diag_blocks (R := AE D) h2 hZ h1 hk
  have h3 := anti_blocks (R := AE D) h2 h1
  rw [hc, ha] at h
  exact ⟨b, d, h, adj_mul_eq_one h, h3⟩
end GlobalTheory.SWLink.LeviChart
