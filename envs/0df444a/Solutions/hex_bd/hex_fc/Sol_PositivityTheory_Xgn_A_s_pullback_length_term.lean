-- Prove2me | solution 1 for PositivityTheory.Xgn.A_s_pullback.length_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T03:47:31.777892+00:00
-- url     : https://prove2.me/submissions/d963d5e9-a897-46e0-9746-f7bbf5efd5b1

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorJoinPullback
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_0c.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PConeTrdegFnField
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
import Definitions.hex_50.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiProjectivePrimeIntersectionStatement
import Definitions.hex_0a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FieldExtensionIntersectionInvarianceStatement
import Definitions.hex_28.hex_ea.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSPullback
import Theorems.hex_04.hex_12.Thm_PositivityTheory_Xgn_A_s_pullback_length_classList
import Theorems.hex_9e.hex_b8.Thm_PositivityTheory_Xgn_A_s_pullback_expansion_zero
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mcIdeal joinCoord bcCoord pullDeg liftVar fnField modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_s_pullback
namespace PositivityTheory.Xgn.A_s_pullback
theorem _root_.solution {K : Type} {N m n : ℕ} {G : MvPolynomial (Fin N) ℤ} (hG : G.IsHomogeneous m)
    {Gs : Fin N → MvPolynomial (Fin N ⊕ Fin N) ℤ} (h : IsPairExpansion m G Gs)
    {Q : List (K → ℤ)} (hQ : Q.length + m = n + 1) (cls : Fin N ⊕ Fin N → K → ℤ) (i : Fin N)
    {μ : (Fin N ⊕ Fin N) →₀ ℕ} (hμ : μ ∈ (Gs i).support) :
    (classList cls μ ++ Q).length = n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [expansion_zero hG h i] at hμ
    simp at hμ
  · rw [List.length_append, length_classList cls (h.homogeneous i) hμ]
    omega
end PositivityTheory.Xgn.A_s_pullback
