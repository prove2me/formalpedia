-- Prove2me | solution 1 for PositivityTheory.Xgn.A_s_pullback.classList_join_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:43:05.083151+00:00
-- url     : https://prove2.me/submissions/f54357c3-4f67-44ba-ae5e-b35d08df5245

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
theorem _root_.solution {K K' : Type} {N : ℕ} (x x' : Fin N → K → ℤ) (μ : (Fin N ⊕ Fin N) →₀ ℕ)
    (Q : List (K → ℤ)) :
    (classList (Sum.elim (fun i => joinDeg (K' := K') (x i)) (fun i => joinDeg (x' i))) μ ++
      Q.map joinDeg).Perm ((classList (Sum.elim x x') μ ++ Q).map (pullDeg (K' := K'))) := by
  rw [List.map_append]
  refine List.Perm.append ?_ (List.Perm.refl _)
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe]
  simp only [classList, Multiset.coe_toList, Multiset.map_map]
  refine Multiset.map_congr rfl fun s _ => ?_
  rcases s with s | s <;> rfl
end PositivityTheory.Xgn.A_s_pullback
