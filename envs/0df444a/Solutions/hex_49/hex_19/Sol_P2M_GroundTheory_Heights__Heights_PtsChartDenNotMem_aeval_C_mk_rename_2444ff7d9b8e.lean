-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_aeval_C_mk_rename_2444ff7d9b8e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:09:46.5705+00:00
-- url     : https://prove2.me/submissions/8cd91139-b7bc-48c9-85fd-c90c40bc692f

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.PtsChartDenNotMem
theorem _root_.solution (J : Ideal (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ))
    (f : MvPolynomial (Σ k, ι k) ℂ) :
    aeval (fun q => (C (Ideal.Quotient.mk J (X (PtsSegreChart.coordEquiv q))) :
      MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J))) f =
      C (Ideal.Quotient.mk J (rename PtsSegreChart.coordEquiv f)) := by
  have : (aeval fun q => (C (Ideal.Quotient.mk J (X (PtsSegreChart.coordEquiv q))) :
      MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J))) =
      (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)
        (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J))).comp
        ((Ideal.Quotient.mkₐ ℂ J).comp (rename PtsSegreChart.coordEquiv)) := by
    apply MvPolynomial.algHom_ext
    intro q
    simp [MvPolynomial.algebraMap_eq]
  rw [this]
  simp [MvPolynomial.algebraMap_eq]
end GroundTheory.Heights₂.Heights.PtsChartDenNotMem
