-- Prove2me | solution 1 for LevelTowerAlt.MuLocal.gramAt_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:57:19.924892+00:00
-- url     : https://prove2.me/submissions/3b896b9f-d394-4df8-aa3d-d8953d6e3991

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
import Definitions.hex_c8.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PWedgeTransition
import Definitions.hex_9a.hex_8f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MuFrameNormLine
import Theorems.hex_0d.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_conj_mem_Xo
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_de.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_conj_1bb35cf6a624
import Theorems.hex_49.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_isValueAt_d42d141c0dc7
import Theorems.hex_d9.hex_67.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_exists_coeff_5bd353deb38a
import Theorems.hex_47.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_inFrameDomain_conj_1d8741e27935
import Theorems.hex_d5.hex_50.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_of_isFrameOver_1fe9b1f02d47
import Theorems.hex_96.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80
import Theorems.hex_9f.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_gramAt_eq_9d4b258c418d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.MuLocal
open MvPolynomial GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.WedgeTransition
open scoped ComplexOrder
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
namespace LevelTowerAlt.MuLocal
theorem _root_.solution (τ : Ψ) {z : (Σ k, J k) → ℂ} (hz : z ∈ D.Xo) {c : (k : K) → J k} {f : Ω}
    {b : Fin D.N → W τ} (hb : IsFrameOver D.y (D.W τ) c f b) (hd : InFrameDomain D.y c f z) :
    gramAt (D.h τ) b (conjVec z) = (gramAt (D.h τ) b z).map (starRingEnd ℂ) := by
  obtain ⟨l, hl⟩ := (D.h τ).cover z hz
  obtain ⟨T, hT, hTe⟩ := HermMetricEq.exists_coeff ((D.h τ).isFrame l) hz.1 hl
    (HermMetricEq.isFrameAt_of_isFrameOver hb hz.1 hd).1
  have hTz : ∀ p q, IndefiniteRowSideFullHecke.LowerBoundFree.IsValueAt D.y (T p q) z (HermMetricEq.valM D.y T z p q) :=
    fun p q => (hT p q).isValueAt hz.1
  rw [MuLineNormEq.gramAt_eq D τ (SncPiece.conj_mem_Xo D hz) l (HermMetricEq.inFrameDomain_conj hl) hTe
      (Sz := (HermMetricEq.valM D.y T z).map (starRingEnd ℂ))
      (fun p q => HermMetricEq.isValueAt_iff.2 (hTz p q).conj),
    MuLineNormEq.gramAt_eq D τ hz l hl hTe (fun p q => HermMetricEq.isValueAt_iff.2 (hTz p q)),
    (D.h τ).conj l z hz hl, Matrix.map_mul, Matrix.map_mul]
  rfl
end LevelTowerAlt.MuLocal
