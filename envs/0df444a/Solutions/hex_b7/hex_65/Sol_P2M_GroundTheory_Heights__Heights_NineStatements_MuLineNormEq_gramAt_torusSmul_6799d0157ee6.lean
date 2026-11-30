-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_gramAt_torusSmul_6799d0157ee6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:42:28.610518+00:00
-- url     : https://prove2.me/submissions/e368b9b0-1a3d-47c0-aa85-07f082038aa5

import Mathlib
import Definitions.hex_4c.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuLineNormEq
import Definitions.hex_10.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameNormIndep
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_c2.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_PGramAtPosDef
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Theorems.hex_9f.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_gramAt_eq_9d4b258c418d
import Theorems.hex_92.hex_69.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_smul_91122206a473
import Theorems.hex_49.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_isValueAt_d42d141c0dc7
import Theorems.hex_d9.hex_67.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_exists_coeff_5bd353deb38a
import Theorems.hex_96.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_inFrameDomain_smul_f8681f2f9bcb
import Theorems.hex_d5.hex_50.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_of_isFrameOver_1fe9b1f02d47
import Theorems.hex_96.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
namespace GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
theorem _root_.solution (D : ComponentData II Ψ K ι Ω E) (τ : Ψ) {w : (Σ k, ι k) → ℂ} (hw : w ∈ D.Xo)
    {s : K → ℂ} (hs : ∀ k, s k ≠ 0) (hsw : torusSmul s w ∈ D.Xo) {c : (k : K) → ι k} {f : Ω}
    {b : Fin D.N → E τ} (hb : IsFrameOver D.y (D.W τ) c f b) (hdom : InFrameDomain D.y c f w) :
    LowerBoundFree.gramAt (D.h τ) b (torusSmul s w) = LowerBoundFree.gramAt (D.h τ) b w := by
  have hwX : w ∈ mcPts (mCoordIdeal D.y) \ D.Bd := hw
  obtain ⟨l, hl⟩ := (D.h τ).cover w hwX
  obtain ⟨S, hS, hSe⟩ := HermMetricEq.exists_coeff ((D.h τ).isFrame l) hwX.1 hl
    (HermMetricEq.isFrameAt_of_isFrameOver hb hwX.1 hdom).1
  have hSw : ∀ p q, IndefiniteRowSideFullHecke.LowerBoundFree.IsValueAt D.y (S p q) w (HermMetricEq.valM D.y S w p q) :=
    fun p q => (hS p q).isValueAt hwX.1
  have hl' : InFrameDomain D.y ((D.h τ).chart l) ((D.h τ).fr l) (torusSmul s w) :=
    HermMetricEq.inFrameDomain_smul s hs hl
  rw [gramAt_eq D τ hsw l hl' hSe (fun p q => HermMetricEq.isValueAt_iff.2 ((hSw p q).smul s hs)),
    gramAt_eq D τ hw l hl hSe (fun p q => HermMetricEq.isValueAt_iff.2 (hSw p q)),
    (D.h τ).torus l w hwX hl s hs]
end GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
