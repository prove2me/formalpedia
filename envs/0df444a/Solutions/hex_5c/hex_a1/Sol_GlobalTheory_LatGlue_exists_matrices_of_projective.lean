-- Prove2me | solution 1 for GlobalTheory.LatGlue.exists_matrices_of_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:25:27.900478+00:00
-- url     : https://prove2.me/submissions/8c1d7b87-5899-401b-9063-7d3d7d4b459a

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_0c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticesFamily
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
open GlobalTheory GlobalTheory.LatGlue
namespace GlobalTheory.LatGlue
theorem _root_.solution {R : Type} [CommRing R] {h : ℕ} (P : Submodule R (Fin h → R))
    [Module.Finite R P] [Module.Projective R P] (c : R) (hc : ∀ x : Fin h → R, c • x ∈ P) :
    ∃ (m : ℕ) (S : Matrix (Fin m) (Fin h) R) (Q : Matrix (Fin h) (Fin m) R),
      (∀ j, (fun i => Q i j) ∈ P) ∧ (∀ u ∈ P, ∃ r : Fin m → R, S.mulVec u = c • r) ∧
        ∀ x : Fin h → R, Q.mulVec (S.mulVec x) = c • x := by
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let μ : (Fin h → R) →ₗ[R] P := LinearMap.codRestrict P (c • LinearMap.id) hc
  refine ⟨m, LinearMap.toMatrix' (s ∘ₗ μ), LinearMap.toMatrix' (P.subtype ∘ₗ π), fun j => ?_, fun u hu => ?_, fun x => ?_⟩
  · exact (π (Pi.single j 1)).2
  · refine ⟨s ⟨u, hu⟩, ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← map_smul]
    rfl
  · rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (μ x))
end GlobalTheory.LatGlue
