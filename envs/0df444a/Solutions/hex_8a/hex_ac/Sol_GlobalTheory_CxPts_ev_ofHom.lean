-- Prove2me | solution 1 for GlobalTheory.CxPts.ev_ofHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:20:44.822108+00:00
-- url     : https://prove2.me/submissions/e8e68c49-2768-42b6-8672-309e30be9681

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_37.hex_77.Thm_GlobalTheory_CxPts_ofHom_mem
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open GlobalTheory.CxPts
variable (p : Y ⟶ Sp k) (σ : k →+* ℂ)
variable {p σ} {U W : Y.Opens} {y : CxPts p σ}
namespace GlobalTheory.CxPts
theorem _root_.solution (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* ℂ) (h : ∀ a, φ (algX p U a) = σ a)
    (f : Γ(Y, U)) : ev p σ U f (ofHom hU φ h) = φ f :=
  (ev_eq (ofHom_mem hU φ h) f).trans
    (congrArg (fun ψ : Γ(Y, U) ⟶ CommRingCat.of ℂ => ψ.hom f)
      (valMap_specMap_fromSpec hU (CommRingCat.ofHom φ) (ofHom_mem hU φ h)))
end GlobalTheory.CxPts
