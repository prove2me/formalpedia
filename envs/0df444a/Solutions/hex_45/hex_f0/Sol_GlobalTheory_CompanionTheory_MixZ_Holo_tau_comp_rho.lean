-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.Holo.tau_comp_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:12.453139+00:00
-- url     : https://prove2.me/submissions/f6ef3266-4091-4514-b983-08b000b4c2aa

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
import Theorems.hex_ee.hex_f1.Thm_GlobalTheory_CompanionTheory_MixZ_Holo_tau_rho_coordVal
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.Holo
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
variable (c : ∀ k, Bk n k)
namespace GlobalTheory.CompanionTheory.MixZ.Holo
theorem _root_.solution :
    CommRingCat.ofHom (rho c) ≫ (tau c).appLE (mchart c) ⊤ (tau_le c) =
      (Scheme.ΓSpecIso (.of (CRing c))).inv := by
  ext1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun q => ?_)
  · have e : (C r : CRing c) = ((r : ℤ) : CRing c) := map_intCast C r
    rw [e]
    exact (map_intCast _ r).trans (map_intCast _ r).symm
  · obtain ⟨⟨k, j⟩, h⟩ := q
    have e : (X ⟨⟨k, j⟩, h⟩ : CRing c) = coordVal c k j := by
      rw [coordVal, dif_neg (show ¬ j = c k from h)]
    rw [e]
    exact tau_rho_coordVal c k j
end GlobalTheory.CompanionTheory.MixZ.Holo
