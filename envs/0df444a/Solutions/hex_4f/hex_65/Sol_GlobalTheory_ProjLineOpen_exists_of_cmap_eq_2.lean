-- Prove2me | solution 2 for GlobalTheory.ProjLineOpen.exists_of_cmap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:45:00.343695+00:00
-- url     : https://prove2.me/submissions/971d9fe9-b658-4f58-938d-79be6ae3df0f

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSetOfChartsMem
import Theorems.hex_24.hex_35.Thm_GlobalTheory_ProjLineOpen_range_cmap
import Theorems.hex_3f.hex_48.Thm_GlobalTheory_ProjLineOpen_cmap_preimage
import Theorems.hex_64.hex_57.Thm_GlobalTheory_ProjLineOpen_overlap_eq
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjLineOpen
open GlobalTheory.ProjSpace
variable (R : Type) [CommRing R]
namespace GlobalTheory.ProjLineOpen
theorem _root_.solution {x x' : Sp (Polynomial R)} (h : cmap R 0 x = cmap R 1 x') :
    ∃ u : Sp (Localization.Away (Polynomial.X : Polynomial R)),
      spMap (algebraMap (Polynomial R) (Localization.Away (Polynomial.X : Polynomial R))) u = x ∧
      spMap (Polynomial.aeval (IsLocalization.Away.invSelf (Polynomial.X : Polynomial R) :
        Localization.Away (Polynomial.X : Polynomial R))).toRingHom u = x' := by
  have h1 : cmap R 0 x ∈ (chart R 1 1 : Set (PSpace R 1)) := by
    rw [← range_cmap R 1, h]; exact ⟨x', rfl⟩
  have h2 : x ∈ cmap R 0 ⁻¹ᵁ chart R 1 (Fin.rev 0) := h1
  rw [cmap_preimage] at h2
  have h3 : (x : PrimeSpectrum (Polynomial R)) ∈
      (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R) : Set (PrimeSpectrum (Polynomial R))) := h2
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (Polynomial.X : Polynomial R))] at h3
  obtain ⟨u, hu⟩ := h3
  refine ⟨u, hu, (cmap R 1).isOpenEmbedding.injective ?_⟩
  have e := congrArg (fun φ => φ u) (overlap_eq R)
  exact (e.symm.trans (congrArg (cmap R 0) hu)).trans h
end GlobalTheory.ProjLineOpen
