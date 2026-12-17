-- Prove2me | solution 1 for GlobalTheory.GrCl.flat_spMap_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:09:07.670303+00:00
-- url     : https://prove2.me/submissions/8a31f508-e281-4ce0-a64b-36748aa2c0b4

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_32.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedIUnionCell
import Definitions.hex_bc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClosedSubschemeOpenPieces
import Definitions.hex_9d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteNormalFlatClosure
import Definitions.hex_a3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNormalMvPolynomialOfIsNormal
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_30.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellsOfChartsPolynomial
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl
namespace GlobalTheory.GrCl
theorem _root_.solution (R V : Type) [CommRing R] : Flat (spMap (MvPolynomial.C : R →+* MvPolynomial V R)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat R (MvPolynomial V R))
end GlobalTheory.GrCl
