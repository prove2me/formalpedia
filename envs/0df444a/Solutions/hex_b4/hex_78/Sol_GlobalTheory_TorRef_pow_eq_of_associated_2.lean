-- Prove2me | solution 2 for GlobalTheory.TorRef.pow_eq_of_associated
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:44:44.417213+00:00
-- url     : https://prove2.me/submissions/90585558-d15a-42a2-94a7-3c5250d53d5c

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSymmetricFormAlongDvrStatement
import Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfValuationLeAllDvrStatement
import Definitions.hex_43.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FineDataOfCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef
theorem _root_.solution {W : Type} [CommRing W] [IsDomain W] {ϖ : W} (hϖ : Irreducible ϖ) {n m : ℕ}
    (h : Associated (ϖ ^ n) (ϖ ^ m)) : n = m := by
  have h0 : ϖ ≠ 0 := hϖ.ne_zero
  have hu := hϖ.not_isUnit
  exact le_antisymm ((pow_dvd_pow_iff h0 hu).mp h.dvd) ((pow_dvd_pow_iff h0 hu).mp h.symm.dvd)
