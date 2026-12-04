-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerHom.gBar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:19:22.888493+00:00
-- url     : https://prove2.me/submissions/1738dbf7-ad00-4314-ba5c-d4c715c4a9a9

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_84.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueHom
import Definitions.hex_2f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallinePointUniversalLift
import Theorems.hex_ec.hex_dc.Thm_GlobalTheory_CompanionTheory_TowerHom_modEquiv_mk
import Theorems.hex_19.hex_c2.Thm_CrystallineSemistableComparison_PAlg_sharpMap_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerHom
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TowerHom
theorem _root_.solution (A : PAlg l) {R : Type} [CommRing R] (g : R →+* A.U) (r : R) (a : A.A) :
    gBar A g r = Ideal.Quotient.mk _ a ↔ A.sharp a - g r ∈ Ideal.span {(l : A.U)} := by
  have e : gBar A g r = (modEquiv A).symm (Ideal.Quotient.mk _ (g r)) := rfl
  rw [e, RingEquiv.symm_apply_eq, modEquiv_mk, A.sharpMap_eq, eq_comm, Ideal.Quotient.eq, pow_one]
end GlobalTheory.CompanionTheory.TowerHom
