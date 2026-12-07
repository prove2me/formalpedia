-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EdgeRes.sec_map_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:20:23.344712+00:00
-- url     : https://prove2.me/submissions/716a24f9-064c-405a-81cd-08ec0457d76d

import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_cd.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecMapRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeRes
theorem solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (y : Sec F U) :
    Sec.map φ (Sec.res g y) = Sec.res g (Sec.map φ y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
