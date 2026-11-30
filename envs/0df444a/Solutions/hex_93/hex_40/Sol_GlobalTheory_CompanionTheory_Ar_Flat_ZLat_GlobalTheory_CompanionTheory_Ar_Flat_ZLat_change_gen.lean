-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat.change_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:02.470132+00:00
-- url     : https://prove2.me/submissions/e50736c1-1325-4245-884a-9121a930e3bc

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemRegAtOfCodimOne
import Definitions.hex_6a.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrOrderExistsUnitEqUnitMulZpowIff
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled
import Definitions.hex_f1.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsMaxRatioCleared
import Definitions.hex_be.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormalNoethLocalDimOneIsDVR
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ZLat
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
open GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
theorem _root_.solution {t : Ω} {a : ℤ} {M : ℕ} {σ e e' : Ω} (hσ : σ ≠ 0) (he : e ≠ 0) (he' : e' ≠ 0) :
    t ^ a / (σ / e') ^ M = t ^ a / (σ / e) ^ M * (e' / e) ^ M := by
  simp only [div_pow]
  have h1 := pow_ne_zero M hσ
  have h2 := pow_ne_zero M he
  have h3 := pow_ne_zero M he'
  field_simp
end GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
