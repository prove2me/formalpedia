-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.isGenAt_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:52:51.110862+00:00
-- url     : https://prove2.me/submissions/cc40adf1-1dfc-4a24-a4e8-5fa189e6cdea

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_ad.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_exists_frame_of_isGenAt
import Theorems.hex_60.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_isGenAt_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [AddCommGroup F] [Module Ω F] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
theorem _root_.solution {L : Lat ξ F} {u u' : Fin r → F} (hu : LinearIndependent Ω u) (hu' : LinearIndependent Ω u')
    {B : Matrix (Fin r) (Fin r) Ω} (hB : ∀ i, u' i = ∑ j, B i j • u j) {p : Cpt ξ} {s : Ω}
    (h : (detLat L u').IsGenAt p s) : (detLat L u).IsGenAt p (B.det * s) := by
  obtain ⟨A, hA⟩ := exists_frame_of_isGenAt h
  refine isGenAt_mul (detLat_of_frame hu' hA) ?_ h
  rw [mul_comm, ← Matrix.det_mul]
  apply detLat_of_frame hu
  simpa only [hB, sum_smul_sum] using hA
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
