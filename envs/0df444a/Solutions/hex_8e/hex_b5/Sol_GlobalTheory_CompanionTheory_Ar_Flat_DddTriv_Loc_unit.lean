-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.Loc.unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:48:42.548546+00:00
-- url     : https://prove2.me/submissions/8f01b20a-92e4-455a-b511-285161fc70cb

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
import Theorems.hex_f1.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_unit_frameDet
import Theorems.hex_f9.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_split_matrix
import Theorems.hex_f9.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_Loc_intJ
import Theorems.hex_18.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_Loc_intS
import Theorems.hex_e5.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_Loc_orthM
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_isLocalRing_regAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
variable {A B : Lat ξ E} {ϖ : Ω} {p q : ℕ} {J J' : Cpt ξ → (E →ₗ[Ω] (Fin (p + q) → Ω))}
  {x y : Cpt ξ} {v : Fin p → E} {w : Fin q → E} {T : Matrix (Fin (p + q)) (Fin q) Ω}
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
namespace Loc
theorem _root_.solution (h : Loc A B ϖ J J' x v w T y) (h0 : ϖ ≠ 0) (hϖ : ϖ ∈ regAt ξ y) (hn : ¬ unitAt ξ y ϖ) :
    unitAt ξ y (frameDet (Mat (J x) v) T) := by
  haveI := EigSplit.isLocalRing_regAt y
  obtain ⟨-, Rm, hR1, hR2⟩ := h.sa
  obtain ⟨P, hP, hPc⟩ := split_matrix (A y) h.fa.1 h.fa.2 (J x) Rm hR1 hR2
  exact unit_frameDet hϖ hn h.intJ h.intS h.ti hP (h.orthM h0) hPc h.tc
end Loc
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
