-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.Semi.p_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:12:51.97884+00:00
-- url     : https://prove2.me/submissions/2d98209e-86b8-4424-bcb3-f1bfda34dba1

import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {S A B : Type} [Group S] [Group A] [Group B] [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
  {Γ : Subgroup S} {ΓA : Subgroup A} {ΓB : Subgroup B} {j : A →* S} {ι : B →* S} {p : S → A} {π : S →* B}
theorem _root_.solution (h : Semi Γ ΓA ΓB j ι p π) (a : A) (s : S) : p (j a * s) = a * p s  := by
  apply h.inj
  have h1 := h.dec (j a * s)
  have h2 := h.dec s
  have h3 : π (j a * s) = π s := by rw [map_mul, h.πj, one_mul]
  rw [h3] at h1
  rw [map_mul]
  have e1 : j (p (j a * s)) = (j a * s) * (ι (π s))⁻¹ := eq_mul_inv_of_mul_eq h1
  have e2 : j (p s) = s * (ι (π s))⁻¹ := eq_mul_inv_of_mul_eq h2
  rw [e1, e2, mul_assoc]

