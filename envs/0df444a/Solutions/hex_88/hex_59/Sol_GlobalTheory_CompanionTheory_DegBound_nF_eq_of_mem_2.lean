-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DegBound.nF_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:57.072938+00:00
-- url     : https://prove2.me/submissions/5af48f6e-f687-4fae-9fbb-1141e9260b14

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_60.hex_5c.Thm_GlobalTheory_CompanionTheory_DegBound_nF_mul_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
namespace GlobalTheory.CompanionTheory.DegBound
theorem _root_.solution (hF : MulF) (w : HeightOneSpectrum (𝓞 E)) (x₀ x : GA E n) (hx : x₀⁻¹ * x ∈ intGA E n)
    (C : Matrix (Fin n) (Fin k) (Ad E)) :
    nF (((x₀⁻¹ : GA E n).val * C).map (cW w)) = nF (((x⁻¹ : GA E n).val * C).map (cW w)) := by
  refine le_antisymm ?_ ?_
  · have h := nF_mul_le hF w _ hx.1 ((x⁻¹ : GA E n).val * C)
    rwa [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel_right] at h
  · have h := nF_mul_le hF w _ hx.2 ((x₀⁻¹ : GA E n).val * C)
    have e : (x₀⁻¹ * x)⁻¹ * x₀⁻¹ = x⁻¹ := by group
    rwa [← Matrix.mul_assoc, ← Units.val_mul, e] at h
end GlobalTheory.CompanionTheory.DegBound
