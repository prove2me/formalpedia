-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM.fib_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:09:35.569048+00:00
-- url     : https://prove2.me/submissions/49f7422e-8089-468f-a63d-2a7cebfb04a5

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_32.hex_b1.Def_Lemmata_GeneralBFactSecondAltForm_Imports
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Theorems.hex_f6.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_inv_mul_uh
import Theorems.hex_b7.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_mul_inv_uh
import Theorems.hex_8a.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_conj_uw
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_4a.hex_af.Thm_Formalism_FourierDecayAlt_P_FrameEntries_inv_mul_uh
import Theorems.hex_ae.hex_c3.Thm_Formalism_FourierDecayAlt_P_FrameEntries_mul_inv_uh
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_37.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mul_uh
import Theorems.hex_e9.hex_89.Thm_Formalism_FourierDecayAlt_P_Qx8_mul_inv_uh
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx8
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {π : Q.Mx k r → (Wp →L[ℂ] Wp)}
    {π' : Q.Mx k r → (Wq →L[ℂ] Wq)} (hrep : IsCRepOn (UWset k r z) π) {g : Q.Mx k r}
    (hg : g ∈ Q.Glev k r (Fin.last r)) {X : Wq →L[ℂ] Wp} (hX : X ∈ FibAt k r z z' π π' g)
    {h' : Q.Mx k r} (hh' : h' ∈ UWset k r z') (hy : h' *ᵥ (g⁻¹ *ᵥ z) = g⁻¹ *ᵥ z) (v : Wq) :
    X (π' h' v) = π (g * h' * g⁻¹) (X v) := by
  have hh'i : h'⁻¹ ∈ UWset k r z' := LieBracketMultiplication.uw_inv hh'
  have hyi : h'⁻¹ *ᵥ (g⁻¹ *ᵥ z) = g⁻¹ *ᵥ z := by
    conv_lhs => rw [← hy]
    rw [Matrix.mulVec_mulVec, inv_mul_uh hh'.1, Matrix.one_mulVec]
  have hh : g * h'⁻¹ * g⁻¹ ∈ UWset k r z := conj_uw hg hh'i hyi
  have hc : g * h' * g⁻¹ ∈ UWset k r z := conj_uw hg hh' hy
  have hgg : g * h'⁻¹ * g⁻¹ * g * h' = g := by
    rw [Matrix.mul_assoc (g * h'⁻¹) g⁻¹ g, inv_mul_uh hg.1, Matrix.mul_one, Matrix.mul_assoc, inv_mul_uh hh'.1,
      Matrix.mul_one]
  have hfib := hX _ hh h' hh' hgg
  have hone : g * h' * g⁻¹ * (g * h'⁻¹ * g⁻¹) = 1 := by
    rw [show g * h' * g⁻¹ * (g * h'⁻¹ * g⁻¹) = g * h' * (g⁻¹ * g) * h'⁻¹ * g⁻¹ by
      simp only [Matrix.mul_assoc], inv_mul_uh hg.1, Matrix.mul_one, Matrix.mul_assoc g h' h'⁻¹, mul_inv_uh hh'.1,
      Matrix.mul_one, mul_inv_uh hg.1]
  have hπ1 : (π (g * h' * g⁻¹)).comp (π (g * h'⁻¹ * g⁻¹)) = 1 := by
    rw [← hrep.2 _ hc _ hh, hone, hrep.1]
  calc X (π' h' v) = (π (g * h' * g⁻¹)).comp (π (g * h'⁻¹ * g⁻¹)) (X (π' h' v)) := by rw [hπ1]; rfl
    _ = π (g * h' * g⁻¹) ((π (g * h'⁻¹ * g⁻¹)).comp (X.comp (π' h')) v) := rfl
    _ = π (g * h' * g⁻¹) (X v) := by rw [hfib]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
