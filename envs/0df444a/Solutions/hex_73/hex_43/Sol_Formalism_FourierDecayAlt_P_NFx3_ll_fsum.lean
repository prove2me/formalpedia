-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.ll_fsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:26:36.273235+00:00
-- url     : https://prove2.me/submissions/30e903f4-84ed-4dab-8a08-958eacdc0bfe

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_7c.hex_fb.Thm_Formalism_FourierDecayAlt_P_NFx3_smooth_fsum
import Theorems.hex_6b.hex_2c.Thm_Formalism_FourierDecayAlt_P_NFx3_ll_zero_val
import Theorems.hex_82.hex_9d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution {T : (Mx k r → E) → Mx k r → E} (hT : Qx2.LL k r i D T) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (f : ι → Mx k r → E) (hf : ∀ σ, SmoothLev k r i D (f σ)) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) :
    T (fun y => ∑ σ ∈ s, a σ • f σ y) g = ∑ σ ∈ s, a σ • T (f σ) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ll_zero_val hT hg
  | insert σ s hσ ih =>
    have e : (fun y => ∑ τ ∈ insert σ s, a τ • f τ y) = fun y => (∑ τ ∈ s, a τ • f τ y) + a σ • f σ y := by
      funext y
      rw [Finset.sum_insert hσ, add_comm]
    rw [e, hT.lin _ _ _ (smooth_fsum s a f hf) (hf σ) g hg, ih, Finset.sum_insert hσ, add_comm]
end Formalism.FourierDecayAlt.P.NFx3
