-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.diag_GxB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:11:10.789717+00:00
-- url     : https://prove2.me/submissions/fc14b453-d100-4bfd-b1ef-72785a438d99

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_4a.hex_a5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_idem
import Theorems.hex_9d.hex_c2.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_comm_Pj_of
import Theorems.hex_ee.hex_21.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_x_Pj
import Theorems.hex_aa.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_GxB_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (hRel : d.Rel) (Y : ℂ) (ρ : M.Ty P) {B : A} (hB : ∀ f, Commute (d.κ f) B) :
    Pj d ρ * (d.L.GG * d.x Y * B) * Pj d ρ = M.xC P ρ Y • (d.L.GG * B * Pj d ρ) := by
  calc Pj d ρ * (d.L.GG * d.x Y * B) * Pj d ρ = d.L.GG * d.x Y * B * (Pj d ρ * Pj d ρ) := by
        rw [comm_Pj_of d (GxB_comm hRel Y hB) ρ]; simp only [mul_assoc]
    _ = d.L.GG * d.x Y * B * Pj d ρ := by rw [Pj_idem]
    _ = d.L.GG * (d.x Y * Pj d ρ) * B := by
        rw [mul_assoc (d.L.GG * d.x Y) B, ← comm_Pj_of d hB ρ]; simp only [mul_assoc]
    _ = M.xC P ρ Y • (d.L.GG * B * Pj d ρ) := by
        rw [x_Pj, mul_smul_comm, smul_mul_assoc, mul_assoc d.L.GG (Pj d ρ) B, comm_Pj_of d hB ρ, ← mul_assoc]
end Formalism.FourierDecayAlt.P.NFx4.NO
