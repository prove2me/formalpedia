-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.P_SS_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:50:15.320125+00:00
-- url     : https://prove2.me/submissions/e605c6e8-ae28-4e6d-9beb-57dd0d48cfb2

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_5b.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_of_up
import Theorems.hex_ac.hex_65.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_unique
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (l : ℕ) (σ ρ : M.Ty P) :
    Pj d.κ σ * d.SS l * Pj d.κ ρ = if M.Up P l ρ σ then d.SS l * Pj d.κ ρ else 0 := by
  have := hd.rai l (fun ρ => if M.Up P l ρ σ then 1 else 0) (dl σ) (by
    intro ρ ρ' h; simp only [dl]
    by_cases e : ρ' = σ
    · subst e; simp [h]
    · rw [if_neg e, if_neg]; intro h'; exact e (off_unique (off_of_up h) (off_of_up h')))
  rw [Pj, this, mul_assoc, kap_Pj]; split_ifs <;> simp
end Formalism.FourierDecayAlt.P.NFx4.SX
