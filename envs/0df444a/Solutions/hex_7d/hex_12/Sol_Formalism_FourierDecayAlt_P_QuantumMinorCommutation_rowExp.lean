-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QuantumMinorCommutation.rowExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:12:51.315708+00:00
-- url     : https://prove2.me/submissions/5f9d49ad-9f6f-4d7a-989a-d4bcbc5ae74f

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Theorems.hex_52.hex_7c.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_sgn_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_67.hex_ef.Thm_Formalism_FourierDecayAlt_P_expansion_first_line
import Theorems.hex_16.hex_cd.Thm_Formalism_REAL_quantumMinorRowSkew_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QuantumMinorCommutation
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
namespace Formalism.FourierDecayAlt.P.QuantumMinorCommutation
theorem _root_.solution (hE : GlRel E) {m : ℕ} (a b : Fin (m + 1) → Fin n) (l₀ : Fin (m + 1)) (u : ℂ) :
    qminor E a b u = ∑ l : Fin (m + 1), (((-1 : ℤ) ^ ((l₀ : ℕ) + (l : ℕ)) : ℤ) : A) *
      (Tm E (u - (m : ℂ)) (a l₀) (b l) * qminor E (a ∘ l₀.succAbove) (b ∘ l.succAbove) u) := by
  have h := quantumMinorRowSkew_holds A n (m + 1) E a b (Fin.cycleRange l₀).symm u
  have hs : ((Equiv.Perm.sign (Fin.cycleRange l₀).symm : ℤˣ) : ℤ) = (-1) ^ (l₀ : ℕ) := by
    rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    simp
  rw [hs] at h
  have h2 : qminor E a b u = (((-1 : ℤ) ^ (l₀ : ℕ) : ℤ) : A) * qminor E (a ∘ (Fin.cycleRange l₀).symm) b u := by
    rw [h, ← mul_assoc, ← Int.cast_mul, ← pow_add, sgn_congr (b := 0) (by omega)]
    simp
  rw [h2, expansion_first_line A n m E hE _ b u, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have h0 : (a ∘ (Fin.cycleRange l₀).symm) 0 = a l₀ := by
    simp [Fin.cycleRange_symm_zero]
  have h1 : (a ∘ (Fin.cycleRange l₀).symm) ∘ Fin.succ = a ∘ l₀.succAbove := by
    funext k
    simp [Fin.cycleRange_symm_succ]
  rw [h0, h1, ← mul_assoc, ← Int.cast_mul, ← pow_add]
end Formalism.FourierDecayAlt.P.QuantumMinorCommutation
