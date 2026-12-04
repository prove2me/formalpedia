-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.rr_top_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:45:37.497193+00:00
-- url     : https://prove2.me/submissions/2ad88ffc-4575-4fc0-a263-549260135743

import Definitions.hex_3c.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtEntryAppendStart
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_a5.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDefectNonneg
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_82.hex_45.Thm_Formalism_FourierDecayAlt_P_PBD_hsInner_zero_left
import Theorems.hex_6c.hex_ae.Thm_Formalism_FourierDecayAlt_P_PBL_vecV_of_G
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_d1.hex_4e.Thm_Formalism_FourierDecayAlt_P_top_of_empty
import Theorems.hex_70.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_PBL_hsInner_zero_right__2e63eb956637


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution (hVT : Top.VecVTypes) (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter)
    (P1 Q1 : C.LPt) (hP : D.IsLocPt P1 (P.r + 1)) (hQ : D.IsLocPt Q1 (P.r + 1)) :
    p.RR F (P.r + 1) w P1 Q1 = Top.topOf P p.l0 p.T p.ν' p.m₀ p.Θ p.TP F w P1 Q1 := by
  unfold KB.Pl.RR D.RRplace
  rw [dif_pos ⟨hP, hQ⟩, dif_neg (by omega), if_pos rfl]
  split_ifs with hw
  · subst hw
    set TT := Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z' with hTT
    by_cases h1 : 0 < D.ptG TT P.r P1
    · by_cases h2 : 0 < D.ptG TT P.r Q1
      · exact (Formalism.FourierDecayAlt.P.top_of_empty hVT Wp Wq P p.l0 p.T p.ν' p.m₀ p.Θ p.TP F P1 Q1 p.hP p.hF hP hQ
          h1 h2).symm
      · unfold Top.topOf
        rw [vecV_of_G _ _ _ _ _ h2, hsInner_zero_right']
        symm
        refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun ρ _ => ?_
        rw [p.Θ.nil, vecV_of_G _ _ _ _ _ h2, ContinuousLinearMap.comp_zero, hsInner_zero_right', mul_zero]
    · unfold Top.topOf
      rw [vecV_of_G _ _ _ _ _ h1, Formalism.FourierDecayAlt.P.PBD.hsInner_zero_left]
      symm
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun ρ _ => ?_
      rw [p.Θ.nil, vecV_of_G _ _ _ _ _ h1, ContinuousLinearMap.comp_zero, Formalism.FourierDecayAlt.P.PBD.hsInner_zero_left, mul_zero]
  · rfl
end Formalism.FourierDecayAlt.P.PBL
