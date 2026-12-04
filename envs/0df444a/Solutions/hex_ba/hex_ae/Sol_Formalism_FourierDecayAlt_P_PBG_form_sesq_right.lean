-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.form_sesq_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:47.741199+00:00
-- url     : https://prove2.me/submissions/c2e1c18c-5efb-4831-b9b5-2897b649401a

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Theorems.hex_c5.hex_f6.Thm_Formalism_FourierDecayAlt_P_JCx4_formLev_sesq_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  (P0 : M.Par) (T : D.LevTower P0.k P0.r Wp Wq) (s : ℂ) (j : Fin (P0.r + 1)) (w : List C.Letter)
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (x y₁ y₂ : Wd.Ix (Fin w.length) → B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)) (c : ℂ)
    (hx : DecV x) (h₁ : DecV y₁) (h₂ : DecV y₂) :
    D.formLev T s j w x (y₁ + c • y₂) = D.formLev T s j w x y₁ + conj c * D.formLev T s j w x y₂ :=
  (Formalism.FourierDecayAlt.P.JCx4.formLev_sesq_core P0 T s j w _ _ le_rfl le_rfl y₁ y₂ x c (fun a => h₁ a _ _)
    (fun a => h₂ a _ _) (fun a => hx a _ _)).2
end Formalism.FourierDecayAlt.P.PBG
