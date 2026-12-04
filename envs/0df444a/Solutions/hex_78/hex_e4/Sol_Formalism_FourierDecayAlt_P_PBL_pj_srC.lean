-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.pj_srC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:48:40.741975+00:00
-- url     : https://prove2.me/submissions/e8592bdd-325a-4595-991e-6905bb52aded

import Definitions.hex_82.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalBuiltPlaces
import Definitions.hex_d9.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbFormPos
import Definitions.hex_24.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Definitions.hex_37.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFCstmt
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Theorems.hex_28.hex_96.Thm_Formalism_FourierDecayAlt_P_PBL_exists_norm_bound_three_families
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_f5.hex_79.Thm_Formalism_FourierDecayAlt_P_PBL_pj_sr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBD
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
  (p : KB.Pl P Wp Wq) (j : ℕ) (hj : j ≤ P.r) (w : List C.Letter)
variable (ys : List ℝ)
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution (x : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp))
    (y₁ y₂ : Wd.Ix (Fin (KB.minusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) (c : ℂ)
    (hx : CV (p.T.bs j) x) (h₁ : CV (p.T.bs j) y₁) (h₂ : CV (p.T.bs j) y₂) :
    KB.pairJ (p.form j hj w) ys x (y₁ + c • y₂) =
      KB.pairJ (p.form j hj w) ys x y₁ + conj c * KB.pairJ (p.form j hj w) ys x y₂ := by
  obtain ⟨ε, -, a, b, d⟩ := exists_norm_bound_three_families hx h₁ h₂
  exact pj_sr p j hj w ys x y₁ y₂ c a b d
end Formalism.FourierDecayAlt.P.PBL
