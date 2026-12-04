-- Prove2me | solution 1 for Formalism.MainNotions.BigCellDensity.rootHaar_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:07:02.07338+00:00
-- url     : https://prove2.me/submissions/5a0736c4-5b22-4152-bc29-bdfc069c3abf

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Theorems.hex_0d.hex_52.Thm_Formalism_MainNotions_BigCellDensity_ptMatN_swap
import Theorems.hex_5b.hex_cc.Thm_Formalism_MainNotions_BigCellDensity_dPt_ne
import Theorems.hex_45.hex_67.Thm_Formalism_MainNotions_BigCellDensity_ptMatN_mono
import Theorems.hex_5f.hex_e0.Thm_Formalism_MainNotions_BigCellDensity_good_of
import Theorems.hex_a7.hex_fb.Thm_Formalism_MainNotions_BigCellDensity_isHaarOn_smul
import Theorems.hex_61.hex_8f.Thm_Formalism_MainNotions_BigCellDensity_rootMeas_unique
import Theorems.hex_7d.hex_8e.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_haar_good
import Theorems.hex_a5.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_ptMatN_mono
import Theorems.hex_4d.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx3_intR
import Theorems.hex_39.hex_57.Thm_Formalism_FourierDecayAlt_P_setting_with_prescribed_data_exists
import Theorems.hex_b4.hex_05.Thm_P2M_Formalism_MainNotions_BridgeLemma__lbRepOfHC_proved_359b32b90b62


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] pairSp_borel
attribute [local instance] pairSpMt_borel
namespace Formalism.MainNotions.BigCellDensity
theorem _root_.solution {k0 r : ℕ} (L : LocBessel (k0 + 1) r) (γ : Point ℂ (r + 1))
    (g : Matrix (Fin (2 * r + (k0 + 1) + 1)) (Fin (2 * r + (k0 + 1) + 1)) ℂ) (μR : Measure (Mt (k0 + 1) r))
    (hc : L.c = cStd) (hrep : IsPtRep L γ g) (hroot : IsRootMeas L γ g μR) :
    Formalism.FourierDecayAlt.B.IsHaarOn (Formalism.FourierDecayAlt.C6.Rset g) μR ∧
      ∀ M : ℝ, 2 * ((r : ℝ) + 1) ^ 2 < M → Integrable (fun x : Mt (k0 + 1) r => Formalism.FourierDecayAlt.B.gN (Matrix.of x) ^ (-M)) μR := by
  obtain ⟨p1, p2, p3⟩ := Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved (k0 + 1) r L.z L.u L.Wp L.π L.hz.1 L.hz.2 L.hπ
  obtain ⟨q1, q2, q3⟩ := Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved (k0 + 1) r L.z' L.u' L.Wq L.π' L.hz'.1 L.hz'.2 L.hπ'
  obtain ⟨Ds, hz, hz', -⟩ := Formalism.FourierDecayAlt.P.setting_with_prescribed_data_exists (k0 + 1) r L.Wp L.Wq L.z L.z' L.π L.π' (by omega)
    L.hz.1 L.hz'.1 L.hz.2 L.hz'.2 p1 q1 p2 q2 p3 q3
  have hZ : Zhat (k0 + 1) r Ds.z Ds.z' g = Formalism.FourierDecayAlt.C2.monoP (wPt γ) (dPt γ) := by
    rw [hz, hz', hrep.2, ← ptMatN_swap, ptMatN_mono]
  have hG := good_of Ds hrep.1 (dPt_ne γ) hZ
  rw [rootMeas_unique L Ds hz γ hrep.1 hZ hc μR hroot]
  refine ⟨isHaarOn_smul (Formalism.FourierDecayAlt.P.Dx2.Rad.haar_good Ds hrep.1 (dPt_ne γ) hG)
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top, fun M hM => ?_⟩
  exact (Formalism.FourierDecayAlt.P.Dx3.intR Ds hrep.1 (dPt_ne γ) hG hM).smul_measure ENNReal.ofReal_ne_top
end Formalism.MainNotions.BigCellDensity
