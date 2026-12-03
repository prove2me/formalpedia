-- Prove2me | solution 1 for Formalism.MainNotions.BigCellDensity.good_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:56:14.682963+00:00
-- url     : https://prove2.me/submissions/338b4397-5122-4321-9a3f-5d6256e68d1b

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
import Theorems.hex_fb.hex_20.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_ex_degen
import Theorems.hex_c6.hex_59.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_exists_rho
import Theorems.hex_fd.hex_c4.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_inj_degen
import Theorems.hex_f2.hex_0a.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_lst_gen
import Theorems.hex_71.hex_8d.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_pos_of_w
import Theorems.hex_b6.hex_8f.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_inj
import Theorems.hex_09.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_lstg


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
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) {γ : Formalism.FourierDecayAlt.B.Mat k r}
    {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hγ : γ ∈ Formalism.FourierDecayAlt.B.GV k r) (hd : ∀ a, d a ≠ 0)
    (hZ : Zhat k r D.z D.z' γ = Formalism.FourierDecayAlt.C2.monoP w d) : Formalism.FourierDecayAlt.P.Dx2.Rad.Good D γ w d := by
  by_cases hB : w (Fin.last r) = Fin.last r
  · exact ⟨Formalism.FourierDecayAlt.P.Dx2.Rad.ex_degen D hγ hd hZ hB, Formalism.FourierDecayAlt.P.Dx2.Rad.inj_degen D hγ hd hZ hB,
      fun ρ hρ => Formalism.FourierDecayAlt.P.Dx2.Rad.lst_gen D hγ hd hZ hρ⟩
  · have hpos := Formalism.FourierDecayAlt.P.Dx2.Rad.pos_of_w D hd hZ hB
    exact ⟨Formalism.FourierDecayAlt.P.Dx2.Rad.exists_rho D hγ hpos hd hZ, Formalism.FourierDecayAlt.P.Dx2.Rad.u_inj D hγ hpos hd hZ,
      fun ρ hρ => Formalism.FourierDecayAlt.P.Dx2.Rad.u_lstg D hγ hpos hd hZ hρ⟩
end Formalism.MainNotions.BigCellDensity
