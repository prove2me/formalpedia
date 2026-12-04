-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrderedProducts.gpart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:37:05.978911+00:00
-- url     : https://prove2.me/submissions/388eac49-2884-4e98-8332-637731d0b931

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Theorems.hex_c9.hex_1c.Thm_Formalism_L2_SG_Pf_OrderedProducts_GPt_eq
import Theorems.hex_4a.hex_76.Thm_Formalism_L2_SG_Pf_OrderedProducts_alfq
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_c7.hex_1d.Thm_Formalism_MainNotions_BesselShellMomentBounds_GPoint_loc
import Theorems.hex_80.hex_66.Thm_Formalism_MainNotions_BesselShellMomentBounds_alf_pos
import Theorems.hex_4d.hex_5b.Thm_Formalism_MainNotions_BesselShellMomentBounds_plEmb_Gglob
import Theorems.hex_a8.hex_2c.Thm_Formalism_MainNotions_BesselShellMomentBounds_plOf_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrderedProducts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.L2.SG.Pf.OrderedProducts
theorem _root_.solution (T T' : ℕ) (v : D.what₂.Tau) (w : Point D.host.E (D.R.rS + 1))
    (hG : 0 < Gpt (T : ℝ) (T' : ℝ) (ptLoc D v w)) :
    (D.host.rdE ^ (2 * D.R.rS * (D.R.rS + 1)))⁻¹ * plOf D v (GPt (T * T') (toPts w)) =
      Gpt (T : ℝ) (T' : ℝ) (ptLoc D v w) := by
  have hP : 0 < ∏ i : Fin D.R.rS, alf D i := Finset.prod_pos fun i _ => alf_pos D i
  have hQ : 0 < ((∏ i : Fin D.R.rS, alf D i) ^ 2) ^ 2 := by positivity
  have hloc : Gpt (T : ℝ) (T' : ℝ) (ptLoc D v w) = ((∏ i : Fin D.R.rS, alf D i) ^ 2) ^ 2 *
      (Complex.normSq (plEmb D v (leadMinorK (ptMat w) (D.R.rS + 1) le_rfl)) -
        (T : ℝ) * (T' : ℝ) * Complex.normSq (plEmb D v (leadMinorK (ptMat w) D.R.rS (Nat.le_succ _)))) :=
    GPoint_loc D _ _ v w
  have e1 : plOf D v (GPt (T * T') (toPts w)) =
      |Complex.normSq (plEmb D v (leadMinorK (ptMat w) (D.R.rS + 1) le_rfl)) -
        (T : ℝ) * (T' : ℝ) * Complex.normSq (plEmb D v (leadMinorK (ptMat w) D.R.rS (Nat.le_succ _)))| := by
    rw [plOf_apply, GPt_eq]
    show ‖plEmb D v (Gglob D T T' w)‖ = _
    rw [plEmb_Gglob, Complex.norm_real, Real.norm_eq_abs]
  have hXp : 0 < Complex.normSq (plEmb D v (leadMinorK (ptMat w) (D.R.rS + 1) le_rfl)) -
        (T : ℝ) * (T' : ℝ) * Complex.normSq (plEmb D v (leadMinorK (ptMat w) D.R.rS (Nat.le_succ _))) := by
    rw [hloc] at hG; exact pos_of_mul_pos_right hG hQ.le
  rw [e1, abs_of_pos hXp, hloc, ← alfq D]
end Formalism.L2.SG.Pf.OrderedProducts
