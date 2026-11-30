-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.JL_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:36:08.08353+00:00
-- url     : https://prove2.me/submissions/95d984d1-e4e0-484e-b6bc-1400e74e4ca5

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_57.hex_d4.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JL_JF
import Theorems.hex_d8.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_intS_det
import Theorems.hex_5f.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_intS_adj
import Theorems.hex_eb.hex_58.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JF_const
import Theorems.hex_7f.hex_c1.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JF_int
import Theorems.hex_9c.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_intS_of_mul_eq_one
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd) (k i : Fin dd) :
    IntS V (Jac Y.lg k i) := by
  have h1 : JF Y.B.G * Jac Y.lg = 1 := mul_eq_one_comm.1 (JL_JF Y)
  set δ := (JF Y.B.G).det with hδ
  have hδ0 : constantCoeff δ = 1 := by
    rw [hδ, RingHom.map_det]
    have : (constantCoeff : MvPowerSeries (Fin 1 × Fin dd) C →+* C).mapMatrix (JF Y.B.G) = 1 := by
      ext k' i'
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, JF_const, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have hδi : IntS V δ := intS_det _ (JF_int Y)
  have hw : δ * δ⁻¹ = 1 := MvPowerSeries.mul_inv_cancel δ (by rw [hδ0]; exact one_ne_zero)
  have hwi : IntS V δ⁻¹ := intS_of_mul_eq_one hw hδ0 hδi
  have hadj : (JF Y.B.G).adjugate = δ • Jac Y.lg := by
    rw [← Matrix.mul_one (JF Y.B.G).adjugate, ← h1, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul]
  have e : Jac Y.lg k i = δ⁻¹ * (JF Y.B.G).adjugate k i := by
    rw [hadj, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm δ⁻¹ δ, hw, one_mul]
  rw [e]
  exact intS_mul hwi (intS_adj _ (JF_int Y) k i)
end Formalism.L2.FormalSeriesBounds.MulLFrob
