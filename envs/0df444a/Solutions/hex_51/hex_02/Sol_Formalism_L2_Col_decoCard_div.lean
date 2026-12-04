-- Prove2me | solution 1 for Formalism.L2.Col.decoCard_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:49.272153+00:00
-- url     : https://prove2.me/submissions/2673c97f-98e8-4fb9-830c-d6e5c7ce5fd7

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Theorems.hex_32.hex_e7.Thm_Formalism_L2_Col_LevFam_idx_mul_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
namespace Formalism.L2.Col
theorem _root_.solution :
    ((decoCard X.E n ST SG : ℕ) : ℝ) / (Nat.card ↥Λ.grp : ℕ) =
      (Λ.idx : ℝ) * ∏ P : ST, ((Nat.card (𝓞 X.E ⧸ P.1.asIdeal) : ℝ) ^ n - 1) := by
  have hc : (Nat.card ↥Λ.grp : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold decoCard
  rw [← Λ.idx_mul_card]
  push_cast
  field_simp
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun P _ => ?_
  have h1 : 1 ≤ Nat.card (𝓞 X.E ⧸ P.1.asIdeal) ^ n := Nat.one_le_pow _ _ Nat.card_pos
  push_cast [Nat.cast_sub h1]
  ring
end Formalism.L2.Col
