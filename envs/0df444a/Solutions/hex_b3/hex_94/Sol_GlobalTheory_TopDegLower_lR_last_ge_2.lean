-- Prove2me | solution 2 for GlobalTheory.TopDegLower.lR_last_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:35.238707+00:00
-- url     : https://prove2.me/submissions/acbb7a16-b7a4-42a8-b07b-168adff46bd2

import Mathlib
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Definitions.hex_24.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPiMulWeightLengthLeMaxWeightDegreeSq
import Theorems.hex_d1.hex_71.Thm_Formalism_MainNotions_DIV_Cons_ofGaps_last
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_ConstCompare_dimY_eq
import Theorems.hex_85.hex_c0.Thm_GlobalTheory_DepthBoundProbe_dimY_eq
import Theorems.hex_ba.hex_4c.Thm_GlobalTheory_DepthBoundProbe_kappa_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open GlobalTheory GlobalTheory.TopDegLower
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
namespace GlobalTheory.TopDegLower
theorem _root_.solution (Tp : ParamsT D L P) (hK : DV.KapDef D) {j : ℕ} (hj : InR D j) (τ : D.what₂.Tau)
    (i : Fin (D.R.sigW j).1) (hi : i.1 + 1 = (D.R.sigW j).1) :
    Tp.TO ≤ (lR Tp hK j).aP τ i + 1 := by
  have hn : ¬ i.1 + 1 < (D.R.sigW j).1 := by omega
  have hk := GlobalTheory.DepthBoundProbe.kappa_last Tp hK hj τ i hi
  show Tp.TO ≤ ofGaps (lGapP D (kaR Tp hK j) Tp.TO Tp.nWn τ) i + 1
  rw [ofGaps_last _ _ hn]
  unfold lGapP
  rw [if_neg hn]
  have hp : (0 : ℤ) < (WeightAlgebra.Tp D j Tp.TO : ℤ) := by unfold WeightAlgebra.Tp; push_cast; omega
  rw [Int.fdiv_eq_ediv_of_nonneg _ hp.le]
  have h1 : ((Tp.Dp : ℤ) + 2) * Tp.nWn + 2 * D.R.r ≤ Tp.TO := by exact_mod_cast Tp.TO_nW
  have h40 : 40 * ((Tp.Dp : ℤ) + 2) ≤ Tp.TO := by exact_mod_cast Tp.TO_40
  have : (Tp.TO : ℤ) - 1 ≤ (((kaR Tp hK j).aP τ i : ℤ) - ((WeightFamilies.dimY D j : ℤ) + 2) * Tp.nWn - 2 * D.R.r) /
      (WeightAlgebra.Tp D j Tp.TO : ℤ) := by
    rw [Int.le_ediv_iff_mul_le hp]
    unfold WeightAlgebra.Tp
    rw [GlobalTheory.DepthBoundProbe.dimY_eq Tp hj]
    push_cast
    have hD : (0 : ℤ) ≤ Tp.Dp := Int.natCast_nonneg _
    have h2 : ((Tp.TO : ℤ) - 1) * ((Tp.Dp : ℤ) + 2) ≤ ((Tp.TO : ℤ) - 1) * Tp.TO :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  omega
end GlobalTheory.TopDegLower
