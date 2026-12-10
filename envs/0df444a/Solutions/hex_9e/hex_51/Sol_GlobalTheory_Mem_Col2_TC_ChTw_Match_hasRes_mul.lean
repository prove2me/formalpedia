-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChTw.Match.hasRes_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:49:44.958796+00:00
-- url     : https://prove2.me/submissions/1fc86db6-f87d-4e2c-b713-f38869073d2c

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevel
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLattice
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_hasRes_val_le
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_2a.hex_24.Thm_GlobalTheory_Mem_Dil_val_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a b : P.adicCompletion E} {c d : 𝓞 E ⧸ P.asIdeal}
    (ha : HasRes P a c) (hb : HasRes P b d) : HasRes P (a * b) (c * d) := by
  have hb1 := hasRes_val_le hb
  obtain ⟨r, rfl, hr⟩ := ha
  obtain ⟨s, rfl, hs⟩ := hb
  refine ⟨r * s, map_mul _ _ _, ?_⟩

  have e : a * b - algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E (r * s)) =
      (a - algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E r)) * b +
        algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E r) *
          (b - algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E s)) := by
    rw [map_mul, map_mul]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_right' hb1).trans_lt hr
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (GlobalTheory.Mem.Dil.val_le_one P r)).trans_lt hs
end GlobalTheory.Mem.Col2.TC.ChTw.Match
