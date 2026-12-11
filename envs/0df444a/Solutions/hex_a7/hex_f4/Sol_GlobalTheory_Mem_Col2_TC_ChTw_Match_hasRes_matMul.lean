-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChTw.Match.hasRes_matMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T04:58:41.021666+00:00
-- url     : https://prove2.me/submissions/b5d798c1-ddbb-4f5c-905d-60abda23a521

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevel
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLattice
import Theorems.hex_9e.hex_51.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_hasRes_mul
import Theorems.hex_fa.hex_26.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_hasRes_sum
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_24.hex_af.Thm_GlobalTheory_Mem_Col2_TilX_hasRes_sum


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
theorem _root_.solution {n : ℕ} {P : HeightOneSpectrum (𝓞 E)} {A B : Matrix (Fin n) (Fin n) (AfE F E)}
    {a b : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)} (hA : ∀ i j, HasRes P (adAt F P (A i j)) (a i j))
    (hB : ∀ i j, HasRes P (adAt F P (B i j)) (b i j)) (i j : Fin n) :
    HasRes P (adAt F P ((A * B) i j)) ((a * b) i j) := by
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  exact hasRes_sum Finset.univ fun k _ => by
    rw [map_mul]
    exact hasRes_mul (hA i k) (hB k j)
end GlobalTheory.Mem.Col2.TC.ChTw.Match
