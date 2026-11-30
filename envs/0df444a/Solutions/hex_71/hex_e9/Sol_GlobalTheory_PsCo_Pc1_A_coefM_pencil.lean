-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc1.A.coefM_pencil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:43:47.024968+00:00
-- url     : https://prove2.me/submissions/4a04d331-72d4-4171-a7b3-f93fc6f7fe5f

import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PscoTCore
import Definitions.hex_77.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TDualProd
import Definitions.hex_20.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarMSingle
import Definitions.hex_93.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMBlockEntries
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMDetbPEqZero
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaCoeffCommutesModeDerivation
import Definitions.hex_42.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaMonomialCoeffDualNumberProductEq
import Definitions.hex_3a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMuEqExtDerivation
import Definitions.hex_a2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffPartialDerivMuEqSuccMul
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMPencil
import Mathlib
import Definitions.hex_2a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuPowLambdaProductCoeffMuVariablePencilEmbedding
import Theorems.hex_8b.hex_d8.Thm_GlobalTheory_coefM_pencil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
namespace GlobalTheory.PsCo.Pc1.A
theorem _root_.solution : ∀ {n L : ℕ} {I : Type} [Fintype I] [DecidableEq I] (A0 B0 : Matrix I I (PolyL n L)),
    let Z : Matrix I I (PolyM n L) := fun x y => muM n L * inM n L (A0 x y) + inM n L (B0 x y)
    (∀ k, Fintype.card I < k → coefM n L k Z.det = 0) ∧ coefM n L (Fintype.card I) Z.det = A0.det ∧
      ∀ k x y, Fintype.card I ≤ k → coefM n L k (Z.adjugate y x) = 0 :=
  GlobalTheory.coefM_pencil
end GlobalTheory.PsCo.Pc1.A
