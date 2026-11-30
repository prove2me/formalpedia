-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.br_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:58.959024+00:00
-- url     : https://prove2.me/submissions/e09c90a4-5145-4576-b082-4c411d8605e4

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_40.hex_a6.Thm_Formalism_MainNotions_product_first_zeroth_parts_deg_eq_degZ
import Theorems.hex_74.hex_95.Thm_Formalism_BasicNotions_factSqActMul
import Theorems.hex_51.hex_5f.Thm_Formalism_BasicNotions_factSqStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (P : Pend D u) (h4 : ArchimedeanSignatureMatching P) (τ : D.what₂.Tau) (g : GL (Fin (D.R.N D.R.m - 1)) ℂ)
    (f : MvPolynomial (Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ) (hf : f ∈ delSq ℂ _ (lamTr D u τ)) :
    P.br τ (sqAct ℂ _ (lamTr D u τ) (gFull D u g) f) =
      (((sqrtT D u) ^ ((D.fm u).deg τ) : ℂˣ) : ℂ) • sqAct ℂ _ (sgTr D u τ) g (P.br τ f) := by
  obtain ⟨-, -, -, h4a, h5, -⟩ := h4 τ
  unfold gFull
  rw [(factSqActMul ℂ _ _ _ _ f).1, h4a g _ ((factSqStable ℂ _ _ _).2 f hf), h5 _ f hf, deg_eq_degZ]
  unfold sqAct
  rw [map_smul, smul_comm]
end Formalism.MainNotions.product_first_zeroth_parts
