-- Prove2me | solution 1 for GlobalTheory.Mem.DiagSp.spY_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:47:43.914483+00:00
-- url     : https://prove2.me/submissions/f896e17c-5e22-4be9-a248-9193b4962603

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_9b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdelesStatement
import Definitions.hex_5a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasSignatureDiagonalSgn
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Theorems.hex_b9.hex_03.Thm_GlobalTheory_Mem_DiagSp_sub_pY
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DiagSp
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
open scoped TensorProduct
variable (R : Ranks) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
  [Algebra F E] (cm : CMData F E) (T : ℕ) (hT : T.Prime) (pz : E) (hpz : star pz * pz = T)
  (vn : ℕ → Bool)
namespace GlobalTheory.Mem.DiagSp
theorem _root_.solution (j : ℕ) (τ : E →+* ℂ) : (spY (E := E) R j).sig τ = sigYD R j := by
  rw [spY, signSpace_cut_sig _ _ (pY R _) (Nat.sub_le _ _), sub_pY]
  rfl
end GlobalTheory.Mem.DiagSp
