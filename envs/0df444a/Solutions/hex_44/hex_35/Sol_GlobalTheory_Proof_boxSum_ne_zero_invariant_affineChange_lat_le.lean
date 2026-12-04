-- Prove2me | solution 1 for GlobalTheory.Proof.boxSum_ne_zero_invariant_affineChange.lat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:27:00.369821+00:00
-- url     : https://prove2.me/submissions/65b44304-087c-41c8-a71d-20f4e868dcdf

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_2b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BoxSumNeZeroInvariantAffineChange
import Theorems.hex_f5.hex_36.Thm_GlobalTheory_Proof_NormalFormAtPrime_intAt_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.boxSum_ne_zero_invariant_affineChange
open GlobalTheory.Proof.NormalFormAtPrime
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Proof.boxSum_ne_zero_invariant_affineChange
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {ι : Type} {c c' : E} (k : ℕ) (h : c' = (qOf P : E) ^ k * c) :
    lat P ι c ≤ lat P ι c' := fun u hu i => by
  rw [h, mul_assoc]
  exact intAt_pow_mul k (hu i)
end GlobalTheory.Proof.boxSum_ne_zero_invariant_affineChange
