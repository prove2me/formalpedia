-- Prove2me | solution 1 for GlobalTheory.FixGen.isKFix_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:45:01.836907+00:00
-- url     : https://prove2.me/submissions/f6704fe9-69ea-4bcc-b7f4-e3c9aaabac65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_9b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeOddMapLe
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerUpperFixedPart
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLinePolynomialKFixedStatement
import Definitions.hex_e1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeKFixedReductionStatement
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedFockDegreeSpan
import Theorems.hex_ff.hex_0c.Thm_GlobalTheory_FixGen_tens_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FixGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.FixGen
theorem _root_.solution (B : Base F E) (om : Rep σ Y W) : IsKFix B om 0 := by
  intro k _ r _
  rw [tens_zero, map_zero]
end GlobalTheory.FixGen
