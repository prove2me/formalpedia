-- Prove2me | solution 1 for GlobalTheory.SphEis.Summ.tor_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T13:48:51.181358+00:00
-- url     : https://prove2.me/submissions/e24b5046-1ff5-47a7-b49b-8ac149934cd0

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_55.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionLeviGLIsotropicFrameStatement
import Definitions.hex_83.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerBoundDiagonalExponentsRationalPointStatement
import Definitions.hex_a4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardRationalPointsFixerTorusClassesLeStatement
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SummableOfCount
import Definitions.hex_78.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsDetRationalPointsGodement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.Summ
namespace GlobalTheory.SphEis.Summ
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {j : ℕ}
    (μ : Fin j → ℕ) (m₀ : ℕ) :
    tor F E (fun i => (μ i : ℤ) + -(m₀ : ℤ)) = tor F E (fun i => (μ i : ℤ)) * tor F E (fun _ => -(m₀ : ℤ)) :=
  Units.ext (by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => congrArg Units.val (_root_.zpow_add _ _ _)))
end GlobalTheory.SphEis.Summ
