-- Prove2me | solution 1 for GlobalTheory.KernelSeminorm.absFin_mul_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:38:09.691994+00:00
-- url     : https://prove2.me/submissions/9a234209-8550-487e-b615-e099a52ef48e

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_AdelicU_absFin_le_normFin
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_AdelicU_le_htOf
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_AdelicU_normFin_mul_le
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.AdelicU.HeightProper
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.KernelSeminorm
theorem _root_.solution {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (a : GL m (AF F ⊗[F] E))
    (b : GL n (AF F ⊗[F] E)) (u : Matrix m n (AF F ⊗[F] E)) (v : HeightOneSpectrum (𝓞 F))
    (hu : ∀ i j, absFin F v (compFin F E v (u i j)) ≤ 1) (i : m) (j : n) :
    absFin F v (compFin F E v ((a.1 * u * b.1) i j)) ≤ htFin F v (bc (compFin F E v) a) * htFin F v (bc (compFin F E v) b) := by
  refine (absFin_le_normFin F v ((a.1 * u * b.1).map (compFin F E v)) i j).trans ?_
  rw [Matrix.map_mul, Matrix.map_mul]
  refine (normFin_mul_le _ v _ _).trans (mul_le_mul' ((normFin_mul_le _ v _ _).trans ?_) (le_htOf _ (bc (compFin F E v) b)))
  exact (mul_le_of_le_one_right' ((normFin_le_iff _ v).2 hu)).trans (le_htOf _ (bc (compFin F E v) a))
end GlobalTheory.KernelSeminorm
