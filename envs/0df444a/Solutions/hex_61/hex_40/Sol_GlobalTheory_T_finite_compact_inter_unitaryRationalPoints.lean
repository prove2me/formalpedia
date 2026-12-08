-- Prove2me | solution 1 for GlobalTheory.T.finite_compact_inter_unitaryRationalPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:08:35.473675+00:00
-- url     : https://prove2.me/submissions/109f5500-4923-42fa-a315-b5d0d58c8bf0

import Mathlib
import Definitions.hex_3c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCompactInterUnitaryRationalPoints
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_df.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCompactInterUnitaryRationalPointsStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_be.hex_4b.Thm_GlobalTheory_SphEis_compact_inter_ratPts_finite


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (K : Set (GAd σ J)), IsCompact K → (K ∩ ratPts σ J).Finite := by
  first | exact @GlobalTheory.SphEis.compact_inter_ratPts_finite | exact GlobalTheory.SphEis.compact_inter_ratPts_finite | (intros; apply GlobalTheory.SphEis.compact_inter_ratPts_finite <;> assumption)
end _root_.GlobalTheory.T
