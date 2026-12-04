-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCountEx.isUp_sconj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:36:26.130375+00:00
-- url     : https://prove2.me/submissions/936b2ada-d3fc-4e49-a8fc-ef7e94da4be4

import Mathlib
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_01.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TargetFact
import Theorems.hex_50.hex_1b.Thm_Formalism_L2_SG_Pf_AtPt_isUp_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCountEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type*} [CommRing K] {n : ℕ}
namespace Formalism.L2.SG.Pf.PCountEx
theorem _root_.solution {S X : Matrix (Fin n) (Fin n) K} (s d d' : Fin n → K) (hS : S = Matrix.diagonal s)
    (hs : ∀ a, s a * s a = 1) (hd : ∀ a, d a * d' a = 1) (hX : IsUp X) :
    IsUp (S * Matrix.diagonal d * X * Matrix.diagonal d' * S) := by
  have e : S * Matrix.diagonal d * X * Matrix.diagonal d' * S =
      Matrix.diagonal (fun a => s a * d a) * X * Matrix.diagonal (fun a => d' a * s a) := by
    rw [hS, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc _ (Matrix.diagonal d'), Matrix.diagonal_mul_diagonal]
  rw [e]
  exact isUp_conj hX _ _ fun a => by
    calc s a * d a * (d' a * s a) = (d a * d' a) * (s a * s a) := by ring
      _ = 1 := by rw [hd, hs, one_mul]
end Formalism.L2.SG.Pf.PCountEx
