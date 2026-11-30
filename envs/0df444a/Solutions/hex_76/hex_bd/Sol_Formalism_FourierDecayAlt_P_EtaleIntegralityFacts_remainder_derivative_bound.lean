-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.remainder_derivative_bound
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:02:50.546082+00:00
-- url     : https://prove2.me/submissions/8c46ff69-fcf8-40cb-af2b-74cd7520d04d

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_fa.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionCriticalPoints
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_75.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RemainderNormLeStrictUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_bd.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardCharacterExists
import Definitions.hex_ff.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourierUniquenessMirabolic
import Definitions.hex_db.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeakApproximationGL
import Definitions.hex_89.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WhittakerVanishingImpliesZero
import Definitions.hex_d3.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CuspidalIrreducibleSubrep
import Definitions.hex_69.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionDerivatives
import Definitions.hex_fc.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EtaleIntegralityFacts
import Theorems.hex_3f.hex_36.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_powle
import Theorems.hex_b7.hex_f0.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mulQ
import Theorems.hex_91.hex_3b.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sumQ
import Theorems.hex_97.hex_92.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_rm_DB
import Theorems.hex_77.hex_25.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_pow_DB
import Theorems.hex_65.hex_86.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_tpow_DB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
open Formalism.FourierDecayAlt.G Matrix Filter Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m q : ℕ} {tt : E → ℂ}
  {xx : E → Fin (m + 1) → ℂ} {yy : E → UT (m + 2) → ℂ} {u : E} {Q : ℝ}
namespace Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
theorem _root_.solution (h1Q : 1 ≤ Q) (h2 : (2 : ℝ) ^ q ≤ Q) (hm : ((m : ℝ) + 1) ≤ Q) (ht : DB q tt u Q 1)
    (hx : ∀ k, DB q (fun v => xx v k) u Q 1) (hy : ∀ e, DB q (fun v => yy v e) u Q 1) :
    DB q (fun v => r1XY m (tt v) (xx v, yy v)) u (Q ^ (3 * m + 4)) 1 := by
  have hQ0 : 0 ≤ Q := le_trans (by positivity) h2
  simp only [r1XY]
  refine DB.sumQ (a := 3 * m + 3) _ (fun j hj => ?_) zero_le_one hQ0 (by simp; linarith)
  have hj' := Finset.mem_range.mp hj
  have h3 := DB.sumQ (Finset.univ : Finset (Fin m))
    (fun k _ => (rm_DB hQ0 hx hy k).mulQ (pow_DB h2 hm hx hy j k.succ) zero_le_one h2) zero_le_one hQ0
    (by simp; linarith)
  exact (h3.mulQ (tpow_DB h2 ht (m - 1 - j)) zero_le_one h2).powle h1Q (by omega) zero_le_one
end Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
