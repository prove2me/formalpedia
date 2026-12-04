-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.NFB_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:25:54.752247+00:00
-- url     : https://prove2.me/submissions/1f57a047-b960-44b7-bb91-bb3339a9d709

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_e2.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_F_act_sc
import Theorems.hex_b7.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Dabs_pos
import Theorems.hex_8f.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_SB
import Theorems.hex_a4.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_fn_Dpow
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_1b.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_mul
import Theorems.hex_a9.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_sc
import Theorems.hex_cf.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_mul
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_mul
import Theorems.hex_d9.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_sc
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable (hTTp : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (j : M.Ty P → SmQ P.r P.TT) {b : A P (DQ P)} (hb : b ∈ SB L) {i i' d ℓ : ℕ}
    {H : List (A P (DQ P))} (h1 : i + i' = d) (h2 : H.length = ℓ) (h3 : ∀ h ∈ H, h ∈ plusHats L) :
    NFB L j d ℓ (tm L b i i' H) := by
  obtain ⟨Cb, hCb0, Mb, hMb, hactb⟩ := PW_SB hTTp hL hLaw hb
  obtain ⟨v, ⟨F, Fb, hFeq, hF⟩, hv⟩ := fn_Dpow hTTp hL hLaw i i'
  refine ⟨Cb, (Finset.univ : Finset (M.Ty P)).toList.map fun π' => (H, π'), hCb0, fun t ht => ?_, fun π q => ?_⟩
  · obtain ⟨π', _, rfl⟩ := List.mem_map.1 ht; exact ⟨h2, h3⟩
  · have hD : ∀ π', evQ P (actA P (L.Di ^ i * L.Dbi ^ i') (actA P H.prod j) π') q =
        v q * evQ P (actA P H.prod j π') q := fun π' => by
      rw [hFeq, MAx2.R2.act_sc]
      show evQ P (F * actA P H.prod j π') q = _
      rw [MAx2.Jet.evQ_mul, hF]
    have e : evQ P (actA P (tm L b i i' H) j π) q =
        ∑ π', Mb q π π' * (v q * evQ P (actA P H.prod j π') q) := by
      unfold tm
      rw [MAx2.R2.act_mul, MAx2.R2.act_mul, hactb]
      simp only [hD]
    rw [e, List.map_map, ← h1]
    have hsum : (List.map ((fun t => ‖evQ P (actA P t.1.prod j t.2) q‖) ∘ fun π' => (H, π'))
        (Finset.univ : Finset (M.Ty P)).toList).sum = ∑ π', ‖evQ P (actA P H.prod j π') q‖ := by
      rw [Finset.sum_map_toList]; rfl
    rw [hsum, Finset.mul_sum]
    calc ‖∑ π', Mb q π π' * (v q * evQ P (actA P H.prod j π') q)‖ * Dabs q ^ (i + i')
        ≤ (∑ π', ‖Mb q π π' * (v q * evQ P (actA P H.prod j π') q)‖) * Dabs q ^ (i + i') :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (Dabs_pos hTTp.le q).le _)
      _ = ∑ π', ‖Mb q π π'‖ * ‖evQ P (actA P H.prod j π') q‖ * (‖v q‖ * Dabs q ^ (i + i')) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun π' _ => ?_
          rw [norm_mul, norm_mul]; ring
      _ ≤ ∑ π', Cb * ‖evQ P (actA P H.prod j π') q‖ := Finset.sum_le_sum fun π' _ => by
          rw [hv, mul_one]; exact mul_le_mul_of_nonneg_right (hMb q π π') (norm_nonneg _)
end Formalism.FourierDecayAlt.P.MAx3.I4
