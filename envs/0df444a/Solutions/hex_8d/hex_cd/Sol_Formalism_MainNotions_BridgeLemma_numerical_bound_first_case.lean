-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.numerical_bound_first_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:43:48.366128+00:00
-- url     : https://prove2.me/submissions/4fd1c929-d323-42dd-9ae8-ce9d2ac33bbf

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_09.hex_ff.Thm_Formalism_MainNotions_BridgeLemma_local_error_term_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_36.hex_58.Thm_P2M_Formalism_HermitianLatticeCounting_P_minBoundFirst__4de30799fb86


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k r : ℕ) (Ca C δ G T g v t Dr la lc pa pc hs Jop dim : ℝ)
    (hk : r + 2 ≤ k) (hkπ : Real.exp 1 * Real.pi ≤ k) (hCa : 0 < Ca) (hCaC : Ca ≤ C) (hCk : C ≤ k)
    (hδ : (r : ℝ) + 2 ≤ δ * k) (hG : 0 < G) (hT : 0 < T) (hg : 0 < g) (hv : 1 ≤ v) (ht : 0 < t) (hDr : 0 < Dr)
    (hlac : la ≤ lc) (hpa : 1 ≤ pa) (hpac : pa ≤ pc) (hhs : 0 ≤ hs) (hJop : 0 ≤ Jop) (hdim : 0 < dim)
    (hDl : Dr ^ (2 * r + 4) ≤ la) (hL2 : nv k r G T g v * hs / dim ≤ la * t⁻¹ ^ k)
    (hABS : Jop ≤ pa * (Ca / (k * v)) ^ (r * (k - 2 - r)) * Dr⁻¹ ^ (k - 2 - r)) (hrank : hs ≤ dim * Jop ^ 2) :
    nv k r G T g v * hs / dim ≤
      lc * pc ^ 2 * t⁻¹ ^ k * (min 1 (G / (T * Dr ^ 2) * t * g⁻¹ ^ (2 * r + 2) * (C / k) ^ (2 * (r : ℝ) * (1 - δ)))) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hv0 : 0 < v := by linarith
  have hcond : (Real.exp 1 * Real.pi / (k * v)) ^ k * v⁻¹ ^ (2 * r * (k - 2 - r)) ≤ 1 := by
    refine mul_le_one₀ (pow_le_one₀ (by positivity) ?_) (by positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hv))
    rw [div_le_one (by positivity)]
    nlinarith
  have h := Formalism.HermitianLatticeCounting.P.minBoundFirst' k r Ca G T g v t Dr la pa (Real.sqrt hs) Jop dim hk hCa hG hT hg hv0 ht hDr hpa
    hdim hJop (Real.sqrt_nonneg _) hcond hDl (by rw [Real.sq_sqrt hhs]; exact hL2) hABS
    (by rw [Real.sq_sqrt hhs]; exact hrank)
  rw [Real.sq_sqrt hhs] at h
  refine h.trans ?_
  have hla : 0 ≤ la := le_trans (by positivity) hDl
  have hx := local_error_term_le k r Ca C δ (G / (T * Dr ^ 2)) t g hk hCa hCaC hCk hδ (by positivity) ht.le hg.le
  have hx0 : 0 ≤ Formalism.HermitianLatticeCounting.LatticeSumBounds.xv k r Ca (G / (T * Dr ^ 2)) t g := by unfold Formalism.HermitianLatticeCounting.LatticeSumBounds.xv; positivity
  have hmin : min 1 (Formalism.HermitianLatticeCounting.LatticeSumBounds.xv k r Ca (G / (T * Dr ^ 2)) t g) ≤
      min 1 (G / (T * Dr ^ 2) * t * g⁻¹ ^ (2 * r + 2) * (C / k) ^ (2 * (r : ℝ) * (1 - δ))) :=
    min_le_min le_rfl hx
  have hmin0 : 0 ≤ min 1 (Formalism.HermitianLatticeCounting.LatticeSumBounds.xv k r Ca (G / (T * Dr ^ 2)) t g) := le_min zero_le_one hx0
  have hlc : 0 ≤ lc := hla.trans hlac
  have hpc : 0 ≤ pc := le_trans zero_le_one (hpa.trans hpac)
  gcongr
end Formalism.MainNotions.BridgeLemma
