-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GGPS.altSum_truncInf_eq_diffSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:36:51.095884+00:00
-- url     : https://prove2.me/submissions/8893fafc-62cc-4df8-847c-7b97f559cf80

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_69.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothAutomorphicOpenInvariant
import Theorems.hex_39.hex_65.Thm_GlobalTheory_CompanionTheory_GGPS_conj_unipGL_eq_archExp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_83.hex_2d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_map_altPoint
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_9d.hex_75.Thm_GroundTheory_Automorphic_altSum_eq_sum
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply



set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GGPS
open MeasureTheory Set Filter Topology Function IsDedekindDomain
open AutomorphicForm CuspidalSpectrum
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.GGPS
theorem _root_.solution {r : ℕ} (φ : AdelicGLn.AdelicGL K n → ℂ)
    (x : AdelicGLn.AdelicGL K n) {k : ℕ} (y : Fin k → UPos n r → 𝔸[K]) :
    altSum k (fun s => φ (unipGL (truncInf s) * x)) y 0 =
      diffSum φ x (fun i => conjArch K n x (truncInf (y i))) := by
  rw [altSum_eq_sum, diffSum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [zero_add, zsmul_eq_mul]
  congr 2
  have h1 := conj_unipGL_eq_archExp x (truncInf (altPoint y ε)) fun p => rfl
  have h2 : conjArch K n x (truncInf (altPoint y ε)) =
      altPoint (fun i => conjArch K n x (truncInf (y i))) ε := by
    rw [← truncInfHom_apply, map_altPoint (truncInfHom n r), map_altPoint (conjArch K n x)]
    rfl
  rw [← h2, ← h1]
  group
end GlobalTheory.CompanionTheory.GGPS
