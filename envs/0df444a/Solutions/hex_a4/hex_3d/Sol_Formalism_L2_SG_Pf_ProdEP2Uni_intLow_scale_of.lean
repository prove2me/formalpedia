-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Uni.intLow_scale_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:33:05.71328+00:00
-- url     : https://prove2.me/submissions/80f95c8e-4c78-4103-a27a-bc7250599473

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
import Theorems.hex_56.hex_d6.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_dg_entry
import Theorems.hex_82.hex_8e.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_pow_inv_pow
import Theorems.hex_4e.hex_f9.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_pow_scale
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_ce.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_alg_mem_R
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_18.hex_d3.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_pow_mem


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
open NumberField ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.ProdEP2Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Uni
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) {p : PlF D}
variable {a : (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.ProdEP2Uni
theorem _root_.solution (ha : a ≠ 0) (haO : a ∈ 𝒪[(D.s.atP p).Fp]) {l : MP p} (hl : IsLoUni l)
    (hR : ∀ i j, algebraMap _ (D.s.atP p).Ep a * l i j ∈ (M p).R) :
    TieN.IntLow (M p) (dg (algebraMap _ _ a) * l * dg (algebraMap _ _ a⁻¹)) := by
  haveI := (D.s.atP p).lf
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · rw [dg_entry, (hl i i).2 rfl, mul_one, mul_comm, pow_inv_pow ha]
  · rw [dg_entry, (hl i j).1 hij, mul_zero, zero_mul]
  · rw [dg_entry]
    rcases lt_trichotomy (j : ℕ) i with h | h | h
    · rw [mul_right_comm, pow_scale ha h.le]
      obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) - j = k + 1 := ⟨(i : ℕ) - j - 1, by omega⟩
      rw [hk, pow_succ, mul_assoc]
      exact (M p).R.mul_mem ((M p).R.pow_mem (alg_mem_R (M p) ⟨a, haO⟩) _) (hR i j)
    · have hij : j = i := Fin.ext h
      subst hij
      rw [(hl j j).2 rfl, mul_one, mul_comm, pow_inv_pow ha]
      exact (M p).R.one_mem
    · rw [(hl i j).1 h, mul_zero, zero_mul]
      exact (M p).R.zero_mem
end Formalism.L2.SG.Pf.ProdEP2Uni
