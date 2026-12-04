-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.modK_uP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:53:05.468459+00:00
-- url     : https://prove2.me/submissions/0f1d5e65-646a-43c7-aaae-d9c24f87310c

import Mathlib
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKSN
import Theorems.hex_af.hex_a7.Thm_Formalism_L2_SG_Pf_LMK_alg_mem_R
import Theorems.hex_f7.hex_c2.Thm_P2M_Formalism_L2_SG_Pf_LMK__E_nat_42686b6c556e
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_e9.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_modK_unitR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_70.Thm_Formalism_MainNotions_BridgeLemma_oth_ne_zero
import Theorems.hex_72.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_oth_not_dvd
import Theorems.hex_7f.hex_19.Thm_Formalism_MainNotions_BridgeLemma_unitAt_eq
import Theorems.hex_f2.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_v_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (hA : ∀ p, Agree δ M p) (p : PlF D) : A5.modK (M p).R ((D.s.atP p).ιE (uP p : D.host.E)) = 1 := by
  have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK (M p) (hA p).1
  have hv := Formalism.MainNotions.BridgeLemma.v_nat p _ (Formalism.MainNotions.BridgeLemma.oth_not_dvd p)
  set b : (D.s.atP p).Fp := ((Formalism.MainNotions.BridgeLemma.oth p : ℕ) : (D.s.atP p).Fp) with hbdef
  have hb0 : b ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hb1 : b ∈ 𝒪[(D.s.atP p).Fp] := by rw [Valuation.mem_integer_iff, hv]
  have hb2 : b⁻¹ ∈ 𝒪[(D.s.atP p).Fp] := by rw [Valuation.mem_integer_iff, map_inv₀, hv, inv_one]
  have hoE : ((Formalism.MainNotions.BridgeLemma.oth p : ℕ) : D.host.E) ≠ 0 := by exact_mod_cast Formalism.MainNotions.BridgeLemma.oth_ne_zero p
  have huo : (uP p : D.host.E) * ((Formalism.MainNotions.BridgeLemma.oth p : ℕ) : D.host.E) = 1 := by
    rw [Formalism.MainNotions.BridgeLemma.unitAt_eq]
    push_cast
    exact inv_mul_cancel₀ hoE
  have e1 : (D.s.atP p).ιE (uP p : D.host.E) = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b⁻¹ := by
    calc (D.s.atP p).ιE (uP p : D.host.E)
        = (D.s.atP p).ιE (uP p : D.host.E) * (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b *
            algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hb0, map_one, mul_one]
      _ = (D.s.atP p).ιE ((uP p : D.host.E) * ((Formalism.MainNotions.BridgeLemma.oth p : ℕ) : D.host.E)) *
            algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b⁻¹ := by
          rw [map_mul, ιE_nat, ← hbdef]; ring
      _ = _ := by rw [huo, map_one, one_mul]
  rw [e1]
  exact Formalism.FourierDecayAlt.P.OrbitalIntegralReduction.modK_unitR (alg_mem_R (M := M) p hb2) (alg_mem_R (M := M) p hb1)
    (by rw [← map_mul, inv_mul_cancel₀ hb0, map_one])
end Formalism.L2.SG.Pf.LMK
