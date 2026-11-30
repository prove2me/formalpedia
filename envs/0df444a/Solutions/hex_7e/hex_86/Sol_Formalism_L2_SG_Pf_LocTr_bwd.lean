-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocTr.bwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:00:31.517484+00:00
-- url     : https://prove2.me/submissions/6fae7809-69ea-4a9e-96a1-fd7bbad22d40

import Mathlib
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_bb.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocTrDual
import Theorems.hex_7e.hex_0d.Thm_Formalism_L2_SG_Pf_LocTr_isDiffVal_dV
import Theorems.hex_05.hex_a1.Thm_Formalism_L2_SG_Pf_LocTr_single_at
import Theorems.hex_78.hex_22.Thm_Formalism_L2_SG_Pf_LocTr_single_at_ne
import Theorems.hex_0d.hex_51.Thm_Formalism_L2_SG_Pf_LocTr_alg_at
import Theorems.hex_e3.hex_4a.Thm_Formalism_L2_SG_Pf_LocTr_val_coe
import Theorems.hex_34.hex_55.Thm_Formalism_L2_SG_Pf_LocTr_val_int_le
import Theorems.hex_58.hex_cd.Thm_Formalism_L2_SG_Pf_LocTr_trace_int_of
import Theorems.hex_95.hex_9d.Thm_Formalism_L2_SG_Pf_LocTr_sub_at
import Theorems.hex_d4.hex_fb.Thm_Formalism_L2_SG_Pf_LocTr_mem_intAd
import Theorems.hex_48.hex_ba.Thm_Formalism_L2_SG_Pf_LocTr_val_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_55.hex_8d.Thm_PIW_AdelClassFin_DictRing_val_alg
import Theorems.hex_74.hex_35.Thm_PI_DiffGenLoc_UnitaryGroupMassFormula_val_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors WithZero
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocTr
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.LocTr
theorem _root_.solution (x : Fv F v) (hx : Formalism.L2.SG.LocVol.dV v * x ∈ v.adicCompletionIntegers F)
    (y : Fv F v) (hy : y ∈ v.adicCompletionIntegers F) (q : F)
    (hq : singleV F v (x * y) - algebraMap F (Af F) q ∈ Formalism.UG.intAd F) : ∃ n : ℤ, Algebra.trace ℚ F q = n := by
  apply trace_int_of q
  intro d0 hd0

  have hD : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d0)) ≤
      Valued.v (Formalism.L2.SG.LocVol.dV v) := (isDiffVal_dV v).2.1 d0 hd0
  have hI := mem_intAd.mp hq
  apply mem_integers_of_valuation_le_one
  intro w
  rw [← val_alg w, map_mul]
  have had : Valued.v (algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F d0)) ≤ 1 :=
    val_int_le w d0
  by_cases hw : w = v
  · rw [hw] at had ⊢
    have h1 := hI v
    rw [sub_at, alg_at, single_at v] at h1
    have hc : algebraMap F (v.adicCompletion F) q = (q : v.adicCompletion F) := rfl
    have e : algebraMap F (v.adicCompletion F) q * algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d0) =
        x * y * algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d0) -
          (x * y - (q : v.adicCompletion F)) * algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d0) := by
      rw [hc]; ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · have hy' : Valued.v y ≤ 1 := hy
      have hx' : Valued.v (Formalism.L2.SG.LocVol.dV v * x) ≤ 1 := hx
      calc Valued.v (x * y * algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d0))
          = Valued.v x * Valued.v y * Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d0)) := by
            rw [Valuation.map_mul, Valuation.map_mul]
        _ ≤ Valued.v x * 1 * Valued.v (Formalism.L2.SG.LocVol.dV v) := mul_le_mul' (mul_le_mul' le_rfl hy') hD
        _ = Valued.v (Formalism.L2.SG.LocVol.dV v * x) := by rw [mul_one, Valuation.map_mul, mul_comm]
        _ ≤ 1 := hx'
    · rw [Valuation.map_mul]
      exact mul_le_one' h1 had
  · have h1 := hI w
    rw [sub_at, alg_at, single_at_ne v (x * y) hw, zero_sub, Valuation.map_neg] at h1
    have h1' : Valued.v (algebraMap F (w.adicCompletion F) q) ≤ 1 := by
      rw [val_alg w, ← val_coe w]; exact h1
    rw [Valuation.map_mul]
    exact mul_le_one' h1' had
end Formalism.L2.SG.Pf.LocTr
