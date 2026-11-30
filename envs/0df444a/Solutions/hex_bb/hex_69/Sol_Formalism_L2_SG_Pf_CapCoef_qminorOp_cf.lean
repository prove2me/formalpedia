-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CapCoef.qminorOp_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T17:04:01.416601+00:00
-- url     : https://prove2.me/submissions/02d93af6-dc7e-46a9-83e6-68b1e5c63e99

import Mathlib
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_6a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_AdjointEquivalence
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_30.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CapCoefGen
import Theorems.hex_44.hex_0a.Thm_Formalism_L2_SG_Pf_CapCoef_foldr_cf
import Theorems.hex_71.hex_00.Thm_Formalism_FourierDecayAlt_P_A5x8_inner_sum
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_03.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_USum_inner_sum
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CapCoef
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P Q : Matrix (Fin n) (Fin n) ℂ}
namespace Formalism.L2.SG.Pf.CapCoef
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hQP : Q * P = 1) (hPQ : P * Q = 1) (a : H) (T : E)
    (x : smD ε σ) (f : Matrix (Fin n) (Fin n) ℂ → E)
    (hf : ∀ h, hᴴ * (Pᴴ * Jm ε * P) * h = Pᴴ * Jm ε * P → f h = (inner ℂ a (σ (P * h * Q) x)) • T)
    {t : ℕ} (ra cb : Fin t → Fin n) (u : ℂ) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : gᴴ * (Pᴴ * Jm ε * P) * g = Pᴴ * Jm ε * P) :
    Formalism.QuantumDeterminants.qminorOp (Formalism.QuantumDeterminants.EabH (Pᴴ * Jm ε * P)) ra cb u f g =
      (inner ℂ a (σ (P * g * Q) ((Formalism.REAL.qminor (Ec ε σ P Q) ra cb u x : smD ε σ) : H))) • T := by
  unfold Formalism.QuantumDeterminants.qminorOp Formalism.REAL.qminor
  rw [Finset.sum_apply, LinearMap.sum_apply, Submodule.coe_sum, map_sum, inner_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hL1 : (List.ofFn fun k : Fin t => Formalism.QuantumDeterminants.Top (E := E) (Formalism.QuantumDeterminants.EabH (Pᴴ * Jm ε * P)) (u - ((k : ℕ) : ℂ))
      (ra (s k)) (cb k)) = (List.ofFn fun k : Fin t => ((u - ((k : ℕ) : ℂ)), ra (s k), cb k)).map
        fun t => Formalism.QuantumDeterminants.Top (E := E) (Formalism.QuantumDeterminants.EabH (Pᴴ * Jm ε * P)) t.1 t.2.1 t.2.2 := by
    rw [List.map_ofFn]; rfl
  have hL2 : (List.ofFn fun k : Fin t => Formalism.REAL.Tm (Ec ε σ P Q) (u - (k : ℂ)) (ra (s k)) (cb k)) =
      (List.ofFn fun k : Fin t => ((u - ((k : ℕ) : ℂ)), ra (s k), cb k)).map
        fun t => Formalism.REAL.Tm (Ec ε σ P Q) t.1 t.2.1 t.2.2 := by
    rw [List.map_ofFn]; rfl
  rw [Pi.smul_apply, hL1, foldr_cf hσ hQP hPQ a T _ x f hf g hg, hL2]
  rw [show ((Equiv.Perm.sign s : ℤ) : Module.End ℂ (smD ε σ)) = ((Equiv.Perm.sign s : ℤ) : ℂ) • 1 by
    rw [Int.cast_smul_eq_zsmul ℂ, zsmul_eq_mul, mul_one]]
  rw [smul_mul_assoc, one_mul, LinearMap.smul_apply, Submodule.coe_smul, map_smul, inner_smul_right, smul_smul]
end Formalism.L2.SG.Pf.CapCoef
