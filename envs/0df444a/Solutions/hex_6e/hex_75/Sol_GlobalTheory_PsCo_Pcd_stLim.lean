-- Prove2me | solution 1 for GlobalTheory.PsCo.Pcd.stLim
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:04:11.706015+00:00
-- url     : https://prove2.me/submissions/59aa9447-60a5-420f-9ce2-df322a6130f9

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Definitions.hex_f0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StR
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDen
import Definitions.hex_67.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDiagReNonneg
import Definitions.hex_53.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StExpDeriv
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
import Definitions.hex_f9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StConstHolds
import Mathlib
import Definitions.hex_5d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFamF
import Theorems.hex_93.hex_82.Thm_GlobalTheory_Orb_isProperOrbit_realUJ
import Theorems.hex_89.hex_23.Thm_GlobalTheory_PsCo_Pc3_stConst_holds
import Theorems.hex_07.hex_2b.Thm_GlobalTheory_PsCo_Pc3_stEB
import Theorems.hex_38.hex_10.Thm_GlobalTheory_PsCo_Pc3_stExpDeriv
import Theorems.hex_93.hex_83.Thm_GlobalTheory_PsCo_Pc3_stExpLow
import Theorems.hex_c3.hex_db.Thm_GlobalTheory_PsCo_Pc3_stPolar
import Theorems.hex_91.hex_60.Thm_GlobalTheory_PsCo_Pc3_stR
import Theorems.hex_0a.hex_15.Thm_GlobalTheory_PsCo_Pcd_stFamBlow
import Theorems.hex_0d.hex_bb.Thm_GlobalTheory_PsCo_Pcd_stLim_of
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_PsCo_PcdConjLow_continuous_rM
import Theorems.hex_0f.hex_f4.Thm_GlobalTheory_PsCo_PcdConjLow_diag_mem_K
import Theorems.hex_2c.hex_59.Thm_GlobalTheory_PsCo_PcdConjLow_isCompact_rM_le
import Theorems.hex_60.hex_a9.Thm_GlobalTheory_PsCo_PcdConjLow_isRegSS_of_diag
import Theorems.hex_d8.hex_0f.Thm_GlobalTheory_PsCo_PcdConjLow_mem_K_of_conj
import Theorems.hex_01.hex_93.Thm_GlobalTheory_PsCo_PcdConjLow_mem_K_of_rM
import Theorems.hex_bf.hex_6c.Thm_GlobalTheory_PsCo_PcdConjLow_rM_mul_left
import Theorems.hex_f3.hex_1f.Thm_GlobalTheory_PsCo_PcdConjLow_rM_of_mem_K
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Orbital
variable {H : Type} [Group H]
end Orbital
end GlobalTheory.Orb
end
end
section
section
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM)
namespace GlobalTheory.PsCo.Pcd
theorem stConjLow : GlobalTheory.PsCo.Pc3.StConjLow := by
  intro n ε s d hs hd δ hδ
  have hreg := GlobalTheory.PsCo.PcdConjLow.isRegSS_of_diag s d hs hd
  obtain ⟨C, hC, hCp⟩ := GlobalTheory.Orb.isProperOrbit_realUJ hreg _ (GlobalTheory.PsCo.PcdConjLow.isCompact_rM_le (ε := ε) 1)
  have hconj : ∀ t ∈ GlobalTheory.Orb.cent s, t⁻¹ * s * t = s := by
    intro t ht
    have h1 : t * s = s * t := GlobalTheory.Orb.mem_cent.1 ht
    rw [mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel, one_mul]
  have hcK : ∀ t ∈ GlobalTheory.Orb.cent s, t ∈ KG ε := by
    intro t ht
    refine GlobalTheory.PsCo.PcdConjLow.mem_K_of_conj s t d hs hd ?_
    rw [hconj t ht]
    exact GlobalTheory.PsCo.PcdConjLow.diag_mem_K s d hs
  have hφc : Continuous fun x : UJ ε => rM ε (toM (x⁻¹ * s * x)) :=
    GlobalTheory.PsCo.PcdConjLow.continuous_rM.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hφ0 : ∀ x : UJ ε, 0 ≤ rM ε (toM (x⁻¹ * s * x)) := fun x => by
    unfold GlobalTheory.PsCo.Pc1.rM; positivity
  have hD : IsCompact (C ∩ {x : UJ ε | δ ≤ rM ε (toM x)}) :=
    hC.inter_right (isClosed_le continuous_const GlobalTheory.PsCo.PcdConjLow.continuous_rM)
  have key : ∀ x : UJ ε, rM ε (toM (x⁻¹ * s * x)) ≤ 1 → δ < rM ε (toM x) →
      ∃ y ∈ C ∩ {x : UJ ε | δ ≤ rM ε (toM x)}, rM ε (toM (y⁻¹ * s * y)) = rM ε (toM (x⁻¹ * s * x)) := by
    intro x hx1 hx2
    obtain ⟨t, ht, htC⟩ := hCp x hx1
    refine ⟨t * x, ⟨htC, ?_⟩, ?_⟩
    · show δ ≤ rM ε (toM (t * x))
      rw [GlobalTheory.PsCo.PcdConjLow.rM_mul_left t x (hcK t ht)]
      exact hx2.le
    · have e : (t * x)⁻¹ * s * (t * x) = x⁻¹ * (t⁻¹ * s * t) * x := by group
      rw [e, hconj t ht]
  rcases (C ∩ {x : UJ ε | δ ≤ rM ε (toM x)}).eq_empty_or_nonempty with hDe | hDn
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_contra hc
    push_neg at hc
    obtain ⟨y, hy, -⟩ := key x hx hc
    rw [hDe] at hy
    exact hy
  · obtain ⟨x0, hx0, hmin⟩ := hD.exists_isMinOn hDn hφc.continuousOn
    have hpos : 0 < rM ε (toM (x0⁻¹ * s * x0)) := by
      rcases (hφ0 x0).lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 : x0⁻¹ * s * x0 ∈ KG ε := GlobalTheory.PsCo.PcdConjLow.mem_K_of_rM _ h.symm
        have h2 := GlobalTheory.PsCo.PcdConjLow.mem_K_of_conj s x0 d hs hd h1
        have h3 := GlobalTheory.PsCo.PcdConjLow.rM_of_mem_K x0 h2
        have h4 : δ ≤ rM ε (toM x0) := hx0.2
        linarith
    refine ⟨min 1 (rM ε (toM (x0⁻¹ * s * x0)) / 2), by positivity, fun x hx => ?_⟩
    by_contra hc
    push_neg at hc
    obtain ⟨y, hy, hyx⟩ := key x (hx.trans (min_le_left _ _)) hc
    have h1 : rM ε (toM (x0⁻¹ * s * x0)) ≤ rM ε (toM (y⁻¹ * s * y)) := hmin hy
    have h2 := min_le_right 1 (rM ε (toM (x0⁻¹ * s * x0)) / 2)
    linarith
end GlobalTheory.PsCo.Pcd
end
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pcd
theorem solution : GlobalTheory.PsCo.Pc1.StLim := by
  exact stLim_of GlobalTheory.PsCo.Pc3.stEB GlobalTheory.PsCo.Pc3.stR GlobalTheory.PsCo.Pc3.stPolar GlobalTheory.PsCo.Pc3.stExpLow GlobalTheory.PsCo.Pc3.stExpDeriv GlobalTheory.PsCo.Pcd.stConjLow GlobalTheory.PsCo.Pcd.stFamBlow GlobalTheory.PsCo.Pc3.stConst_holds
