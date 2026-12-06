-- Prove2me | solution 1 for GlobalTheory.PsCo.Pcd.stConjLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:51.688384+00:00
-- url     : https://prove2.me/submissions/20af3c99-5ed4-43cc-9e5d-55f79813ee1f

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Theorems.hex_0f.hex_f4.Thm_GlobalTheory_PsCo_PcdConjLow_diag_mem_K
import Theorems.hex_d8.hex_0f.Thm_GlobalTheory_PsCo_PcdConjLow_mem_K_of_conj
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_PsCo_PcdConjLow_continuous_rM
import Theorems.hex_f3.hex_1f.Thm_GlobalTheory_PsCo_PcdConjLow_rM_of_mem_K
import Theorems.hex_bf.hex_6c.Thm_GlobalTheory_PsCo_PcdConjLow_rM_mul_left
import Theorems.hex_01.hex_93.Thm_GlobalTheory_PsCo_PcdConjLow_mem_K_of_rM
import Theorems.hex_2c.hex_59.Thm_GlobalTheory_PsCo_PcdConjLow_isCompact_rM_le
import Theorems.hex_60.hex_a9.Thm_GlobalTheory_PsCo_PcdConjLow_isRegSS_of_diag
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_93.hex_82.Thm_GlobalTheory_Orb_isProperOrbit_realUJ
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pcd
namespace GlobalTheory.PsCo.Pcd
theorem _root_.solution : GlobalTheory.PsCo.Pc3.StConjLow := by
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
