-- Prove2me | solution 1 for PositivityTheory.ThKW.LatH.dblT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:32.980229+00:00
-- url     : https://prove2.me/submissions/d7f5b772-dedd-49d2-a253-7f6e2a4cc127

import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpace
import Definitions.hex_1e.hex_dd.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_RowsStackRight
import Theorems.hex_f1.hex_f3.Thm_PositivityTheory_ThKW_rows_stack_left
import Theorems.hex_65.hex_c7.Thm_PositivityTheory_ThKW_rows_stack_right
import Theorems.hex_23.hex_22.Thm_PositivityTheory_ThKW_stack_rows
import Theorems.hex_51.hex_8a.Thm_PositivityTheory_ThKW_hRat_dbl
import Theorems.hex_7e.hex_ec.Thm_PositivityTheory_ThKW_hRat_zero_right
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
namespace PositivityTheory.ThKW
namespace LatH
theorem _root_.solution (h : LatH σ JS JT ξ₀) : LatH σ JS (GlobalTheory.WeilSchrodinger.DblTargetF.dblG JT) ξ₀ := by
  obtain ⟨Λ, ⟨h1, h2⟩, h3⟩ := h
  have hm : ∀ M, M ∈ (Λ.prod Λ).map stackL ↔ rowsL (Fin.castAdd nT) M ∈ Λ ∧ rowsL (Fin.natAdd nT) M ∈ Λ := fun M =>
    ⟨by
      rintro ⟨p, hp, rfl⟩
      rw [rows_stack_left, rows_stack_right]
      exact hp, fun H => ⟨(_, _), H, stack_rows M⟩⟩
  refine ⟨(Λ.prod Λ).map stackL, ⟨(h1.prod h1).map _, fun M => ?_⟩, fun M => ⟨fun hM M' hM' => ?_, fun H => (hm _).2 ⟨?_, ?_⟩⟩⟩
  · obtain ⟨N, hN, a⟩ := h2 (rowsL (Fin.castAdd nT) M)
    obtain ⟨N', hN', b⟩ := h2 (rowsL (Fin.natAdd nT) M)
    refine ⟨N * N', Nat.mul_pos hN hN', (hm _).2 ⟨?_, ?_⟩⟩
    · rw [map_nsmul, mul_comm, mul_smul]
      exact nsmul_mem a _
    · rw [map_nsmul, mul_smul]
      exact nsmul_mem b _
  · obtain ⟨a, ha⟩ := (h3 _).1 ((hm _).1 hM).1 _ ((hm _).1 hM').1
    obtain ⟨b, hb⟩ := (h3 _).1 ((hm _).1 hM).2 _ ((hm _).1 hM').2
    exact ⟨a - b, by rw [hRat_dbl, mul_sub, map_sub, ha, hb, Int.cast_sub]⟩
  · refine (h3 _).2 fun M' hM' => ?_
    obtain ⟨a, ha⟩ := H (stackL (M', 0)) ⟨_, ⟨hM', Λ.zero_mem⟩, rfl⟩
    rw [hRat_dbl, rows_stack_left, rows_stack_right, hRat_zero_right, sub_zero] at ha
    exact ⟨a, ha⟩
  · refine (h3 _).2 fun M' hM' => ?_
    obtain ⟨a, ha⟩ := H (stackL (0, M')) ⟨_, ⟨Λ.zero_mem, hM'⟩, rfl⟩
    rw [hRat_dbl, rows_stack_left, rows_stack_right, hRat_zero_right, zero_sub, mul_neg, map_neg] at ha
    exact ⟨-a, by rw [Int.cast_neg, ← ha, neg_neg]⟩
end LatH
end PositivityTheory.ThKW
