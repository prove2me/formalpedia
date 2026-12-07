-- Prove2me | solution 1 for GlobalTheory.T.jacquet_subquotient_char_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:29.625207+00:00
-- url     : https://prove2.me/submissions/72f46e1e-6b50-4ba5-b744-673c52a7766b

import Mathlib
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientCharExists
import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_38.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientCharExistsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4c.hex_aa.Thm_GlobalTheory_ThK_MidJacCell_midJac_detInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.Published.GeometricLemmaFiltration →
    ∀ (a a' l n : ℕ) (h : l + n ≤ a + a') (α β : kˣ →* ℂˣ), GlobalTheory.SplitWeil.IsUnram α → GlobalTheory.SplitWeil.IsUnram β →
    ∀ ρ : GlobalTheory.CuspRep.SmIrr (GL (Fin n) k),
      GlobalTheory.SmGL.IsSubquotient ρ.ρ (GlobalTheory.ThK.MidJac.midJac l n (a + a') h (GlobalTheory.ThK.MidJac.detInd a a' α β)) →
      ∃ x x' j j' : ℕ, x + x' = n ∧ j + j' = l ∧ j + x ≤ a ∧ j' + x' ≤ a' ∧
        GlobalTheory.ThK.DetProd.IsDetProdConst x x'
          (α * GlobalTheory.SmGL.absPow k ((((1 : ℝ) - a) / 2 + j + ((x : ℝ) - 1) / 2 : ℝ) : ℂ))
          (β * GlobalTheory.SmGL.absPow k ((((1 : ℝ) - a') / 2 + j' + ((x' : ℝ) - 1) / 2 : ℝ) : ℂ)) ρ.ρ := by
  first | exact @GlobalTheory.ThK.MidJacCell.midJac_detInd | exact GlobalTheory.ThK.MidJacCell.midJac_detInd | (intros; apply GlobalTheory.ThK.MidJacCell.midJac_detInd <;> assumption)
end _root_.GlobalTheory.T
