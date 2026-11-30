-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.integrable_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:12.196131+00:00
-- url     : https://prove2.me/submissions/686156b6-981b-40ca-9271-3dc26d9e1e4a

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_c8.hex_7b.Thm_Formalism_FourierDecayAlt_P_Ux13_continuous_psiH
import Theorems.hex_10.hex_69.Thm_Formalism_FourierDecayAlt_P_Ux13_continuous_zjH
import Theorems.hex_64.hex_99.Thm_Formalism_FourierDecayAlt_P_aux_statement_17


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution {n : ℕ} (β : ℂ) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0)
    (Ψ : G.Mat n → V) (hΨ : KCls Ψ) :
    Integrable (fun η : U.XiH n 0 σ => U.psiH β σ η • Ψ (U.ZjH σ d η (fun x => x.elim0))) (U.muXiH n 0 σ) := by
  obtain ⟨hs, hc, _⟩ := hΨ
  have : OpensMeasurableSpace (U.XiH n 0 σ) := by unfold U.XiH; exact Prod.opensMeasurableSpace
  have : IsFiniteMeasureOnCompacts (volume : Measure (U.XiH n 0 σ)) := by
    unfold U.XiH; infer_instance
  change Integrable _ (volume : Measure (U.XiH n 0 σ))
  have hcont : Continuous (fun η : U.XiH n 0 σ => U.psiH β σ η • Ψ (U.ZjH σ d η (fun x => x.elim0))) :=
    (Ux13.continuous_psiH β σ).smul (hs.continuous.comp (Ux13.continuous_zjH σ d _))
  obtain ⟨C, hC⟩ := Formalism.FourierDecayAlt.P.aux_statement_17 n 0 σ d hd
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport Ψ) from hc).isBounded.exists_norm_le
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : U.XiH n 0 σ) (|C| * (max R 0) ^ n)) ?_
  intro η hη
  by_contra hne
  have hΨne : Ψ (U.ZjH σ d η (fun x => x.elim0)) ≠ 0 := fun h0 => hne (by rw [h0, smul_zero])
  have hmem : (U.ZjH σ d η (fun x => x.elim0) : G.Mat n) ∈ tsupport Ψ :=
    subset_tsupport _ (Function.mem_support.mpr hΨne)
  have hmx : U.mx (U.ZjH σ d η (fun x => x.elim0)) ≤ max R 0 :=
    le_trans (hR _ hmem) (le_max_left _ _)
  have hmx0 : 0 ≤ U.mx (U.ZjH σ d η (fun x => x.elim0)) := norm_nonneg _
  have hpow : U.mx (U.ZjH σ d η (fun x => x.elim0)) ^ n ≤ (max R 0) ^ n := pow_le_pow_left₀ hmx0 hmx n
  obtain ⟨h1, h2, h3, h4, _⟩ := hC η (fun x => x.elim0)
  have hb : ∀ t : ℝ, t ≤ C * U.mx (U.ZjH σ d η (fun x => x.elim0)) ^ n → t ≤ |C| * (max R 0) ^ n := by
    intro t ht
    refine le_trans ht (le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hmx0 n)) ?_)
    exact mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
  apply hη
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨hb _ h1, hb _ h2⟩, norm_prod_le_iff.mpr ⟨hb _ h3, hb _ h4⟩⟩
end Formalism.FourierDecayAlt.P.PBJ.Fub
