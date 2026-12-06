-- Prove2me | solution 2 for PositivityTheory.ThK.PT.isEv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:44:15.829708+00:00
-- url     : https://prove2.me/submissions/66d63de8-c88d-4ae3-bb06-80c8c017e96d

import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_VacAny_at_mul_right
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_6f.hex_d1.Thm_PositivityTheory_ThKH_Iwas_at_mul_right
import Theorems.hex_1c.hex_4d.Thm_PositivityTheory_ThKH_Iwas_at_transpose
import Theorems.hex_32.hex_e9.Thm_PositivityTheory_ThKH_Iwas_comp_sgE
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open PositivityTheory.ThK.PT
attribute [local instance] GlobalTheory.LocalData.complRel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
attribute [local instance] PositivityTheory.ThK.PT.locField
attribute [local instance] PositivityTheory.ThK.PT.charZeroFv
attribute [local instance] PositivityTheory.ThK.PT.invTwoFv
attribute [local instance] PositivityTheory.ThK.PT.modTopEv
variable {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {χX χW : Chr F E} {om : Rep σ X W} {v : Pl F}
  {ψv : AddChar (Fv F v) ℂ} {dv : Darboux (symp (R := Fv F v) (cV σ v) (-1) (locM X.J v) (locM W.J v)) (Fin n × Fin d)}
  {χXv χWv : (Ev E v)ˣ →* Circle} {omv : UG (cV σ v) (locM X.J v) × UG (cV σ v) (locM W.J v) →* Module.End ℂ (Fn F n d v)}
  (L : IsLocPair M ψ χX χW om v ψv dv χXv χWv omv)
include L
namespace PositivityTheory.ThK.PT
theorem _root_.solution {m : ℕ} {Cy : Matrix (Fin d) (Fin m) (AE F E)} (hC : At (evFin F v) Cy) {l : Fn F n d v →ₗ[ℂ] ℂ}
    (hl : IsEvAt M ψ v Cy l) (h0 : ∃ φ ∈ SB _, l φ ≠ 0) : IsEv (cV σ v) ψv dv (Cy.map (compFin F E v)) l := by
  refine ⟨h0, fun z φ hφ => ?_⟩
  have e : (z.map (ThKH.Iwas.sgE E v) * Cyᵀ).map (compFin F E v) = z * (Cy.map (compFin F E v))ᵀ := by
    rw [Matrix.map_mul, Matrix.transpose_map]
    congr 1
    exact Matrix.ext fun i j => ThKH.Iwas.comp_sgE _
  rw [← e]
  exact hl _ φ hφ _ (L.Heisenberg₂ _ (ThKH.Iwas.at_mul_right _ (ThKH.Iwas.at_transpose hC)) φ hφ)
end PositivityTheory.ThK.PT
