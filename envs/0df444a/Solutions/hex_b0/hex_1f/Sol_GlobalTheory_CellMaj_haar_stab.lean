-- Prove2me | solution 1 for GlobalTheory.CellMaj.haar_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:24:28.224164+00:00
-- url     : https://prove2.me/submissions/1e3a01b9-e4e1-484b-bc30-06b9e07e4cc5

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellConv
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_46.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_closedR
import Theorems.hex_3a.hex_95.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_G
import Theorems.hex_ca.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sigmaF
import Theorems.hex_c6.hex_59.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_exists_rho
import Theorems.hex_7d.hex_8e.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_haar_good
import Theorems.hex_b6.hex_8f.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_inj
import Theorems.hex_09.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_lstg
import Theorems.hex_4d.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx3_intR
import Theorems.hex_09.hex_88.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_haar_unique
import Theorems.hex_cc.hex_c0.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_haar_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2b.hex_e0.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_haar_smul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_67.hex_21.Thm_GlobalTheory_BesselPeriodCompare_haar_unique
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_CellRed_exists_setting
import Theorems.hex_08.hex_d3.Thm_GlobalTheory_ThA_OrbSq_haar_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellMaj
open Formalism.FourierDecayAlt
namespace GlobalTheory.CellMaj
theorem _root_.solution {k r : ℕ} (L : LocBessel k r) (hk : 1 ≤ k) {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hγ : γ ∈ UH (Hpk k r)) (hpos : 0 < Gf k r L.z L.z' γ) (hmono : C2.IsMonomial (Zhat k r L.z L.z' γ))
    {μR : Measure (Mt k r)} (hR : IsHaarOn (RStab k r γ) μR) {M : ℝ} (hM : 2 * ((r : ℝ) + 1) ^ 2 < M) :
    B.IsHaarOn (C6.Rset γ) μR ∧ Integrable (fun x : Mt k r => B.gN (Matrix.of x) ^ (-M)) μR := by
  obtain ⟨Bs, hz, hz'⟩ := GlobalTheory.CellRed.exists_setting hk L.hz.1 L.hz'.1 L.hz.2 L.hz'.2
  rw [← hz, ← hz'] at hpos hmono
  obtain ⟨w, d, hd, hZ⟩ := hmono
  have hG : P.Dx2.Rad.Good Bs γ w d := ⟨P.Dx2.Rad.exists_rho Bs hγ hpos hd hZ, P.Dx2.Rad.u_inj Bs hγ hpos hd hZ,
    fun ρ hρ => P.Dx2.Rad.u_lstg Bs hγ hpos hd hZ hρ⟩
  have hRB := P.Dx2.Rad.haar_good Bs hγ hd hG
  have hu : IsUnit γ.det := P.Dx2.OrbJ.isUnit_of_G hγ
  obtain ⟨c, c0, ct, hc⟩ := GlobalTheory.BesselPeriodCompare.haar_unique (P.Dx2.OrbJ.closedR hu) (μ := μR)
    (ν := Formalism.FourierDecayAlt.D.muR Bs γ w) hR ⟨P.Dx2.OrbJ.sigmaF hRB, hRB.ne_zero, hRB.conc, hRB.left⟩
  rw [hc]
  exact ⟨GlobalTheory.ThA.OrbSq.haar_smul hRB c0 ct, (P.Dx3.intR Bs hγ hd hG hM).smul_measure ct⟩
end GlobalTheory.CellMaj
