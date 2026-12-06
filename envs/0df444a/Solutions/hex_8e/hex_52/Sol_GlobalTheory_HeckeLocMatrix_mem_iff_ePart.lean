-- Prove2me | solution 1 for GlobalTheory.HeckeLocMatrix.mem_iff_ePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:45:47.62209+00:00
-- url     : https://prove2.me/submissions/a8e6d43d-4463-404b-87d2-fb81a7db49b1

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneSubIdempotentSmulMemCompletionPrimeMul
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalHeckeMatrixIntermediateLattice
import Theorems.hex_0f.hex_58.Thm_GlobalTheory_HeckeLocMatrix_smul_mem_hat
import Theorems.hex_26.hex_20.Thm_GlobalTheory_HeckeLocMatrix_span_smul_top
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4b.hex_98.Thm_GlobalTheory_AdLat_Scale_smul_mem_hat
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_dc.hex_8f.Thm_GlobalTheory_ComplOffPlace_one_sub_smul_mem
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_84.hex_db.Thm_GlobalTheory_SplitPlace_idem_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix
open GlobalTheory GlobalTheory.HeckeLocMatrix
open Formalism.L2.Theta
open scoped TensorProduct
namespace GlobalTheory.HeckeLocMatrix
theorem _root_.solution (D : D7) (P : Formalism.L2.DIV.Pl D.host.E) (e : AE D) {n : ℕ}
    (Λ M : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (he : IsIdemAt e P) (hfg : Λ.FG)
    (hsp : Submodule.span D.host.E (Λ : Set (Fin n → D.host.E)) = ⊤)
    (hPM : P.asIdeal • Λ ≤ M) (hMΛ : M ≤ Λ) (x : Fin n → D.host.E) (hx : x ∈ Λ) :
    x ∈ M ↔ finPart D e • (GlobalTheory.AdLat.fv D.host.F x : Fin n → GlobalTheory.SplitPlace.RF D) ∈
      GlobalTheory.AdLat.hat D.host.F (M : Set (Fin n → D.host.E)) := by
  have hMfg : M.FG := by
    have hN : IsNoetherian (𝓞 D.host.E) Λ := isNoetherian_of_fg_of_noetherian _ hfg
    have hc := (IsNoetherian.noetherian (M.comap Λ.subtype)).map Λ.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 hMΛ] at hc
  have hMsp : Submodule.span D.host.E (M : Set (Fin n → D.host.E)) = ⊤ :=
    eq_top_iff.2 ((span_smul_top P _ hsp).symm.le.trans (Submodule.span_mono hPM))
  have hrat := (GlobalTheory.AdLat.hat_rational_points_and_approx D.host.F D.host.E n M hMfg hMsp).1
  have hint : finPart D e ∈ intAE D := GlobalTheory.SplitPlace.idem_mem he.1.1
  constructor
  · intro hm
    exact smul_mem_hat D M hint ((hrat x).2 hm)
  · intro h
    refine (hrat x).1 ?_
    have hΛ : GlobalTheory.AdLat.fv D.host.F x ∈ GlobalTheory.AdLat.hat D.host.F (Λ : Set (Fin n → D.host.E)) :=
      ((GlobalTheory.AdLat.hat_rational_points_and_approx D.host.F D.host.E n Λ hfg hsp).1 x).2 hx
    have hmono : GlobalTheory.AdLat.hat D.host.F ((P.asIdeal • Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) :
        Set (Fin n → D.host.E)) ≤ GlobalTheory.AdLat.hat D.host.F (M : Set (Fin n → D.host.E)) := by
      refine AddSubgroup.closure_mono ?_
      rintro _ ⟨a, ha, y, hy, rfl⟩
      exact ⟨a, ha, y, hPM hy, rfl⟩
    have h3 := hmono (GlobalTheory.ComplOffPlace.one_sub_smul_mem D P e n Λ he _ hΛ)
    have hsplit : GlobalTheory.AdLat.fv D.host.F x = finPart D e • (GlobalTheory.AdLat.fv D.host.F x : Fin n → GlobalTheory.SplitPlace.RF D) +
        (1 - finPart D e) • (GlobalTheory.AdLat.fv D.host.F x : Fin n → GlobalTheory.SplitPlace.RF D) := by
      rw [← add_smul, add_sub_cancel, one_smul]
    rw [hsplit]
    exact add_mem h h3
end GlobalTheory.HeckeLocMatrix
