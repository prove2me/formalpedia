-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.FinRd.absT_of_nval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:44:47.333189+00:00
-- url     : https://prove2.me/submissions/b05281fe-48b5-466c-9874-b11d5b399b15

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegralityStatement
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_bf.hex_e0.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartWD
import Definitions.hex_f7.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadAlg
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound
import Theorems.hex_55.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_absHom_apply
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_54.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_tOf_pos
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] {la : HeightOneSpectrum (𝓞 c.F)} {T : CDVR} {e : ℕ} (he : 0 < e)
    (hr : 0 < ramOverZ la) (t : Ix Dw → T.Frˣ) (n : Ix Dw → ℤ) {g w : T.Fr}
    (hg : g = ((∏ i, t i ^ n i : T.Frˣ) : T.Fr) * w) {s : ℝ}
    (hs : nval T.V e g = ((ramOverZ la * s : ℝ) : EReal)) :
    absT p la T e w = (p : ℝ) ^ (-s) * ∏ j, tOf p la T e t j ^ n j := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [nval_zero] at hs
    exact EReal.coe_ne_top _ hs.symm
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hr' : (ramOverZ la : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hv : (vV T.V g : ℝ) / e = ramOverZ la * s := by
    rw [nval_of_ne hg0] at hs
    exact_mod_cast hs
  have hag : absT p la T e g = (p : ℝ) ^ (-s) := by
    unfold absT
    rw [if_neg hg0]
    congr 1
    rw [← div_div, hv]
    field_simp
  have hu : absT p la T e ((∏ i, t i ^ n i : T.Frˣ) : T.Fr) = ∏ j, (tOf p la T e t j ^ n j)⁻¹ := by
    rw [Units.coe_prod, ← absHom_apply, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, absHom_apply, tOf, inv_zpow, inv_inv]
  have hm : absT p la T e g = absT p la T e ((∏ i, t i ^ n i : T.Frˣ) : T.Fr) * absT p la T e w := by
    rw [hg, ← absHom_apply, map_mul]
    rfl
  have hne : ∀ j, tOf p la T e t j ^ n j ≠ 0 := fun j => zpow_ne_zero _ (tOf_pos la T e t j).ne'
  have hP : (∏ j, tOf p la T e t j ^ n j) * ∏ j, (tOf p la T e t j ^ n j)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hne j)
  rw [← hag, hm, hu]
  linear_combination (-absT p la T e w) * hP
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd
