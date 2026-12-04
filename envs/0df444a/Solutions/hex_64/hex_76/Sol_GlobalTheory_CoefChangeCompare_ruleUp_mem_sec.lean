-- Prove2me | solution 1 for GlobalTheory.CoefChangeCompare.ruleUp_mem_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:32.847434+00:00
-- url     : https://prove2.me/submissions/17a550bf-5e3a-4dda-a079-ec927197e155

import Mathlib
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_13.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ComplexResidueRing
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_0d.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_FrameRingGlRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_4d.hex_46.Thm_GlobalTheory_CoefChangeCompare_map_cancel
import Theorems.hex_3e.hex_3e.Thm_GlobalTheory_CoefChangeCompare_frBor_map
import Theorems.hex_de.hex_86.Thm_GlobalTheory_CoefChangeCompare_frMap_down
import Theorems.hex_81.hex_0f.Thm_GlobalTheory_CoefChangeCompare_exists_testRing_res
import Theorems.hex_62.hex_25.Thm_GlobalTheory_CoefChangeCompare_fromT_down_test
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_8c.hex_13.Thm_GlobalTheory_Frames_frMapUniq_refl
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.CoefChangeCompare
open Formalism.L2.Pj Formalism.L2.PjFree NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.ComplexResidueRing TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c c' : Coeff l}
variable (hle : c.F ≤ c'.F)
namespace GlobalTheory.CoefChangeCompare
theorem _root_.solution (hWD : ValueWD Xo c) (hBC : HasBC Xo c) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c}
    (hf : f ∈ sec Xo c a n) : ruleUp hle f ∈ sec Xo c' a n := by
  refine ⟨fun p q φ y z h => ?_, fun q t y y' h => ?_⟩
  · exact evR_map hWD hf.1 (fromT_down_test hle hBC p y) ((frMap_down hle φ y z).2 h)
  · obtain ⟨p, ⟨e⟩⟩ := exists_testRing_res hle q
    obtain ⟨z, hz⟩ := hBC _ _ (e.symm : Res hle q.R →ₐ[c.F] p.R) (ptDown hle y)
    obtain ⟨z', hz'⟩ := hBC _ _ (e.symm : Res hle q.R →ₐ[c.F] p.R) (ptDown hle y')
    have he : (e : p.R →ₐ[c.F] Res hle q.R).comp (e.symm : Res hle q.R →ₐ[c.F] p.R) = AlgHom.id _ _ := by
      ext; simp
    have hb : FrBor (c := c) (S := Res hle q.R) t (ptDown hle y) (ptDown hle y') := h
    have hw := hf.2 p _ z z' (frBor_map hb hz hz')
    have e1 := evR_of_map hWD hf.1 (map_cancel hBC he hz (GlobalTheory.Frames.frMapUniq_refl _))
    have e2 := evR_of_map hWD hf.1 (map_cancel hBC he hz' (GlobalTheory.Frames.frMapUniq_refl _))
    have e3 : evR Xo c f (ptDown hle y') = wchar (S := Res hle q.R) (ex Dw a n) t * evR Xo c f (ptDown hle y) := by
      rw [e1, e2, hw, map_mul]
      congr 1
      unfold wchar
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow]
      exact congrArg (· ^ _) (e.apply_symm_apply _)
    exact e3
end GlobalTheory.CoefChangeCompare
