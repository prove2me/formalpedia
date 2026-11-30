-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.locB_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:15:00.374295+00:00
-- url     : https://prove2.me/submissions/207a1010-2f30-40da-b111-9f54de7d123a

import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
import Theorems.hex_99.hex_7c.Thm_PI_UnitaryGroupMassFormula_GsFr_s_qr
import Theorems.hex_eb.hex_4e.Thm_PI_UnitaryGroupMassFormula_GsFr_omS_eq
import Theorems.hex_6e.hex_57.Thm_PI_UnitaryGroupMassFormula_GsFr_s_omS
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_18.hex_13.Thm_P2M_PI_UnitaryGroupMassFormula_GsFr_omW__UW_818839f23400
import Theorems.hex_20.hex_5c.Thm_P2M_PI_UnitaryGroupMassFormula_GsFr_omW__ne_f3ea659a4e58
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_ea.hex_08.Thm_PI_UnitaryGroupMassFormula_GsFr_bvec_eI_mid
import Theorems.hex_ff.hex_07.Thm_PI_UnitaryGroupMassFormula_GsFr_bvec_esI_mid
import Theorems.hex_7d.hex_1c.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_ct
import Theorems.hex_d4.hex_dc.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_out_wb
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_28.hex_1f.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sub_l
import Theorems.hex_32.hex_cc.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sub_r
import Theorems.hex_01.hex_0c.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_symm
import Theorems.hex_ad.hex_60.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_herm_l
import Theorems.hex_ea.hex_19.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_inWb
import Theorems.hex_fc.hex_86.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_unit
import Theorems.hex_d0.hex_cf.Thm_PI_UnitaryGroupMassFormula_GsFr_posV
import Theorems.hex_f4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_mem
import Theorems.hex_c0.hex_06.Thm_PI_UnitaryGroupMassFormula_GsFr_qr_fix
import Theorems.hex_02.hex_6a.Thm_PI_UnitaryGroupMassFormula_GsFr_qr_mulVec
import Theorems.hex_da.hex_27.Thm_PI_UnitaryGroupMassFormula_GsFr_qr_uh
import Theorems.hex_3c.hex_1a.Thm_PI_UnitaryGroupMassFormula_GsFr_s_herm
import Theorems.hex_2f.hex_a4.Thm_PI_UnitaryGroupMassFormula_GsFr_s_mmul
import Theorems.hex_ea.hex_73.Thm_PI_UnitaryGroupMassFormula_GsFr_s_ofReal
import Theorems.hex_de.hex_dc.Thm_PI_UnitaryGroupMassFormula_GsFr_s_re
import Theorems.hex_d5.hex_91.Thm_PI_UnitaryGroupMassFormula_GsFr_s_smul
import Theorems.hex_a0.hex_5d.Thm_PI_UnitaryGroupMassFormula_GsFr_uh_mul
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    (nu' q : Fin (2 * r + k + 1) → ℂ) (S : B.Mat k r) (hq1 : herm (Hpk k r) q q = 1) (hq : q ∈ Wsp k r z')
    (hS : S ∈ UWset k r z') (hSq : S *ᵥ nu' = q) {g₀ : B.Mat k r} (hg₀ : g₀ ∈ B.GV k r)
    (hG₀ : 0 < Gf k r z z' g₀) (hre : (herm (Hpk k r) q (omS k r z z' g₀)).re ≤ 0) :
    ∃ (O : Set (B.Mat k r)) (bf : B.Mat k r → B.Mat k r),
        IsOpen O ∧ g₀ ∈ O ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bf O ∧
        ∀ g ∈ O, g ∈ B.GV k r → 0 < Gf k r z z' g →
          bf g ∈ UWset k r z' ∧ ∃ t : ℝ, 0 < t ∧ omW' k r z z' (g * bf g) = (t : ℂ) • nu' := by
  have Wz := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z
  let f1 : B.Mat k r → ℝ := fun g => (herm (Hpk k r) (omS k r z z' g) (omS k r z z' g)).re
  let f2 : B.Mat k r → ℝ := fun g => (herm (Hpk k r) q (omS k r z z' g)).re
  have sf1 : Sm f1 Set.univ := s_re (s_herm _ (s_omS z z') (s_omS z z'))
  have sf2 : Sm f2 Set.univ := s_re (s_herm _ contDiffOn_const (s_omS z z'))
  have cf1 : Continuous f1 := (contDiffOn_univ.1 sf1).continuous
  have cf2 : Continuous f2 := (contDiffOn_univ.1 sf2).continuous
  let O : Set (B.Mat k r) := {g | 0 < f1 g} ∩ {g | f2 g < Real.sqrt (f1 g)}
  have hc_re : ∀ g ∈ O, 0 < (1 - herm (Hpk k r) q (nz k r (omS k r z z' g))).re := by
    intro g hg
    have hpos : 0 < Real.sqrt (f1 g) := Real.sqrt_pos.2 hg.1
    have e : (1 - herm (Hpk k r) q (nz k r (omS k r z z' g))).re = 1 - (Real.sqrt (f1 g))⁻¹ * f2 g := by
      unfold nz
      rw [hm_smul_r]
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
      rfl
    rw [e]
    have h3 : f2 g / Real.sqrt (f1 g) < 1 := (div_lt_one hpos).2 hg.2
    rw [div_eq_inv_mul] at h3
    linarith
  refine ⟨O, fun g => qr (Hpk k r) (q - nz k r (omS k r z z' g))
      (1 - herm (Hpk k r) q (nz k r (omS k r z z' g))) * S,
    (isOpen_lt continuous_const cf1).inter (isOpen_lt cf2 (Real.continuous_sqrt.comp cf1)), ?_, ?_, ?_⟩
  · have hω : omS k r z z' g₀ ≠ 0 := by rw [← omS_eq z z' hg₀]; exact omW'_ne hz hz' hg₀ hG₀
    have hm := prW_mem hz' ((Hpk k r * g₀ᴴ * Hpk k r) *ᵥ xcofL k r z z' g₀)
    have h1 : 0 < f1 g₀ := posV hz' hm.1 hm.2 hω
    exact ⟨h1, lt_of_le_of_lt hre (Real.sqrt_pos.2 h1)⟩
  · have hs1 : Sm (fun g => Real.sqrt (f1 g)) O := (sf1.mono (Set.subset_univ _)).sqrt fun g hg => (hg.1).ne'
    have hN : Sm (fun g => ((Real.sqrt (f1 g))⁻¹ : ℝ)) O := hs1.inv fun g hg => (Real.sqrt_pos.2 hg.1).ne'
    have hy : Sm (fun g => nz k r (omS k r z z' g)) O := by
      unfold nz; exact s_smul (s_ofReal hN) (s_omS z z')
    exact s_mmul (s_qr _ (contDiffOn_const.sub hy) (contDiffOn_const.sub (s_herm _ contDiffOn_const hy))
      fun g hg h0 => by have := hc_re g hg; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this)
      contDiffOn_const
  · intro g hg hgG _
    beta_reduce
    have h1 : 0 < f1 g := hg.1
    have hωW : omS k r z z' g ∈ Wsp k r z' := prW_mem hz' _
    set ω := omS k r z z' g with hωdef
    set y := nz k r ω with hydef
    have hy1 : herm (Hpk k r) y y = 1 := nz_unit h1
    have hyW : inWb k r y := nz_inWb hωW.1
    have hyz : herm (Hpk k r) y z' = 0 := by rw [hydef, nz_herm_l, hωW.2, mul_zero]
    have hc0 : 1 - herm (Hpk k r) q y ≠ 0 := by
      intro h0; have := hc_re g hg; rw [← hydef, h0, Complex.zero_re] at this; exact lt_irrefl _ this
    set c := 1 - herm (Hpk k r) q y with hcdef
    have hqu : herm (Hpk k r) q (q - y) = c := by rw [hm_sub_r, hq1]
    have hcu : c + star c = herm (Hpk k r) (q - y) (q - y) := by
      simp only [hm_sub_l, hm_sub_r]
      rw [hq1, hy1, hm_symm _ hH_ct q y, hcdef, star_sub, star_one]
      ring
    have huW : inWb k r (q - y) := fun i hi => by simp [hq.1 i hi, hyW i hi]
    have huz : herm (Hpk k r) (q - y) z' = 0 := by rw [hm_sub_l, hq.2, hyz, sub_zero]
    have hfix : ∀ v, herm (Hpk k r) v (q - y) = 0 → S *ᵥ v = v → (qr (Hpk k r) (q - y) c * S) *ᵥ v = v := by
      intro v h0 hSv
      rw [← mulVec_mulVec, hSv, qr_fix _ _ h0]
    have hbU : qr (Hpk k r) (q - y) c * S ∈ UWset k r z' := by
      refine ⟨uh_mul _ (qr_uh _ hH_ct _ hc0 hcu) hS.1, fun a => ⟨?_, ?_⟩, ?_⟩
      · exact hfix _ (herm_out_wb (bvec_eI_mid a) huW) (hS.2.1 a).1
      · exact hfix _ (herm_out_wb (bvec_esI_mid a) huW) (hS.2.1 a).2
      · exact hfix _ (by rw [hm_symm _ hH_ct (q - y) z', huz, star_zero]) hS.2.2
    refine ⟨hbU, Real.sqrt (f1 g), Real.sqrt_pos.2 h1, ?_⟩
    have hbν : (qr (Hpk k r) (q - y) c * S) *ᵥ nu' = y := by
      rw [← mulVec_mulVec, hSq, qr_mulVec, hqu, div_self hc0, one_smul, sub_sub_cancel]
    have hu := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hbU.1
    have hinv : (qr (Hpk k r) (q - y) c * S)⁻¹ *ᵥ y = nu' := by
      calc (qr (Hpk k r) (q - y) c * S)⁻¹ *ᵥ y
          = (qr (Hpk k r) (q - y) c * S)⁻¹ *ᵥ ((qr (Hpk k r) (q - y) c * S) *ᵥ nu') := by rw [hbν]
        _ = nu' := by rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    have hscale : ω = ((Real.sqrt (f1 g) : ℝ) : ℂ) • y := by
      rw [hydef]; unfold nz
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', Complex.ofReal_one,
        one_smul]
    have e1 := omW'_UW hz hz' Wz.one_mem hbU g
    rw [one_mul] at e1
    rw [e1, omS_eq z z' hgG, ← hωdef, hscale, mulVec_smul, hinv]
end PI.UnitaryGroupMassFormula.GsFr
