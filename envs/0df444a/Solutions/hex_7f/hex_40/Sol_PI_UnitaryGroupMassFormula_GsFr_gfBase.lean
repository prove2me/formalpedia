-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gfBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:15.094048+00:00
-- url     : https://prove2.me/submissions/a32dfc39-e45b-4409-b158-9b7604990fb4

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
import Theorems.hex_b2.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_l
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_d0.hex_cf.Thm_PI_UnitaryGroupMassFormula_GsFr_posV
import Theorems.hex_01.hex_f5.Thm_PI_UnitaryGroupMassFormula_GsFr_z_ne
import Theorems.hex_1e.hex_8c.Thm_PI_UnitaryGroupMassFormula_GsFr_pOut_orth
import Theorems.hex_c4.hex_f1.Thm_PI_UnitaryGroupMassFormula_GsFr_pOut_inWb
import Theorems.hex_19.hex_22.Thm_PI_UnitaryGroupMassFormula_GsFr_pOut_herm
import Theorems.hex_ea.hex_19.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_inWb
import Theorems.hex_ad.hex_60.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_herm_l
import Theorems.hex_d4.hex_8e.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_orth
import Theorems.hex_fc.hex_86.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_unit
import Theorems.hex_90.hex_af.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_jV
import Theorems.hex_b4.hex_39.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_eq
import Theorems.hex_63.hex_16.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_inWb_jV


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
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution : GfBase := by
  intro k r z z' hk hr hz hz'
  have hz0 := z_ne hz
  have hz0' := z_ne hz'
  by_cases hc : ∃ c : ℂ, z' = c • z
  · obtain ⟨c, hcz⟩ := hc
    have hc0 : c ≠ 0 := by rintro rfl; apply hz0'; rw [hcz, zero_smul]
    set e0 : Fin (2 * r + k + 1) → ℂ := Formalism.FourierDecayAlt.P.TwoByOneBlock.jV k r (Pi.single (0 : Fin (k + 1)) (1 : ℂ)) with he0d
    have he0 : inWb k r e0 := Formalism.FourierDecayAlt.P.TwoByOneBlock.inWb_jV _
    have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have he0u : herm (Hpk k r) e0 e0 = 1 := by
      rw [he0d, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_jV]
      simp [herm, Hb, Matrix.mulVec_diagonal, dotProduct, Pi.single_apply, hne]
    set p := pOut k r z e0 with hpd
    have hp0 : p ≠ 0 := by
      intro h
      have e : e0 = (herm (Hpk k r) e0 z / herm (Hpk k r) z z) • z := sub_eq_zero.1 h
      set α := herm (Hpk k r) e0 z / herm (Hpk k r) z z
      rw [e, hm_smul_l, hm_smul_r, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq, Complex.star_def, ← mul_assoc,
        Complex.mul_conj] at he0u
      have := congrArg Complex.re he0u
      simp only [Complex.one_re] at this
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re] at this
      nlinarith [Complex.normSq_nonneg α, hz.2]
    have hpp : 0 < (herm (Hpk k r) p p).re := posV hz (pOut_inWb hz.1 he0) (pOut_orth hz e0) hp0
    have hνz : herm (Hpk k r) (nz k r p) z = 0 := by rw [nz_herm_l, pOut_orth hz, mul_zero]
    have hWiff : ∀ u, u ∈ Wsp k r z ↔ u ∈ Wsp k r z' := by
      intro u
      show (inWb k r u ∧ _) ↔ (inWb k r u ∧ _)
      rw [hcz, hm_smul_r]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, mul_zero]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (mul_eq_zero.1 h2).resolve_left (star_ne_zero.2 hc0)⟩
    refine ⟨GfBaseD.mk (nz k r p) (nz k r p) {u | u ∈ Wsp k r z ∧ herm (Hpk k r) u (nz k r p) = 0}
      ⟨nz_inWb (pOut_inWb hz.1 he0), hνz⟩ (nz_unit hpp) ((hWiff _).1 ⟨nz_inWb (pOut_inWb hz.1 he0), hνz⟩)
      (nz_unit hpp) (fun u => Iff.rfl) ?_⟩
    intro u
    show (u ∈ Wsp k r z ∧ _) ↔ (u ∈ Wsp k r z' ∧ _)
    rw [hWiff u]
  · set p := pOut k r z z' with hpd
    set p' := pOut k r z' z with hpd'
    have hp0 : p ≠ 0 := by
      intro h; exact hc ⟨_, sub_eq_zero.1 h⟩
    have hp0' : p' ≠ 0 := by
      intro h
      have e : z = (herm (Hpk k r) z z' / herm (Hpk k r) z' z') • z' := sub_eq_zero.1 h
      set β := herm (Hpk k r) z z' / herm (Hpk k r) z' z'
      have hβ : β ≠ 0 := by rintro hb; apply hz0; rw [e, hb, zero_smul]
      exact hc ⟨β⁻¹, by rw [e, smul_smul, inv_mul_cancel₀ hβ, one_smul]⟩
    have hpp : 0 < (herm (Hpk k r) p p).re := posV hz (pOut_inWb hz.1 hz'.1) (pOut_orth hz z') hp0
    have hpp' : 0 < (herm (Hpk k r) p' p').re := posV hz' (pOut_inWb hz'.1 hz.1) (pOut_orth hz' z) hp0'
    refine ⟨GfBaseD.mk (nz k r p) (nz k r p') {u | u ∈ Wsp k r z ∧ herm (Hpk k r) u (nz k r p) = 0}
      ⟨nz_inWb (pOut_inWb hz.1 hz'.1), by rw [nz_herm_l, pOut_orth hz, mul_zero]⟩ (nz_unit hpp)
      ⟨nz_inWb (pOut_inWb hz'.1 hz.1), by rw [nz_herm_l, pOut_orth hz', mul_zero]⟩ (nz_unit hpp')
      (fun u => Iff.rfl) ?_⟩
    intro u
    show ((inWb k r u ∧ _) ∧ _) ↔ ((inWb k r u ∧ _) ∧ _)
    rw [nz_orth hpp, nz_orth hpp', pOut_herm, pOut_herm]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h2, mul_zero, sub_zero] at h3
      exact ⟨⟨h1, h3⟩, by rw [h2, h3, mul_zero, sub_zero]⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h2, mul_zero, sub_zero] at h3
      exact ⟨⟨h1, h3⟩, by rw [h2, h3, mul_zero, sub_zero]⟩
end PI.UnitaryGroupMassFormula.GsFr
