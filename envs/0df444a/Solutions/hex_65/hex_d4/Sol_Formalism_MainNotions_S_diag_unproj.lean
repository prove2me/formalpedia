-- Prove2me | solution 1 for Formalism.MainNotions.S.diag_unproj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:12:31.045522+00:00
-- url     : https://prove2.me/submissions/96f89bbb-47ce-43b5-9905-6c2d2ad61ef6

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_28.hex_28.Thm_Formalism_MainNotions_S_hsNormSq_add_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.S
theorem _root_.solution (C0 C' Cl Cg cb Cu cT CT : ℝ)
    (hh : AdmissibleBoundsFromSource.hyp D L C0 C' Cl Cg cb Cu cT CT) (h76 : AdmissibleBoundsFromSource.Conclusion1 D L) (u : D.what₂.Word) :
    hsNormSq (KD D u u - ContinuousLinearMap.id ℂ (D.s.Cu u)) ≤ FrobeniusProjectedBounds.eF D C0 * (D.duS u : ℝ) := by
  have hK2 := h76.2.1 u
  have hK0 := h76.2.2.2 u
  have hw := (hh.1.2.2.2.2.2.2.2.2.2.1 u).2
  have e : KD D u u - ContinuousLinearMap.id ℂ (D.s.Cu u) =
      (Kmat D.s u u - AdmissibleBoundsFromSource.Kpp D u u - ContinuousLinearMap.id ℂ (D.s.Cu u)) + AdmissibleBoundsFromSource.Kpp D u u := by
    unfold KD; abel
  rw [e]
  refine le_trans (hsNormSq_add_le _ _) ?_
  have hG : 0 < AdmissibleBoundsFromSource.Gam D := lt_trans one_pos (D.mem D.u₀).A.one_lt_gammaP
  have hD : 0 < D.what₂.Dstar := by rw [← D.Dstar_eq u]; exact (D.mem u).A.Dstar_pos
  have hd : (0 : ℝ) ≤ D.duS u := Nat.cast_nonneg _
  rw [D.GamP_eq u] at hw
  have hz : (D.mem D.u₀).A.GamP ^ (-2 : ℤ) = ((D.mem D.u₀).A.GamP ^ 2)⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [hz] at hw
  have key : AdmissibleBoundsFromSource.Gam D * AdmissibleBoundsFromSource.du D u ^ 2 / AdmissibleBoundsFromSource.Dst D ≤ C0 / AdmissibleBoundsFromSource.Gam D * (D.duS u : ℝ) := by
    unfold AdmissibleBoundsFromSource.du AdmissibleBoundsFromSource.Dst
    have h1 : (D.duS u : ℝ) / D.what₂.Dstar ≤ (AdmissibleBoundsFromSource.Gam D ^ 2)⁻¹ * C0 := by
      rw [div_le_iff₀ hD]
      calc (D.duS u : ℝ) ≤ ((D.mem D.u₀).A.GamP ^ 2)⁻¹ * D.what₂.Dstar * C0 := hw
        _ = (AdmissibleBoundsFromSource.Gam D ^ 2)⁻¹ * C0 * D.what₂.Dstar := by unfold AdmissibleBoundsFromSource.Gam; ring
    calc AdmissibleBoundsFromSource.Gam D * (D.duS u : ℝ) ^ 2 / D.what₂.Dstar
        = AdmissibleBoundsFromSource.Gam D * (D.duS u : ℝ) * ((D.duS u : ℝ) / D.what₂.Dstar) := by ring
      _ ≤ AdmissibleBoundsFromSource.Gam D * (D.duS u : ℝ) * ((AdmissibleBoundsFromSource.Gam D ^ 2)⁻¹ * C0) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hG.le hd)
      _ = C0 / AdmissibleBoundsFromSource.Gam D * (D.duS u : ℝ) := by field_simp
  have hx : AdmissibleBoundsFromSource.du D u * AdmissibleBoundsFromSource.xK D =
      Real.exp (-(FrobeniusProjectedBounds.kR D * FrobeniusProjectedBounds.fR D * Real.log (FrobeniusProjectedBounds.kR D))) * (D.duS u : ℝ) := by
    unfold AdmissibleBoundsFromSource.du AdmissibleBoundsFromSource.xK FrobeniusProjectedBounds.kR FrobeniusProjectedBounds.fR; ring
  have hGG : FrobeniusProjectedBounds.Gam D = AdmissibleBoundsFromSource.Gam D := rfl
  unfold FrobeniusProjectedBounds.eF
  rw [hGG]
  rw [hx] at hK2
  have : (2 * C0 / AdmissibleBoundsFromSource.Gam D + 2 * Real.exp (-(FrobeniusProjectedBounds.kR D * FrobeniusProjectedBounds.fR D * Real.log (FrobeniusProjectedBounds.kR D)))) * (D.duS u : ℝ) =
      2 * (C0 / AdmissibleBoundsFromSource.Gam D * (D.duS u : ℝ)) +
        2 * (Real.exp (-(FrobeniusProjectedBounds.kR D * FrobeniusProjectedBounds.fR D * Real.log (FrobeniusProjectedBounds.kR D))) * (D.duS u : ℝ)) := by ring
  rw [this]
  linarith
end Formalism.MainNotions.S
