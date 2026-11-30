-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__generic_index_one_7de32bd3cdb1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:38:20.134215+00:00
-- url     : https://prove2.me/submissions/c035ff95-3b7e-4747-b076-1d4b6c52722d

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_48.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleFamilyOfSteps
import Definitions.hex_1d.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfFirstSteps
import Definitions.hex_4b.hex_9b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PartnerThetaInclusion
import Theorems.hex_76.hex_bd.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_B_eq_bot_1c372cf3a995
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c0.hex_80.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_one_section
import Theorems.hex_13.hex_17.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_primeHyp_of_stand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (C' Cl Cg cb Cu cT CT C0 A : ℝ) : GenericIndexOne D large₂ u u' C' Cl Cg cb Cu cT CT C0 A := by
  intro hH F0 _ _ Λ hΛr F' hT' hgen x hx
  have hSt : Cnt.Stand D u u' := hH.2.1
  have hPr := Formalism.MainNotions.VanishingOnXAndXPlus.primeHyp_of_stand D u u' hSt
  have hF : FixedHyp D Λ (lf D F0) := hΛr.2.1
  have hg : gS D ≠ 0 := by
    unfold gS
    exact Nat.mul_ne_zero hSt.2.2.2.2.2.2.2.1.ne_zero hSt.2.2.2.2.2.2.2.2.1.ne_zero
  obtain ⟨_, _, _, _, φ, hφ, _⟩ := lemma_one_section D u (Tu D u') Λ (lf D F0) F' hF hPr hT'.1
  have hbot := generic_B_eq_bot hg hF.2.2.1 hT'.1.1 hF.2.2.2 hT'.2.1 hgen
  have h0 : φ (Submodule.Quotient.mk ⟨x, hx⟩) = φ 0 := by
    apply Subtype.ext
    have hall : ∀ y : gB Λ (gS D) (lf D F0) F', (y : BQ Λ (lf D F0) F') = 0 := fun y =>
      (Submodule.mem_bot (𝓞 D.host.E)).1 (hbot.le y.2)
    rw [hall, hall]
  have h3 := hφ h0
  rw [Submodule.Quotient.mk_eq_zero] at h3
  exact h3
end Formalism.MainNotions.BridgeLemma₂
