-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.PExpFin.kl_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:18:38.556346+00:00
-- url     : https://prove2.me/submissions/41026ad7-e652-43c8-81ea-4b1a704cc5fa

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Definitions.hex_68.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAutomorphicCriterion
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
import Theorems.hex_33.hex_ae.Thm_PositivityTheory_Rg_Rs_PExpFin_kl_translate
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PExpFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace PositivityTheory.Rg.Rs.PExpFin
theorem _root_.solution {r : ℕ} {s : ℝ} {p : ℂ[X]} {F : GA E N → ℂ} (h : Kl r s p F) {F' : GA E N → ℂ}
    (hF' : F' ∈ Submodule.span ℂ (Set.range fun t : ℝ => fun g => F (aT E N r t * g))) : Kl r s p F' := by
  have hle : Submodule.span ℂ (Set.range fun t : ℝ => fun g => F (aT E N r t * g)) ≤ klSub r s p := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact kl_translate h t
  exact hle hF'
end PositivityTheory.Rg.Rs.PExpFin
