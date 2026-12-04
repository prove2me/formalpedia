-- Prove2me | solution 1 for UpperTheory.V.Af.sat_of_isotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:43:14.093038+00:00
-- url     : https://prove2.me/submissions/2c1218fb-eb00-4c64-8835-07ae84669fce

import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjection
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_54.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SatOfFixed
import Theorems.hex_51.hex_79.Thm_UpperTheory_V_Af_hasFixed_of_sum
import Theorems.hex_cc.hex_0b.Thm_UpperTheory_V_Af_locGL_mem_KLev
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_05.hex_a1.Thm_GlobalTheory_LFun_IntPtsUnitary_isCompact_GLint
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.V.Af
theorem _root_.solution (hS : SatLoc) {n M : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) (Af F)) V) (hρ : HasFixed ρ (KLev F n M)) (w : HeightOneSpectrum (𝓞 F))
    (hw : (M : 𝓞 F) ∉ w.asIdeal) (σ : SmIrr (GL (Fin n) (w.adicCompletion F))) (hi : LocIsotypic ρ w σ) :
    ∃ B, GlobalTheory.LFun.HasSatGL w (ρ.comp (locGL F n w)) B := by
  obtain ⟨h1, h2⟩ := hS F n w σ
  obtain ⟨x, hx0, hx⟩ := hρ
  have hK : IsCompact (GlobalTheory.LFun.KGL w n : Set (GL (Fin n) (w.adicCompletion F))) :=
    GlobalTheory.LFun.IntPtsUnitary.isCompact_GLint _ (PI.AdicCompletionValuation.isCompact_adicCompletionIntegers F w)
  obtain ⟨B, hB⟩ := h1 (hasFixed_of_sum σ.ρ σ.smooth (ρ.comp (locGL F n w)) _ hK hi.2
    ⟨x, hx0, fun u hu => hx _ (locGL_mem_KLev n w hw hu)⟩)
  exact ⟨B, (h2 _ _ hi B).2 hB⟩
end UpperTheory.V.Af
