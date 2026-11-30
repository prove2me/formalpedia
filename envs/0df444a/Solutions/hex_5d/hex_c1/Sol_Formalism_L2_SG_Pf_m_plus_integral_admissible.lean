-- Prove2me | solution 1 for Formalism.L2.SG.Pf.m_plus_integral_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:47:31.466569+00:00
-- url     : https://prove2.me/submissions/738a3579-b864-4ea4-813d-c892b32f24d1

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_a3.hex_99.Thm_Formalism_L2_SG_Pf_Mplus_eq_MplusInt
import Theorems.hex_b2.hex_92.Thm_Formalism_L2_SG_Pf_MplusInt_away
import Theorems.hex_5f.hex_27.Thm_Formalism_L2_SG_Pf_isGeneric_iff_MplusInt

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.L2.SG.Pf
theorem _root_.solution {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : IsRowLat D F0 Λ)
    {F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)} (hF' : PD D Λ (lf D F0) u' F') :
    (∀ (P : HeightOneSpectrum (𝓞 D.host.E)) (ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E)),
      ((gS D : 𝓞 D.host.E) ∈ P.asIdeal) → AdmWit Λ (gS D) (lf D F0) F' ξ →
        (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ (gS D) (lf D F0) F' ξ) =
          Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (MplusInt Λ (gS D) (lf D F0) F'))) ∧
    (∀ P : HeightOneSpectrum (𝓞 D.host.E), ((gS D : 𝓞 D.host.E) ∉ P.asIdeal) →
        (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (MplusInt Λ (gS D) (lf D F0) F') =
          Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (UU Λ (lf D F0) F'))) ∧
    (IsGeneric Λ (gS D) (lf D F0) F' ↔ BLat Λ (lf D F0) F' = MplusInt Λ (gS D) (lf D F0) F') := by
  have hL : IsLift Λ (lf D F0) := hΛ.2.1.2.2.1
  have hC : IsFixedConv Λ (gS D) (lf D F0) := hΛ.2.1.2.2.2
  obtain ⟨hL', hA', hC', -⟩ := hF'
  exact ⟨fun P ξ hg hξ => Mplus_eq_MplusInt hL hC hL' hC' P hg ξ hξ, fun P hg => MplusInt_away P hg,
    isGeneric_iff_MplusInt hL hC hL' hC' hA'⟩
end Formalism.L2.SG.Pf
