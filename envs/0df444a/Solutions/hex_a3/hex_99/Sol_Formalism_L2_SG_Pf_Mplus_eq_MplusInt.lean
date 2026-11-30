-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Mplus_eq_MplusInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:28.833037+00:00
-- url     : https://prove2.me/submissions/2b4aed03-d1b7-4598-83dc-d2de93e01415

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_3e.hex_41.Thm_P2M_Formalism_L2_SG_Pf_locP_le_locP__84d047930c3e
import Theorems.hex_4c.hex_7f.Thm_P2M_Formalism_L2_SG_Pf_localization_mono__4692a192cae6
import Theorems.hex_1d.hex_78.Thm_Formalism_L2_SG_Pf_Mplus_eq_Mint
import Theorems.hex_71.hex_b0.Thm_Formalism_L2_SG_Pf_Mint_le_MplusInt
import Theorems.hex_58.hex_3c.Thm_Formalism_L2_SG_Pf_MplusInt_le_locP_Mint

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {F' : LFlag S r T'}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hL : IsLift Λ F) (hF : IsFixedConv Λ g F) (hL' : IsLift Λ F')
    (hF' : IsFixedConv Λ g F') (P : HeightOneSpectrum (𝓞 E)) (hg : (g : 𝓞 E) ∈ P.asIdeal)
    (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) (hξ : AdmWit Λ g F F' ξ) :
    (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F F' ξ) =
      Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (MplusInt Λ g F F')) := by
  have := P.isPrime
  rw [Mplus_eq_Mint g Λ F F' hL hF hL' hF' P hg ξ hξ]
  exact le_antisymm (localization_mono' Mint_le_MplusInt)
    (locP_le_locP' (MplusInt_le_locP_Mint hL hF hL' hF' P hg ξ hξ))
end Formalism.L2.SG.Pf
