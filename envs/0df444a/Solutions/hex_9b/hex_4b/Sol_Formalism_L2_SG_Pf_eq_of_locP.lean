-- Prove2me | solution 1 for Formalism.L2.SG.Pf.eq_of_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:59:29.43896+00:00
-- url     : https://prove2.me/submissions/e2b4d390-4d1f-42af-98f2-9a98d96d8e79

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_db.hex_90.Thm_Formalism_L2_SG_Pf_mem_of_forall_prime
import Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf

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
theorem _root_.solution {A B : Submodule (𝓞 E) S.V}
    (h : ∀ P : HeightOneSpectrum (𝓞 E), (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal A =
      Formalism.HermitianLatticesTheory.localization₂ P.asIdeal B)) : A = B := by
  have key : ∀ A B : Submodule (𝓞 E) S.V, (∀ P : HeightOneSpectrum (𝓞 E), (haveI := P.isPrime;
      Formalism.HermitianLatticesTheory.localization₂ P.asIdeal A = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal B)) → A ≤ B := by
    intro A B h x hx
    apply mem_of_forall_prime
    intro P
    have := P.isPrime
    have hx' : x ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal B := by rw [← h P]; exact le_locP' _ _ hx
    obtain ⟨s, hs, hsx⟩ := hx'
    exact ⟨s, hs, hsx⟩
  exact le_antisymm (key A B h) (key B A fun P => (h P).symm)
end Formalism.L2.SG.Pf
