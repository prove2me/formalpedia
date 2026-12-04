-- Prove2me | solution 1 for GlobalTheory.Pst.isJumpsW_jumpsW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:39:49.484114+00:00
-- url     : https://prove2.me/submissions/edaf6f6e-8186-42cd-a0bd-fca52f3a315f

import Mathlib
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω)
  (br : ∀ w : HeightOneSpectrum (𝓞 E), w ∈ placesOver E l → LocBridge l E Ω (Dec (F := E) (pl w)) O)
  {a : ℕ} (r : G E Ω →* GL (Fin a) (Om l))
namespace GlobalTheory.Pst
theorem _root_.solution {τ : E →+* Om l} (hJ : ∃ J, IsJumpsW P pl br r τ J) :
    IsJumpsW P pl br r τ (jumpsW P pl br r τ) := by
  rw [jumpsW, dif_pos hJ]; exact hJ.choose_spec
end GlobalTheory.Pst
