-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.sameOrbit_actU_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:47:40.507832+00:00
-- url     : https://prove2.me/submissions/0127a857-4652-4be6-87eb-c5a9677800bf

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
import Theorems.hex_77.hex_e1.Thm_GlobalTheory_SymplecticOrbit_isUnit_den
import Theorems.hex_db.hex_3c.Thm_GlobalTheory_SymplecticOrbit_isSymm_moeb
import Theorems.hex_f7.hex_37.Thm_GlobalTheory_SymplecticOrbit_tauU_symPart
import Theorems.hex_5d.hex_48.Thm_GlobalTheory_SymplecticOrbit_per_moeb
import Theorems.hex_00.hex_7c.Thm_GlobalTheory_SymplecticOrbit_moeb_inj
import Theorems.hex_3d.hex_35.Thm_GlobalTheory_SymplecticOrbit_inv_rat
import Theorems.hex_c0.hex_ff.Thm_GlobalTheory_SymplecticOrbit_isLat_latAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}
namespace GlobalTheory.SymplecticOrbit
theorem _root_.solution : ∀ g : ℕ, ∀ γ : Sp g, (∀ i k, ∃ r : ℚ, γ.mat i k = r) →
    ∀ M : Submodule ℤ (Fl g), IsRatLat M → IsRatLat (latAct M γ) ∧
      ∀ P ∈ cov (siegel g) g, ∀ Q ∈ cov (siegel g) g,
        SameOrbit tauU M P Q ↔ SameOrbit tauU (latAct M γ) (actU γ P) (actU γ Q) := by
  intro g γ hγ M hM
  refine ⟨⟨isLat_latAct γ hM.1, ?_⟩, fun P hP Q hQ => ?_⟩
  · rintro _ ⟨l, hl, rfl⟩ k
    choose a ha using hM.2 l hl
    choose B hB using inv_rat γ hγ
    refine ⟨∑ i, a i * B i k, ?_⟩
    change ∑ i, l i * (γ⁻¹).mat i k = _
    simp only [ha, hB]
    push_cast
    rfl
  have hP' : IsSiegel (tauU P.1) := hP.1
  have hQ' : IsSiegel (tauU Q.1) := hQ.1
  have key : ∀ l : Fl g, transl tauU (l ᵥ* (γ⁻¹).mat) (actU γ P) = actU γ (transl tauU l P) := by
    intro l
    simp only [transl, actU, tauU_symPart (isSymm_moeb γ hP'), per_moeb γ hP', add_vecMul]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l ᵥ* (γ⁻¹).mat, ⟨l, hl, rfl⟩, (key l).symm⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    refine ⟨l, hl, ?_⟩
    have h' : actU γ Q = actU γ (transl tauU l P) := h.trans (key l)
    have h1 : tauU Q.1 = tauU P.1 := by
      have := congrArg (fun R => tauU R.1) h'
      simp only [actU, transl, tauU_symPart (isSymm_moeb γ hP'),
        tauU_symPart (isSymm_moeb γ hQ')] at this
      exact moeb_inj γ hQ' hP' this
    refine Prod.ext (Subtype.ext h1) ?_
    have h2 := congrArg (fun R => R.2 ᵥ* den γ (tauU P.1)) h'
    simp only [actU, transl, h1, vecMul_vecMul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_den γ hP')), vecMul_one] at h2
    exact h2
end GlobalTheory.SymplecticOrbit
