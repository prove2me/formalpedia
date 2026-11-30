-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.isCoprime_of_count_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:14.240165+00:00
-- url     : https://prove2.me/submissions/70b60b78-db69-4ef1-a30f-ff9f02e6b278

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_b0.hex_54.Thm_GroundTheory_Global_count_coeIdeal_eq_multiplicity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {I 𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥) (hI : I ≠ ⊥)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪 →
      FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0) : IsCoprime I 𝔪 := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hM0 : M ≠ ⊥ := fun h0 ↦ h𝔪 (le_bot_iff.1 (h0 ▸ le_sup_right.trans hle))
  set v : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, hM0⟩
  have hv𝔪 : v.asIdeal ∣ 𝔪 := Ideal.dvd_iff_le.2 (le_sup_right.trans hle)
  have hvI : v.asIdeal ∣ I := Ideal.dvd_iff_le.2 (le_sup_left.trans hle)
  have := h v hv𝔪
  rw [count_coeIdeal_eq_multiplicity v hI] at this
  exact (multiplicity_pos_of_dvd hvI).ne' (by exact_mod_cast this)
end GroundTheory.Global.HeckeCharacter
