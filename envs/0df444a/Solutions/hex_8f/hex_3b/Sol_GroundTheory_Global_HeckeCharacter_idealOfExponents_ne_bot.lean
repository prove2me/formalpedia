-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.idealOfExponents_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:31:03.7408+00:00
-- url     : https://prove2.me/submissions/9acc24e9-a3c1-45c1-83d2-d7c35ac513a1

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_b7.hex_64.Thm_GroundTheory_Global_coeIdeal_idealOfExponents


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
theorem _root_.solution {n : HeightOneSpectrum (𝓞 K) →₀ ℤ} (hn : ∀ v, 0 ≤ n v) :
    idealOfExponents n ≠ ⊥ := by
  intro h
  have h1 := coeIdeal_idealOfExponents (K := K) hn
  rw [h, FractionalIdeal.coeIdeal_bot, Finsupp.prod] at h1
  exact (Finset.prod_ne_zero_iff.2 fun v _ ↦ zpow_ne_zero _
    (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)) h1.symm
end GroundTheory.Global.HeckeCharacter
