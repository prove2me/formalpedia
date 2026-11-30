-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.exists_ordFinsupp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:10.646065+00:00
-- url     : https://prove2.me/submissions/45110dc7-c1ed-4ab4-9dbe-88a65ff7e2f0

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite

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
theorem _root_.solution (n : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    ∃ b : (FiniteAdeleRing (𝓞 K) K)ˣ, ordFinsupp K (ofFinite b) = n := by
  have hfin : ∀ᶠ v in Filter.cofinite, n v = 0 := by
    rw [Filter.eventually_cofinite]
    exact n.support.finite_toSet.subset fun v hv ↦ Finsupp.mem_support_iff.2 hv
  obtain ⟨x, hx⟩ := toFractionalIdeal_surjective (K := K)
    (∏ᶠ v, primeIdealUnit v ^ n v)
  refine ⟨toFinite K x, Finsupp.ext fun v ↦ ?_⟩
  change ord v x = n v
  rw [← count_toFractionalIdeal, hx]
  exact count_finprod_primeIdealUnit_zpow _ hfin v
end GroundTheory.Global.HeckeCharacter
