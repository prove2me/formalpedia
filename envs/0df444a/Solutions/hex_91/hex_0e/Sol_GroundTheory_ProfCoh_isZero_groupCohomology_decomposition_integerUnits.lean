-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_groupCohomology_decomposition_integerUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:53:28.493802+00:00
-- url     : https://prove2.me/submissions/c8dd7aa6-6b34-4dc0-b464-dcd1e8f5be07

import Mathlib
import Definitions.hex_f5.hex_08.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrand
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_22.hex_2a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Unramified
import Theorems.hex_ec.hex_32.Thm_GroundTheory_Global_finite_adicCompletion
import Theorems.hex_c7.hex_10.Thm_GroundTheory_Global_integerUnitsAddEquiv_decomposition
import Theorems.hex_97.hex_02.Thm_GroundTheory_Global_isUnramified_adicCompletion
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]
include v
open AdicLiesOver
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) {n : ℕ} (hn : 1 ≤ n) :
    IsZero (groupCohomology (Rep.ofMulDistribMulAction (MulAction.stabilizer Gal(L/K) w.asIdeal)
      (w.adicCompletionIntegers L)ˣ) n) := by
  have := isUnramified_adicCompletion v w he
  have : FiniteDimensional (v.adicCompletion K) (w.adicCompletion L) := finite_adicCompletion v w
  refine (isZero_groupCohomology_integerUnits (v.adicCompletion K) (w.adicCompletion L) hn).of_iso
    (groupCohomology.mapIso (decompositionMulEquiv v w) (integerUnitsAddEquiv w).toIntLinearEquiv
      (fun σ => LinearMap.ext fun x => integerUnitsAddEquiv_decomposition v w σ x) n)
end GroundTheory.ProfCoh
