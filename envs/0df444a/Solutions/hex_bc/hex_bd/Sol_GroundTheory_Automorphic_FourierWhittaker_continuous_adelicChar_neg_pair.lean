-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.continuous_adelicChar_neg_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:04:55.546306+00:00
-- url     : https://prove2.me/submissions/ea8fe906-23a4-4e2e-b3c4-4da7b4c084f5

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Theorems.hex_54.hex_12.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_pair
import Theorems.hex_a6.hex_df.Thm_GroundTheory_Global_continuous_adelicChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (ξ : ι → K) :
    Continuous fun x : ι → 𝔸[K] => (GroundTheory.Global.adelicChar K (-pair ξ x) : ℂ) :=
  continuous_subtype_val.comp (GroundTheory.Global.continuous_adelicChar.comp (continuous_pair ξ).neg)
end GroundTheory.Automorphic.FourierWhittaker
