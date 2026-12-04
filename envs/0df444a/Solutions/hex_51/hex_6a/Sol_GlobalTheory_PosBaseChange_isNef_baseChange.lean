-- Prove2me | solution 1 for GlobalTheory.PosBaseChange.isNef_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:50.874037+00:00
-- url     : https://prove2.me/submissions/3a4c7101-59e4-4d83-babc-39d3ee041ab0

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Theorems.hex_10.hex_50.Thm_GlobalTheory_PosBaseChange_isNef_pull
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_IsAmpleLB_pull_of_isAffineHom
import Theorems.hex_9d.hex_61.Thm_GlobalTheory_isProjOver_iff_isProper_and_exists_isAmpleLB
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PosBaseChange
variable {k E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] {X X' : Scheme.{0}} {f : X ⟶ Sp k}
  {f' : X' ⟶ Sp E} {π : X' ⟶ X} (H : IsPullback π f' f (spMap (algebraMap k E)))
include H
namespace GlobalTheory.PosBaseChange
theorem _root_.solution (hf : IsProjOver f) {L : LB X} :
    letI := algebraΓOfHom f
    letI := algebraΓOfHom f'
    IsNef k L → IsNef E (L.pull π) := by
  let := algebraΓOfHom f
  let := algebraΓOfHom f'
  intro h
  have := isFinite_proj H
  obtain ⟨hp, A, hA⟩ := (isProjOver_iff_isProper_and_exists_isAmpleLB f).1 hf
  have : IsProper (strHom k X) := by rwa [strHom_eq (f := f) fun _ => rfl]
  exact isNef_pull h hA (hA.pull_of_isAffineHom π) π π.isClosedMap
end GlobalTheory.PosBaseChange
