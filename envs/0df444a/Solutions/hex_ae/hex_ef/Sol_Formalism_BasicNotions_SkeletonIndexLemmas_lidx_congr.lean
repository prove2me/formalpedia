-- Prove2me | solution 1 for Formalism.BasicNotions.SkeletonIndexLemmas.lidx_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:38:45.464226+00:00
-- url     : https://prove2.me/submissions/c21cb10d-0fc3-43de-a6dc-f2ce5fa2257d

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_42.hex_91.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.SkeletonIndexLemmas
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
open scoped Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace Formalism.BasicNotions.SkeletonIndexLemmas
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {A A' B B' : Submodule (𝓞 K) V}
    (hA : localization₂ w.asIdeal A = localization₂ w.asIdeal A') (hB : localization₂ w.asIdeal B = localization₂ w.asIdeal B') :
    lidx w.asIdeal A B = lidx w.asIdeal A' B' := by
  have h1 : localization₂ w.asIdeal (A ⊓ B) = localization₂ w.asIdeal (A' ⊓ B') := by
    unfold localization₂ at *
    rw [locBasic_locS_inf, locBasic_locS_inf, hA, hB]
  unfold lidx locLen
  rw [hA, hB, h1]
end Formalism.BasicNotions.SkeletonIndexLemmas
