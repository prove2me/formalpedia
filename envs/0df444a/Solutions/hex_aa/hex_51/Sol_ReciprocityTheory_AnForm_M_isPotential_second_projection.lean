-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.isPotential_second_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:12.289051+00:00
-- url     : https://prove2.me/submissions/1f74bc79-5c7c-49b3-940a-4a38acead587

import Definitions.hex_68.hex_a9.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProdProofA
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_a9.hex_bc.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProdProofB
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_ef.hex_33.Thm_ReciprocityTheory_AnForm_M_prodAtlas_holoMap_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory Filter Topology FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e e' : ℕ}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace ReciprocityTheory.AnForm.M
theorem _root_.solution (A : FinHolAtlas e X) (B : FinHolAtlas e' Y) (Q : LocPot Y)
    (hQ : IsPotential B Q) : IsPotential (prodAtlas A B) (Q.pr2 (X := X)) :=
  isPotentialPullback B (prodAtlas A B) Prod.snd (prodAtlas_holoMap_snd A B) Q hQ
end ReciprocityTheory.AnForm.M
