-- Prove2me | solution 1 for GlobalTheory.HeckeRowsCompare.exists_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:32:31.766287+00:00
-- url     : https://prove2.me/submissions/025fa555-6374-4e62-ac3e-bf26e9c88f5d

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {P : Pl D.host.E}
namespace GlobalTheory.HeckeRowsCompare
theorem _root_.solution (h : IndefiniteRowSideFullHecke.InertLocalIndices.InertOver v P) : ∃ x : 𝓞 D.host.F, ∃ y : 𝓞 D.host.E,
    (y : D.host.E) = algebraMap D.host.F D.host.E (x : D.host.F) ∧ y ∈ P.asIdeal ∧ y ∉ P.asIdeal ^ 2 := by
  by_contra hn
  have h1 : P.asIdeal ≤ P.asIdeal ^ 2 := by
    conv_lhs => rw [← (h : _ = P.asIdeal)]
    refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
    by_contra h2
    exact hn ⟨x, algebraMap _ _ x, rfl, (h : _ = P.asIdeal) ▸ Ideal.mem_map_of_mem _ hx, h2⟩
  have h2 := Ideal.pow_succ_lt_pow P.ne_bot 1 (P := P.asIdeal)
  rw [pow_one] at h2
  exact h2.not_ge h1
end GlobalTheory.HeckeRowsCompare
