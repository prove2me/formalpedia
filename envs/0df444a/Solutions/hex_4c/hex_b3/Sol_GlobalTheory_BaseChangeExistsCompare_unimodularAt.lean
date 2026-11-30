-- Prove2me | solution 1 for GlobalTheory.BaseChangeExistsCompare.unimodularAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:53:14.872314+00:00
-- url     : https://prove2.me/submissions/c3752e1b-49ce-4f6e-9609-c10689830b20

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseChangeExistsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.BaseChangeExistsCompare
theorem _root_.solution (D : D7) (j : ℕ) (w : PlE D.host) : letI := D.host.cmStar
    Formalism.HermitianLatticesTheory.IsUnimodularAt (DefiniteFormInstances.Vsp D j).hT w.asIdeal (DefiniteFormInstances.Vsp D j).L0 := by
  letI := D.host.cmStar
  have hstar : ∀ r : 𝓞 D.host.E, star (algebraMap (𝓞 D.host.E) D.host.E r) ∈
      Set.range (algebraMap (𝓞 D.host.E) D.host.E) := fun r =>
    ⟨RingOfIntegers.mapRingEquiv (D.host.conj : D.host.E ≃+* D.host.E) r,
      (bridge_star_holds D.R D.host _).symm⟩
  exact (Formalism.HermitianLatticesTheory.locDual _ _ _ _ (DefiniteFormInstances.Vsp D j).herm hstar _ (DefiniteFormInstances.Vsp D j).standardTuple_isLattice.fg).2.1
    (DefiniteFormInstances.Vsp D j).baseLattice_isUnimodular _ w.isMaximal
end GlobalTheory.BaseChangeExistsCompare
