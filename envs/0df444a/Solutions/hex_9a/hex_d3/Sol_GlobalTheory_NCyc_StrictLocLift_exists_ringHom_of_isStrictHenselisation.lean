-- Prove2me | solution 1 for GlobalTheory.NCyc.StrictLocLift.exists_ringHom_of_isStrictHenselisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T23:44:37.886553+00:00
-- url     : https://prove2.me/submissions/53aae1c1-5e41-4137-86d5-814ed6eea943

import Mathlib
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
import Theorems.hex_97.hex_61.Thm_GlobalTheory_NCyc_StrictLocLift_exists_ringHom_of_isIndEtale
import Theorems.hex_ba.hex_9c.Thm_GlobalTheory_IndEtaleLocal_flat_map_maximalIdeal_isSeparable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.NCyc GlobalTheory.NCyc.StrictLocLift
namespace GlobalTheory.NCyc.StrictLocLift
theorem _root_.solution {R S T : Type} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] [CommRing T] [HenselianLocalRing T] [IsSepClosed (ResidueField T)]
    (a : R →+* S) (ha : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsStrictHenselisation a) (b : R →+* T) [IsLocalHom b] :
    ∃ g : S →+* T, g.comp a = b := by
  letI : Algebra R S := a.toAlgebra
  haveI : IsLocalHom (algebraMap R S) := ha.2.2.1
  obtain ⟨-, -, hsep⟩ := GlobalTheory.IndEtaleLocal.flat_map_maximalIdeal_isSeparable R S ha.2.2.2
  letI : Algebra (ResidueField R) (ResidueField T) := (ResidueField.map b).toAlgebra
  let ι : ResidueField S →ₐ[ResidueField R] ResidueField T := IsSepClosed.lift
  refine exists_ringHom_of_isIndEtale a b ha.2.2.2 (ι.toRingHom.comp (residue S)) (RingHom.ext fun r => ?_)
  have h1 : residue S (a r) = algebraMap (ResidueField R) (ResidueField S) (residue R r) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1, ι.commutes]
  rfl
end GlobalTheory.NCyc.StrictLocLift
