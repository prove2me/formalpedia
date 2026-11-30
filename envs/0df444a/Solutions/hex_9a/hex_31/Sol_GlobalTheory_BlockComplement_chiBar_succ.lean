-- Prove2me | solution 1 for GlobalTheory.BlockComplement.chiBar_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:10.532726+00:00
-- url     : https://prove2.me/submissions/8e9b99db-24fc-4746-8014-5ca1d8176902

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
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
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open scoped Pointwise
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable (N : NData R H what₂)
variable {N}
variable (A : NAut N) (i : N.Loc)
variable {A i}
namespace GlobalTheory.BlockComplement
theorem _root_.solution (c : ℕ) (hc : c < R.t) (σ : G H.E N.Om) :
    chiBar A i (c + 1) σ = chiBar A i 1 σ * epsBar N i σ ^ (-(c : ℤ)) := by
  have h := N.chi_def i (c + 1) (by omega) hc
  have e : (Units.map (iotaOQ N A i).toMonoidHom (N.chi i (c + 1) σ) : Qbar (N.l i)) =
      Units.map (iotaOQ N A i).toMonoidHom (N.chi i 1 σ) *
        (Units.map (iotaOQ N A i).toMonoidHom (Units.map (algebraMap ℤ_[N.l i] (N.O i)).toMonoidHom
          (cycZ H.E N.Om (N.l i) σ)) : Qbar (N.l i)) ^ (-(c : ℤ)) := by
    rw [h, MonoidHom.mul_apply, map_mul, Units.val_mul, MonoidHom.zpow_apply, map_zpow,
      Units.val_zpow_eq_zpow_val]
    congr 2
    push_cast
    ring
  refine e.trans ?_
  congr 2
  exact A.iotaQ_alg i _
end GlobalTheory.BlockComplement
