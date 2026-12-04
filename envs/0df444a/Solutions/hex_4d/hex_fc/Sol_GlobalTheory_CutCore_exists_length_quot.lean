-- Prove2me | solution 1 for GlobalTheory.CutCore.exists_length_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:55:51.568759+00:00
-- url     : https://prove2.me/submissions/3a473600-1a5d-4ebf-bd55-13fc4aebc927

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitQuotientPrimePowEqExponent
import Definitions.hex_76.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthGlobalCocyclesLeSumPlacesOverStatement
import Definitions.hex_cc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpanRhoCharLeCocyclesStatement
import Definitions.hex_19.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminantStatement
import Definitions.hex_5c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLeStatement
import Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisedGlobalCocyclesInLocalSpanStatement
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthEqInfKerAddMap
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCocyclesCharBlockOtherTypePrimeStatement
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInertiaRestrictionCocyclesLeStatement
import Definitions.hex_fe.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeShaStatement
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexDvdClassNumber
import Definitions.hex_8c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCocyclesLeCoboundariesAddSelmerStatement
import Definitions.hex_f7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalSelmer
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthQuotEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.CutCore
namespace GlobalTheory.CutCore
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {a : O} (ha : a ≠ 0) :
    ∃ n : ℕ, Module.length O (O ⧸ Ideal.span {a}) = n := by
  have h : Ring.ord O a ≠ ⊤ := by
    rwa [Ring.ord_eq_addVal, Ne, IsDiscreteValuationRing.addVal_eq_top_iff]
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp h
  exact ⟨e, he.symm⟩
end GlobalTheory.CutCore
