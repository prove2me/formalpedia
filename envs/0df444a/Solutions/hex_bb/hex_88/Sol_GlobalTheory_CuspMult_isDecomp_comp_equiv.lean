-- Prove2me | solution 1 for GlobalTheory.CuspMult.isDecomp_comp_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:49:47.347114+00:00
-- url     : https://prove2.me/submissions/379b4636-395b-47e9-98c6-df5e6558d8fb

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_CuspMult_isIrreducible_comp_mulEquiv
import Theorems.hex_ab.hex_2d.Thm_GlobalTheory_CuspMult_isAdmissible_comp_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.CuspMult
namespace GlobalTheory.CuspMult
theorem _root_.solution : ∀ (H H' : Type) [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H'] (X : Type)
    [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ H' X) (C : Submodule ℂ X) (Φ : H ≃ₜ* H'),
    IsDecomp ρ C → IsDecomp (ρ.comp Φ.toMulEquiv.toMonoidHom : Representation ℂ H X) C := by
  intro H H' _ _ _ _ X _ _ ρ C Φ h x hx ho
  have ho' : IsOpen {g : H' | ρ g x = x} := by
    have := ho.preimage Φ.symm.continuous
    convert this using 1
    ext g
    show ρ g x = x ↔ ρ (Φ (Φ.symm g)) x = x
    rw [Φ.apply_symm_apply]
  have hm := h x hx ho'
  refine (?_ : irrSum ρ C ≤ irrSum (ρ.comp Φ.toMulEquiv.toMonoidHom : Representation ℂ H X) C) hm
  refine iSup₂_le fun U hU => ?_
  refine le_iSup₂_of_le (f := fun (U : Subrepresentation (ρ.comp Φ.toMulEquiv.toMonoidHom : Representation ℂ H X))
    (_ : U.toSubmodule ≤ C ∧ U.toRepresentation.IsIrreducible ∧ GlobalTheory.PRep.IsAdmissible U.toRepresentation) => U.toSubmodule)
    ((subrepCompIso ρ Φ.toMulEquiv).symm U) ⟨hU.1, ?_, ?_⟩ le_rfl
  · exact isIrreducible_comp_mulEquiv U.toRepresentation Φ.toMulEquiv hU.2.1
  · exact isAdmissible_comp_equiv U.toRepresentation Φ hU.2.2
end GlobalTheory.CuspMult
