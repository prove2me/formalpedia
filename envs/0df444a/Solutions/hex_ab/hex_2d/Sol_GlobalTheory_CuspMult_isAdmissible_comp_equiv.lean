-- Prove2me | solution 1 for GlobalTheory.CuspMult.isAdmissible_comp_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:08:13.938847+00:00
-- url     : https://prove2.me/submissions/db3fbb8f-efe8-4628-be79-1adffa69c999

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv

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
variable {H H' : Type} [Group H] [Group H'] {X : Type} [AddCommGroup X] [Module ℂ X]
namespace GlobalTheory.CuspMult
theorem _root_.solution [TopologicalSpace H] [TopologicalSpace H'] (ρ : Representation ℂ H' X) (Φ : H ≃ₜ* H')
    (h : GlobalTheory.PRep.IsAdmissible ρ) :
    GlobalTheory.PRep.IsAdmissible (ρ.comp Φ.toMulEquiv.toMonoidHom : Representation ℂ H X) := by
  refine ⟨fun v => (h.1 v).preimage Φ.continuous, fun K hKo hKc => ?_⟩
  have e : GlobalTheory.PRep.fixed (ρ.comp Φ.toMulEquiv.toMonoidHom : Representation ℂ H X) K =
      GlobalTheory.PRep.fixed ρ (K.map Φ.toMulEquiv.toMonoidHom) := by
    ext v
    constructor
    · rintro hv ⟨_, g, hg, rfl⟩
      exact hv ⟨g, hg⟩
    · intro hv g
      exact hv ⟨_, g.1, g.2, rfl⟩
  rw [e]
  exact h.2 _ (Φ.toHomeomorph.isOpenMap _ hKo) (hKc.image Φ.continuous)
end GlobalTheory.CuspMult
