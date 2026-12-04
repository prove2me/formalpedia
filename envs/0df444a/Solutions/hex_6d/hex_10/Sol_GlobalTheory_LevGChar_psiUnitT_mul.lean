-- Prove2me | solution 1 for GlobalTheory.LevGChar.psiUnitT_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:22.151955+00:00
-- url     : https://prove2.me/submissions/a53b95a7-b197-4359-b98a-639a55172035

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable (D : D7) (T : TwR D.LL0 D.nd)
variable (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ)
namespace GlobalTheory.LevGChar
theorem _root_.solution (i : T.Tw) (b : Bool) {u u' : G0g D.nd} (hu : u ∈ Formalism.IndefR.NX.U D.nd)
    (hu' : u' ∈ Formalism.IndefR.NX.U D.nd) :
    psiUnitT D T θ i b (u * u') = psiUnitT D T θ i b u * psiUnitT D T θ i b u' := by
  unfold psiUnitT
  rw [dif_pos (mul_mem hu hu'), dif_pos hu, dif_pos hu', ← map_mul]
  rfl
end GlobalTheory.LevGChar
