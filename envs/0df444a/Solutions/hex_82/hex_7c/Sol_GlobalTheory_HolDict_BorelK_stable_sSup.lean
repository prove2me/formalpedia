-- Prove2me | solution 1 for GlobalTheory.HolDict.BorelK.stable_sSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:45:44.407576+00:00
-- url     : https://prove2.me/submissions/2bb95035-822b-4060-9b96-786b3a7f96ae

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}
namespace GlobalTheory.HolDict.BorelK
theorem _root_.solution {Λ : Fin n → ℝ} : IsKStableOn ε σ (sSup {S | IsKTypeOf ε σ Λ S}) := by
  intro g hg v hv
  have hle : sSup {S | IsKTypeOf ε σ Λ S} ≤
      (sSup {S | IsKTypeOf ε σ Λ S}).comap (σ g : H →ₗ[ℂ] H) := by
    apply sSup_le
    intro S hS x hx
    exact (le_sSup hS : S ≤ sSup {S | IsKTypeOf ε σ Λ S}) (hS.2.1 g hg x hx)
  exact hle hv
end GlobalTheory.HolDict.BorelK
