-- Prove2me | solution 1 for GlobalTheory.Cut.ShaBound.twG_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:19:30.704746+00:00
-- url     : https://prove2.me/submissions/1aabc491-a33f-4ae1-b246-19e553106127

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] (Dd : LData F Ω l) (e : ℤ) (A : Places F Ω)
namespace GlobalTheory.Cut.ShaBound
theorem _root_.solution (g : G F Ω) (x : QZ l) : twG Dd e g x = ((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • x := by
  rw [← Dd.hchi]
  rfl
end GlobalTheory.Cut.ShaBound
