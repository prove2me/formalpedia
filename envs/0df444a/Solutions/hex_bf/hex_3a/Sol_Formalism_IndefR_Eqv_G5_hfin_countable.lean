-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.hfin_countable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:08:44.345709+00:00
-- url     : https://prove2.me/submissions/ad574128-12a0-491d-a312-b61e89c7f04f

import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Definitions.hex_db.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_HfinExistsMat
import Theorems.hex_a4.hex_4a.Thm_Formalism_IndefR_Eqv_G5_hfin_exists_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) :
    Countable (HFinIn (AF F) σ J) := by
  have hE : Countable E :=
    Function.Injective.countable (Module.finBasis ℚ E).equivFun.injective
  have hGL : Countable (GL (Fin M) E) :=
    Function.Injective.countable (f := fun g : GL (Fin M) E => fun i j => (g : Matrix (Fin M) (Fin M) E) i j)
      (fun g g' h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))
  choose g hg using hfin_exists_mat σ J
  exact Function.Injective.countable (f := g) fun γ γ' h =>
    Subtype.ext (Subtype.ext (by rw [← hg γ, ← hg γ', h]))
end Formalism.IndefR.Eqv.G5
