-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.famG_li
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:10:42.970339+00:00
-- url     : https://prove2.me/submissions/01f7bb06-3a5d-4b8a-af62-ebdcb39b04f0

import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Definitions.hex_56.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThAllMonomial
import Theorems.hex_91.hex_4f.Thm_Formalism_MainNotions_TestSideCounting_pairUp_inj
import Theorems.hex_cd.hex_4d.Thm_Formalism_GradedWeylDivisibility_ldtensor_prod_linInd_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv)
variable (F : Type) [Field F] (n' m : ℕ) (vec : Fin n' → Bool) (d : Fin n' → ℕ) {X : Fin n' → Type}
  (b : ∀ s, X s → MvPolynomial (Fin (m + 1) × Fin (m + 1)) F)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (hpos : ∀ s, LinearIndependent F (fam1 F n' m vec d b s)) :
    LinearIndependent F (famG F n' m vec d b) := by
  have hli : LinearIndependent F (fun i : (∀ s, Aset (m + 1) (d s) × X s) =>
      ∏ s, blockEmb F s (fam1 F n' m vec d b s (i s))) :=
    ldtensor_prod_linInd_field F (fam1 F n' m vec d b) hpos
  have h2 := hli.comp (pairUp (A := fun s => Aset (m + 1) (d s)) (X := X)) pairUp_inj
  exact h2
end Formalism.MainNotions.TestSideCounting
