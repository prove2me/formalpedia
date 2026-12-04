-- Prove2me | solution 1 for GlobalTheory.StepLaw.TypeDatum.restrictTopBlock_restrictTopBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:26:52.533384+00:00
-- url     : https://prove2.me/submissions/a8669402-3924-4eaf-9251-7b5e1ba0ffbc

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Theorems.hex_fe.hex_20.Thm_GlobalTheory_StepLaw_TypeDatum_top_mem
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepLaw GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {a b r t j : ℕ}
namespace GlobalTheory.StepLaw.TypeDatum
theorem _root_.solution (hab : a ≤ b) (ha : r ≤ a) (hb : r ≤ b) {g : GL (Fin b) κ} (h2 : g ∈ blockTri (blk2 a))
    (hg : g ∈ blockTri (blkOf r t)) : upperLeftBlock ha (upperLeftBlock hab g) = upperLeftBlock hb g := by
  apply Units.ext
  rw [upper_block_val_submatrix ha (blockTri_blkOf_le r t (top_mem hab h2 hg)), upper_block_val_submatrix hab h2, upper_block_val_submatrix hb (blockTri_blkOf_le r t hg)]
  rfl
end GlobalTheory.StepLaw.TypeDatum
