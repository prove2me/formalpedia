-- Prove2me | solution 1 for GlobalTheory.StdMassLower.isLattice_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:49.784616+00:00
-- url     : https://prove2.me/submissions/dbad5193-d7fb-43ca-9a3c-df644222d8dd

import Mathlib
import Definitions.hex_02.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeLower
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNormLtOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts GlobalTheory.BlockSizes
open GlobalTheory GlobalTheory.StdMassLower
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.StdMassLower
theorem _root_.solution (n : ℕ) : Submodule.IsLattice E (Formalism.MainNotions.StandardLattice.stdLat E n) where
  fg := Submodule.fg_span (Set.finite_range _)
  span_eq_top := by
    rw [eq_top_iff, ← (Pi.basisFun E (Fin n)).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    rw [Pi.basisFun_apply]
    exact Submodule.subset_span ⟨j, rfl⟩
end GlobalTheory.StdMassLower
