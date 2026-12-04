-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.StarStable.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:26.851043+00:00
-- url     : https://prove2.me/submissions/97af1032-5993-43c1-b535-616b277fcaf6

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.LoopC.RowGlue
namespace StarStable
theorem _root_.solution {I J : FractionalIdeal (𝓞 K)⁰ K} (hI : StarStable I) (hJ : StarStable J) :
    StarStable (I * J) := fun x hx =>
  FractionalIdeal.mul_induction_on (C := fun x => star x ∈ I * J) hx
    (fun i hi j hj => by rw [star_mul']; exact FractionalIdeal.mul_mem_mul (hI i hi) (hJ j hj))
    (fun x y hx hy => by rw [star_add]; exact Submodule.add_mem (I * J : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule hx hy)
end StarStable
end GlobalTheory.LoopC.RowGlue
