-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.infFinEquiv_apply_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:35:50.15084+00:00
-- url     : https://prove2.me/submissions/80beaa9b-0dc0-4ab9-9902-3ef9266d2b52

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_f2.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasurable
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory TopologicalSpace
open scoped NumberField.AdeleRing RestrictedProduct ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {n : ℕ} (g : AdelicGLn.AdelicGL K n) (w : InfinitePlace K) :
    (infFinEquiv g).1 w = infAt w g := rfl
end GroundTheory.Automorphic.Reduction
