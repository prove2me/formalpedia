-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.at_localIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:31.717549+00:00
-- url     : https://prove2.me/submissions/d330f7db-8b9e-48a7-9048-c55bb0312b08

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_84.hex_e9.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstHecke
import Definitions.hex_5b.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstIdele
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.UnitaryHeckeBaseChange (toAdele adeleEquiv cP)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (h : IsCMExt F E σ) (w : Pl E) (x : (w.adicCompletion E)ˣ) {z : AE F E}
    (hz : toAdele F E z = Neutral.B1.localIdele E w x) : At (evFin F (w.under (𝓞 F))) (z - 1) := fun a ha => by
  classical
  refine (GlobalTheory.UnitaryHeckeBaseChange.bijective_toAdele h).1 ?_
  rw [Algebra.smul_def, map_mul, map_sub, map_one, hz, map_zero, GlobalTheory.UnitaryHeckeBaseChange.toAdele_algebraMap]
  refine Prod.ext ((congrArg (_ * ·) (sub_self 1)).trans (mul_zero _)) (FiniteAdeleRing.ext _ fun u => ?_)
  change GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.finiteCompletionMap F E u (a.2 (u.under (𝓞 F))) *
    (Function.update (fun v : Pl E => (1 : v.adicCompletion E)) w x u - 1) = 0
  by_cases hu : u = w
  · subst hu
    rw [show a.2 (u.under (𝓞 F)) = 0 from ha, map_zero, zero_mul]
  · rw [Function.update_of_ne hu, sub_self, mul_zero]
end GlobalTheory.ThK.Dbl
