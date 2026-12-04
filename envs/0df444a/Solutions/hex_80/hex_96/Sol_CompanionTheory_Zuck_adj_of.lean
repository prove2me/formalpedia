-- Prove2me | solution 1 for CompanionTheory.Zuck.adj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:10.872221+00:00
-- url     : https://prove2.me/submissions/4e45e2e0-e37a-45f4-a6a4-72718d7fb72c

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Definitions.hex_4e.hex_bc.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_AdjFromApply
import Theorems.hex_77.hex_1c.Thm_CompanionTheory_Zuck_cMT_hom
import Theorems.hex_7b.hex_f2.Thm_CompanionTheory_Zuck_uR_int
import Theorems.hex_d3.hex_07.Thm_CompanionTheory_Zuck_uMT_int
import Theorems.hex_44.hex_67.Thm_CompanionTheory_Zuck_cM_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace CompanionTheory.Zuck
theorem _root_.solution (hC : HomCat) (hM : MatHom) (hT : TensHom) : Adj := by
  intro k r b U U'
  refine ⟨adjEquiv, fun p => ⟨fun hp => ?_, fun hq => ?_⟩⟩
  · have h1 := cMT_hom hM b U
    have h2 := (hT k r (vr k r b) (triv k r) (vr k r (!b)) U U' p hp).1
    have h3 : IsHom ((triv k r).tens (vr k r (!b)), U') (vr k r (!b), U') (mAct (uM (vr k r (!b)).ι)ᵀ) :=
      hM k r _ _ U' _ (fun g _ => uMT_int (vr k r (!b)) g)
    exact (hC k r).comp _ _ _ _ _ ((hC k r).comp _ _ _ _ _ h1 h2) h3
  · have h1 : IsHom (vr k r b, U) ((vr k r b).tens (triv k r), U) (mAct (uR (vr k r b).ι)) :=
      hM k r _ _ U _ (fun g _ => uR_int (vr k r b) g)
    have h2 := (hT k r (triv k r) (vr k r (!b)) (vr k r b) U U' (adjEquiv p) hq).2
    have h3 := cM_hom hM b U'
    have h4 := (hC k r).comp _ _ _ _ _ ((hC k r).comp _ _ _ _ _ h1 h2) h3
    rw [← adjEquiv.left_inv p]
    exact h4
end CompanionTheory.Zuck
