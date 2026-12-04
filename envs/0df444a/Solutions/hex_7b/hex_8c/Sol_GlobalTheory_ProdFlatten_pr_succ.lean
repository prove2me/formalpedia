-- Prove2me | solution 1 for GlobalTheory.ProdFlatten.pr_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:32:48.66765+00:00
-- url     : https://prove2.me/submissions/ffda0230-57b4-4a35-a83e-9e753e8686ad

import Mathlib
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Theorems.hex_7f.hex_0f.Thm_GlobalTheory_ProdFlatten_mp_head
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two



-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.ProdReorder
open GlobalTheory GlobalTheory.ProdFlatten
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [instance] BR.ac BR.smul
attribute [local semireducible] _root_.GlobalTheory.ProdFlatten.one _root_.GlobalTheory.ProdFlatten.two _root_.GlobalTheory.ProdFlatten.mp _root_.GlobalTheory.ProdFlatten.pr _root_.GlobalTheory.ProdFlatten.Iso _root_.GlobalTheory.ProdFlatten.Sm

namespace GlobalTheory.ProdFlatten
theorem _root_.solution {a t N : ℕ} (z : Fin (a + 1) → IrrGL k)
    (hx : ∑ i : Fin a, (z i.succ).1 = t) (hz : ∑ i, (z i).1 = N) (e : (z 0).1 + t = N) :
    Iso (pr z hz) (two e (one (z 0)) (pr (fun i : Fin a => z i.succ) hx)) :=
  mp_head (fun i => (z i).1) hz (fun i => one (z i)) hx e
end GlobalTheory.ProdFlatten
