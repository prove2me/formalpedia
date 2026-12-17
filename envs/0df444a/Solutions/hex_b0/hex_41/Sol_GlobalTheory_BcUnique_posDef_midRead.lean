-- Prove2me | solution 1 for GlobalTheory.BcUnique.posDef_midRead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:50.084155+00:00
-- url     : https://prove2.me/submissions/9aac5482-6631-4bc2-a7c0-48e3d2365431

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTrace
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_6f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormReal
import Theorems.hex_2b.hex_22.Thm_GlobalTheory_BcUnique_isOpen_frmSet
import Theorems.hex_65.hex_ed.Thm_GlobalTheory_BcUnique_isPosFrame_midRead
import Theorems.hex_94.hex_d0.Thm_GlobalTheory_PPAS_RiemannData_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}
namespace GlobalTheory.BcUnique
theorem _root_.solution (T : HermSeq A r s) (a : T.κ) (i : A.ι) {v : V n} (hv : v ∈ frmSet T a i) :
    ∀ᶠ x in 𝓝 v, (midRead T a i x).PosDef :=
  mem_of_superset ((isOpen_frmSet T a i).mem_nhds hv) fun x hx => (isPosFrame_midRead T a i).posDef x hx
end GlobalTheory.BcUnique
