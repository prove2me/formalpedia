-- Prove2me | solution 1 for GlobalTheory.BK.Epow_smul_mem_of_hasU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:28.865873+00:00
-- url     : https://prove2.me/submissions/b58efe18-c6e7-4ce9-891b-50a376610eb0

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinZetaFineBoundSecondBasisStatement
import Definitions.hex_0d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputationStatement
import Definitions.hex_e0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLpowEisensteinPowTwistedDecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {a : ℕ} {ι : Type}
namespace GlobalTheory.BK
theorem _root_.solution (l e : ℕ) {B : Subalgebra O K⟦X⟧} [HasU B]
    (W : Submodule B (Vec K a ι)) (k : ℕ) {x : Vec K a ι} (hx : x ∈ W) : E K l e ^ k • x ∈ W := by
  have := W.smul_mem (EIn l e B ^ k) hx
  rwa [Subalgebra.smul_def, SubmonoidClass.coe_pow, coe_EIn] at this
end GlobalTheory.BK
