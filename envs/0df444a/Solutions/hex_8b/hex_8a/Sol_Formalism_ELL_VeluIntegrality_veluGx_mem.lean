-- Prove2me | solution 1 for Formalism.ELL.VeluIntegrality.veluGx_mem
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:22:11.114675+00:00
-- url     : https://prove2.me/submissions/52e32475-51cd-4ea2-b4e7-f65fc9dc47e6

import Definitions.hex_5c.hex_6a.Def_Formalism_EllipticTorsion_VeluIntegralModel
import Definitions.hex_60.hex_7b.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_VeluInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.VeluIntegrality
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
namespace Formalism.ELL.VeluIntegrality
theorem _root_.solution (W : WeierstrassCurve K) (hW : IntegralModel W) {x y : K}
    (hx : x ∈ (ball : Subring K)) (hy : y ∈ (ball : Subring K)) :
    veluGx W x y ∈ (ball : Subring K) := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := hW
  unfold veluGx
  refine sub_mem (add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx 2))
    (mul_mem (mul_mem (ofNat_mem _ 2) h2) hx)) h4) (mul_mem h1 hy)
end Formalism.ELL.VeluIntegrality
