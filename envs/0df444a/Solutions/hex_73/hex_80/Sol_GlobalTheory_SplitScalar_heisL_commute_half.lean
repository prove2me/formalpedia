-- Prove2me | solution 1 for GlobalTheory.SplitScalar.heisL_commute_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:33:07.697233+00:00
-- url     : https://prove2.me/submissions/29eb5ac7-05a7-40ad-afc0-cdf4333c9b83

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
import Theorems.hex_a0.hex_7a.Thm_GlobalTheory_SplitScalar_heisL_add_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.SplitScalar
theorem _root_.solution {e : AE D} (he : IsSplitIdem D e) {x y : WO S T} (hx : IsHalf e x) (hy : IsHalf e y) :
    Commute (heisL ψ S T x) (heisL ψ S T y) := by
  rw [Commute, SemiconjBy, ← heisL_add_half he hx hy, ← heisL_add_half he hy hx, add_comm]
end GlobalTheory.SplitScalar
