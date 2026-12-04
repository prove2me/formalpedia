-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.mul_integer_mem_base_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:33:15.533485+00:00
-- url     : https://prove2.me/submissions/b5e88f2c-4b79-4bd5-b43d-0cb26f5c2191

import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CharSingle
import Definitions.hex_b6.hex_95.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_LineOfSpans
import Definitions.hex_27.hex_aa.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MulIntegerMemBaseLattice
import Theorems.hex_f9.hex_ff.Thm_Formalism_L2_PairingIndexBounds_Eq_J_lamMM_stable
import Theorems.hex_36.hex_d6.Thm_Formalism_L2_PairingIndexBounds_Eq_J_mem_standardThetaLattice_iff_adelicIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Ker.Base D cc δ)
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution {N N' : ℕ} (r : 𝓞 D.host.E) {x : TaylorLogMetric.VC D N N'} (hx : x ∈ La0 B N N') :
    mulO N N' (r : D.host.E) x ∈ La0 B N N' := by
  rw [mem_standardThetaLattice_iff_adelicIdeal] at hx ⊢
  exact fun i j => lamMM_stable _ r (hx i j)
end Formalism.L2.PairingIndexBounds.Eq.J
