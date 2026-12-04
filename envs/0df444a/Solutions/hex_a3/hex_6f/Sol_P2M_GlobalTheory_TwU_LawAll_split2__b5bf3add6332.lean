-- Prove2me | solution 1 for P2M_GlobalTheory_TwU_LawAll_split2__b5bf3add6332
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:09:40.058434+00:00
-- url     : https://prove2.me/submissions/1788c1a0-f3d7-43f4-8e3d-2ca20ab53a8f

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_bc.hex_d9.Thm_P2M_GlobalTheory_TwU_LawAll_linSub_linSub__ff5d5758fc4b
import Theorems.hex_ff.hex_b4.Thm_GlobalTheory_TwU_LawAll_linSub_lkB
import Theorems.hex_61.hex_3f.Thm_GlobalTheory_TwU_LawAll_subB_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {D : D7}
variable (X : Sys p) (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
  (fd : FData X D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (cS : ℂ_[p])
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)
namespace GlobalTheory.TwU.LawAll
theorem _root_.solution (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (hFr : ∀ v, IsUnit (fd.frM j La v).det)
    (g : MvPowerSeries (X.ZA j) ℂ_[p]) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    linSub (fun x y => cS * subBG E pos fd j La La' (kapOf X pos j x) (kapOf X pos j y)) g =
      SA X ℂ_[p] j (frameInv fd j La) (linSub (vMat ℂ_[p] fd cS j La') g) := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  have hsplit : (fun x y => cS * subBG E pos fd j La La' (kapOf X pos j x) (kapOf X pos j y)) =
      fun x y => ∑ z, vMat ℂ_[p] fd cS j La' x z * LkB X ℂ_[p] j (frameInv fd j La) z y := by
    funext x y
    exact subB_split X E pos fd cS j La La' hFr x y
  rw [hsplit, ← linSub_linSub', linSub_lkB]
end GlobalTheory.TwU.LawAll
