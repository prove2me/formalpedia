-- Prove2me | solution 1 for GlobalTheory.TwU.KerMove.laV_RR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:53:12.650666+00:00
-- url     : https://prove2.me/submissions/533c28d0-d10b-4b3a-9527-c00370138812

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_9c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsLast
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Theorems.hex_1a.hex_90.Thm_GlobalTheory_TwU_KerMove_tPull_embH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ}
theorem solution (e : Matrix (Fin a) (Fin a) D.host.E) (e' : Matrix (Fin b) (Fin b) D.host.E)
    (M₁ M : Submodule (𝓞 D.host.E) (Formalism.L2.Col.HomE D.host.E a b)) (hM : ∀ x ∈ M₁, RR e e' x ∈ M) (v : TaylorLogMetric.VC D a b)
    (hv : v ∈ laV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ M₁) :
    tPull D (TaylorLogMetric.tor0 D cc δ) e e' v ∈ laV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ M := by
  obtain ⟨x, hx, rfl⟩ := hv
  exact ⟨RR e e' x, hM x hx, (tPull_embH e e' x).symm⟩
