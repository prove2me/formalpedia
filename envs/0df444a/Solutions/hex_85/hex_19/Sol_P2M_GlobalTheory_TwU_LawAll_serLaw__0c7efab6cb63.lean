-- Prove2me | solution 1 for P2M_GlobalTheory_TwU_LawAll_serLaw__0c7efab6cb63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:31:28.543266+00:00
-- url     : https://prove2.me/submissions/63a0e170-aa6e-4472-b5d9-5ef99f4a5c87

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_50.hex_63.Thm_Formalism_L2_KerInert_PullbackComparison_pSer_comp
import Theorems.hex_ca.hex_1e.Thm_Formalism_L2_KerInert_PullbackComparison_tPull_entry_mem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_57.hex_41.Thm_GlobalTheory_TwU_KapLawLt_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
namespace GlobalTheory.TwU.LawAll
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) {N N' : ℕ} (e : Matrix (Fin N) (Fin N) D.host.E)
    (H : TaylorLogMetric.VC D N N' → ℂ) (hH : Formalism.L2.KerInert.AlgEnt D H) :
    linSub (rMat cc δ lam e) (serP lam H) =
      serP lam (fun z => H (Formalism.L2.KerInert.tPull D (TaylorLogMetric.tor0 D cc δ) e (1 : Matrix (Fin N') (Fin N') D.host.E) z)) := by
  have h := Formalism.L2.KerInert.PullbackComparison.pSer_comp D H hH.1 hH.2 (Formalism.L2.KerInert.PullbackComparison.tPullL cc δ e (1 : Matrix (Fin N') (Fin N') D.host.E))
    (fun s k => Formalism.L2.KerInert.PullbackComparison.tPull_entry_mem cc δ e 1 s k) lam
  unfold serP linSub
  have e1 : (fun z => H (Formalism.L2.KerInert.tPull D (TaylorLogMetric.tor0 D cc δ) e (1 : Matrix (Fin N') (Fin N') D.host.E) z)) =
      H ∘ Formalism.L2.KerInert.PullbackComparison.tPullL cc δ e (1 : Matrix (Fin N') (Fin N') D.host.E) := rfl
  rw [e1, h]
  congr 1
  funext s
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]
  rfl
end GlobalTheory.TwU.LawAll
