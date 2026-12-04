-- Prove2me | solution 1 for Formalism.L2.Ker.KS.Lat.th_laF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:33:42.004298+00:00
-- url     : https://prove2.me/submissions/a347c422-68eb-4491-91ae-0919a83cd951

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_8e.hex_48.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ZeroInjectionMemFourthPower
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Theorems.hex_34.hex_f8.Thm_Formalism_L2_Ker_KS_Lat_th_comap
import Theorems.hex_58.hex_76.Thm_Formalism_L2_Ker_KS_Lat_alphaQ_isom
import Theorems.hex_e0.hex_c9.Thm_Formalism_L2_Ker_KS_Lat_isom_flat
import Theorems.hex_c6.hex_1c.Thm_Formalism_L2_Ker_KS_Lat_al_eq_La

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS Formalism.L2.Ker.KS.Lat
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.Th1.H
open Formalism.L2.AlgTh (hSc)
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
variable {a b : ℕ} {L : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}
namespace Formalism.L2.Ker.KS.Lat
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hA : TaylorLogMetric.admitted D a b L L') {G : TaylorLogMetric.VC D a b → ℂ}
    (hG : G ∈ Th (formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau a b) (TaylorLogMetric.al D B.tor) (TaylorLogMetric.La D B.tor L L')) :
    (fun z => G (s.flatV a b z)) ∈ Th (matH (hSc X.Tau a b (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹))
      (alphaQ (Real.sqrt D.host.d / 2) (matH (hSc X.Tau a b (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹))) (s.laF B.tor L L') := by
  have hT := th_comap (s.flatV a b) (isom_flat s (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) a b) hG
  obtain ⟨h1, h2⟩ := hT
  refine ⟨h1, ?_⟩
  have h2' : ∀ x ∈ s.laF B.tor L L', ∀ z, TaylorLogMetric.al D B.tor (s.flatV a b x) *
      Formalism.L2.Th1.H.opU (matH (hSc X.Tau a b (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹)) x (fun z => G (s.flatV a b z)) z =
      G (s.flatV a b z) := h2
  intro x hx z
  have hx' : s.flatV a b x ∈ TaylorLogMetric.La D B.tor L L' := hx
  have e : alphaQ (Real.sqrt D.host.d / 2) (matH (hSc X.Tau a b (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹)) x =
      TaylorLogMetric.al D B.tor (s.flatV a b x) := by
    rw [← alphaQ_isom (s.flatV a b) (isom_flat s _ a b), al_eq_La B hcc hδ hA _ hx']
  rw [e]
  exact h2' x hx z
end Formalism.L2.Ker.KS.Lat
