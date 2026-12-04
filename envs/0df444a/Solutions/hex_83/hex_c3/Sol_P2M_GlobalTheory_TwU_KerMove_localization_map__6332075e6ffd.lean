-- Prove2me | solution 1 for P2M_GlobalTheory_TwU_KerMove_localization_map__6332075e6ffd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:13.169635+00:00
-- url     : https://prove2.me/submissions/85aafcea-7f17-4f39-8cb5-062ab9147013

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
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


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
variable {W : Type} [AddCommGroup W] [Module D.host.E W] [Module (𝓞 D.host.E) W] [IsScalarTower (𝓞 D.host.E) D.host.E W]
  (f : W →ₗ[D.host.E] W)
namespace GlobalTheory.TwU.KerMove
theorem _root_.solution (M M' : Submodule (𝓞 D.host.E) W) (hM : ∀ x ∈ M, f x ∈ M') (Q : HeightOneSpectrum (𝓞 D.host.E)) (x : W)
    (hx : x ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal M) : f x ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal M' := by
  obtain ⟨s, hs, h⟩ := hx
  refine ⟨s, hs, ?_⟩
  have := hM _ h
  rwa [← LinearMap.coe_restrictScalars (𝓞 D.host.E) f, map_smul] at this
end GlobalTheory.TwU.KerMove
