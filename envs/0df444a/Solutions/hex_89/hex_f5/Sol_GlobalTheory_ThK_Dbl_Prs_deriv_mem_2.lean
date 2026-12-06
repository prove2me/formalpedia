-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Prs.deriv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:13:11.786892+00:00
-- url     : https://prove2.me/submissions/7cff3d3c-bc6f-4395-8dd6-2db70378c6db

import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_5d.hex_bc.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsB
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dens
open PositivityTheory.ThKF (ArchOp PureAct)
open PositivityTheory.ThK (LocRepEx)
open GlobalTheory.ThK.Dbl.Prs
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {R : RealMaps F a a'} {Rf : FinMaps F a a'} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
  {om' : Rep σ G.V' G.W}
namespace GlobalTheory.ThK.Dbl.Prs
theorem _root_.solution {κ : Type} [Fintype κ] (U : Submodule ℂ (SInf F κ)) [FiniteDimensional ℂ U] (u : ℝ → SInf F κ)
    (hu : ∀ t, u t ∈ U) (f : SInf F κ) (h : ∀ x, HasDerivAt (fun t => u t x) (f x) 0) : f ∈ U := by
  let c : SInf F κ →ₗ[ℂ] (κ → mixedEmbedding.mixedSpace F) → ℂ := ⟨⟨fun g => g, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have h1 : Tendsto (fun t : ℝ => c (((t : ℂ)⁻¹) • (u t - u 0))) (𝓝[≠] 0) (𝓝 (c f)) := tendsto_pi_nhds.2 fun x => by
    refine (h x).tendsto_slope_zero.congr fun t => ?_
    show _ = (t : ℂ)⁻¹ * (u t x - u 0 x)
    rw [zero_add, Complex.real_smul, Complex.ofReal_inv]
  obtain ⟨g, hg, e⟩ := (U.map c).closed_of_finiteDimensional.mem_of_tendsto h1
    (Eventually.of_forall fun t => ⟨_, U.smul_mem _ (sub_mem (hu t) (hu 0)), rfl⟩)
  exact (DFunLike.coe_injective e : g = f) ▸ hg
end GlobalTheory.ThK.Dbl.Prs
