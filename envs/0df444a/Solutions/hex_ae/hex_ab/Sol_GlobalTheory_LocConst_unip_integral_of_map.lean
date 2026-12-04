-- Prove2me | solution 1 for GlobalTheory.LocConst.unip_integral_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:20:05.892073+00:00
-- url     : https://prove2.me/submissions/f0d46584-e97b-4279-a0f2-47f875d091e4

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_be.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentConstantTermVanishStatement
import Definitions.hex_fa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsParabolicIsotropicFlagStabilizerSplitPlaceStatement
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_d3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentUnipotentIntegralVanishSplitPlace
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocConst
variable {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H]
namespace GlobalTheory.LocConst
theorem _root_.solution (e : G ≃ₜ* H) (N : Subgroup G) (ν : Measure N) [ν.IsHaarMeasure] {f : G → ℂ}
    {f' : H → ℂ} (hf : ∀ g, f' (e g) = f g) (x y : G)
    (h : ∀ (ν' : Measure (N.map (e : G →* H))) [ν'.IsHaarMeasure],
      Integrable (fun u : N.map (e : G →* H) => f' (e x * u * e y)) ν' ∧
        ∫ u : N.map (e : G →* H), f' (e x * u * e y) ∂ν' = 0) :
    Integrable (fun n : N => f (x * n * y)) ν ∧ ∫ n : N, f (x * n * y) ∂ν = 0 := by
  let ψ := (mapSubgroupEquiv e N).toHomeomorph.toMeasurableEquiv
  haveI : (Measure.map ψ ν).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map ν (mapSubgroupEquiv e N)
  obtain ⟨h1, h2⟩ := h (Measure.map ψ ν)
  have key : ∀ n : N, f' (e x * (ψ n : H) * e y) = f (x * n * y) := fun n => by
    change f' (e x * e n * e y) = _
    rw [← map_mul, ← map_mul, hf]
  refine ⟨((integrable_map_equiv ψ _).1 h1).congr (.of_forall key), ?_⟩
  rw [← h2, integral_map_equiv]
  exact integral_congr_ae (.of_forall fun n => (key n).symm)
end GlobalTheory.LocConst
