-- Prove2me | solution 1 for GlobalTheory.CompactOpenLattice.vlat_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:13:20.270738+00:00
-- url     : https://prove2.me/submissions/e8b23f91-7bc6-4205-8ab5-205a15fb6b9f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2Isometry
import Definitions.hex_bd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
import Theorems.hex_ef.hex_1f.Thm_GlobalTheory_Cont_IsExtAt_eventually
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_0a.Thm_GlobalTheory_SchurLin_dualBall_mem_nhds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenLattice
open Filter Topology GlobalTheory.SchurLin ComplexConjugate
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {κ : Type} [Fintype κ]
namespace GlobalTheory.CompactOpenLattice
theorem _root_.solution {ψ : AddChar K ℂ} (hψc : Continuous ψ) (t : K) :
    ((vlat (κ := κ) ψ t : AddSubgroup (κ → K)) : Set (κ → K)) ∈ 𝓝 0 := by
  have h : ∀ i, ∀ᶠ x in 𝓝 (0 : κ → K), x i ∈ dualBall ψ t := fun i =>
    ((continuous_apply i).tendsto (0 : κ → K)).eventually (dualBall_mem_nhds hψc t)
  filter_upwards [Filter.eventually_all.2 h] with x hx using hx
end GlobalTheory.CompactOpenLattice
