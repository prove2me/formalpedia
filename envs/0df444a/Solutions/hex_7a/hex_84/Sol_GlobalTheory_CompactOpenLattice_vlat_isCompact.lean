-- Prove2me | solution 1 for GlobalTheory.CompactOpenLattice.vlat_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:46.351981+00:00
-- url     : https://prove2.me/submissions/ebc550a9-c482-41dc-9093-d8c8d8a56839

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2Isometry
import Definitions.hex_bd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
import Theorems.hex_ab.hex_ad.Thm_GlobalTheory_CompactOpenLattice_vlat_isOpen
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_36.hex_38.Thm_GlobalTheory_SchurLin_dualBall_subset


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
theorem _root_.solution {ψ : AddChar K ℂ} (hψc : Continuous ψ) {x₀ : K} (hx₀ : ψ x₀ ≠ 1) {t : K} (ht : t ≠ 0) :
    IsCompact ((vlat (κ := κ) ψ t : AddSubgroup (κ → K)) : Set (κ → K)) := by
  refine (isCompact_univ_pi (fun _ : κ =>
    IsNonarchimedeanLocalField.isCompact_closedBall K (ValuativeRel.valuation K (x₀ / t)))).of_isClosed_subset
    (AddSubgroup.isClosed_of_isOpen _ (vlat_isOpen hψc t)) ?_
  intro x hx i _
  exact dualBall_subset hx₀ ht (hx i)
end GlobalTheory.CompactOpenLattice
