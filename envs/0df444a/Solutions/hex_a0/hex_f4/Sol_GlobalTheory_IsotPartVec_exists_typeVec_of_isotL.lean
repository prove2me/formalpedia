-- Prove2me | solution 1 for GlobalTheory.IsotPartVec.exists_typeVec_of_isotL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:41.83114+00:00
-- url     : https://prove2.me/submissions/ebb91ca0-e99b-4d91-b2c2-f15f881cec17

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotInDetectByEqvMap
import Definitions.hex_54.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonzeroLiftPartTypeGivesNonzeroTypeVector
import Theorems.hex_38.hex_e0.Thm_GlobalTheory_IsotPartVec_actM_of_mult
import Theorems.hex_47.hex_e4.Thm_GlobalTheory_isotIn_detect_by_eqv_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.IsotPartVec
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
namespace GlobalTheory.IsotPartVec
theorem _root_.solution {D : D7} {V : HSp D} {n : ℕ} {Sp : D.what₂.Tau → SPar}
    (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (P : principalLevelFrame.RowPsi V n) (M : Mult.DSModel V Sp)
    (J : Set (GA D V)) (χ : GA D V → ℂ) (e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)) (π : Formalism.L2.NG.FinTyp D.host.E n)
    (h : principalLevelFrame.isotL θ P M J χ e π ≠ ⊥) :
    ∃ x ∈ π.S, x ≠ 0 ∧ principalLevelFrame.IsTypeVec (P.ψ ⁻¹' J) (fun κ => χ (P.ψ κ)) x := by
  obtain ⟨T, hT, hT0⟩ := (Submodule.ne_bot_iff _).1 h
  have hTg : T ∈ Mult.goodPart θ M J χ e := (Submodule.mem_inf.1 hT).1
  have hTi : T ∈ principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π := (Submodule.mem_inf.1 hT).2
  have hTm : T ∈ Mult.Mult θ M J χ := (Submodule.mem_inf.1 hTg).1
  obtain ⟨q, hq0, hq⟩ := GlobalTheory.isotIn_detect_by_eqv_map D (Mult.MMap M) (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π T hTi hT0
  refine ⟨q T, (hq T hTi).1, hq0, fun κ hκ => ?_⟩
  rw [← (hq T hTi).2 κ, actM_of_mult P M hTm κ hκ, map_smul]
end GlobalTheory.IsotPartVec
