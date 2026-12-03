-- Prove2me | solution 1 for GlobalTheory.FinTranslate.dRho_heisO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:23.112172+00:00
-- url     : https://prove2.me/submissions/2e8721ac-2d0e-43c8-9cc4-1ec3dfb31885

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Theorems.hex_32.hex_73.Thm_GlobalTheory_FinTranslate_symplOH_fin_real
import Theorems.hex_66.hex_00.Thm_GlobalTheory_FinTranslate_symplOH_real_fin
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1d.hex_6d.Thm_GlobalTheory_RealLineAt_lineAt_exists_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinTranslate
open GlobalTheory.DualPairCheck
variable {D : D7}
variable (S T : HSp D)
variable {S T}
variable (S T)
variable (ψ : AddChar (AF D.host.F) ℂ)
variable {S T ψ}
namespace GlobalTheory.FinTranslate
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) {u : WO S T} (hu : u.map (infPart D) = 0) (τ : D.what₂.Tau)
    (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (g : WO S T → ℂ) :
    Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z (heisO ψ S T u g) =
      heisO ψ S T u (Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z g) := by
  have hL : IsLineAt θ τ z (lineAt θ τ z) := Classical.epsilon_spec ((GlobalTheory.RealLineAt.lineAt_exists_unique D).1 θ hθ _ _ τ z)
  funext x
  have key : ∀ t, heisO ψ S T (lineAt θ τ z t) (heisO ψ S T u g) = heisO ψ S T u (heisO ψ S T (lineAt θ τ z t) g) := by
    intro t
    rw [heisO_heisO, heisO_heisO, symplOH_fin_real hu (hL.2.1 t), symplOH_real_fin hu (hL.2.1 t), add_comm]
  unfold Formalism.IndefR.Datum.dRho
  rw [heisO, ← deriv_const_mul_field]
  congr 1
  funext t
  rw [key]
  rfl
end GlobalTheory.FinTranslate
