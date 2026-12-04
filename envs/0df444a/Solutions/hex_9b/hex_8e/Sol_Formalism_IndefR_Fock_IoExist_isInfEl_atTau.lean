-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.isInfEl_atTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:39.597559+00:00
-- url     : https://prove2.me/submissions/a1c7e53e-34bb-4846-8037-15db9f277e58

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_f3.hex_c6.Thm_Formalism_IndefR_Eqv_atTau_eq
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC
import Theorems.hex_02.hex_46.Thm_Formalism_IndefR_Eqv_isAtTau_atH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D} {S' : D.what₂.Tau → SPar}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (W : HSp D) (τ : D.what₂.Tau)
    (g : Matrix (Fin W.rank) (Fin W.rank) ℂ) (hg : gᴴ * gramAt D W τ * g = gramAt D W τ)
    (G : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (hG : G τ = g) (hG' : ∀ τ', τ' ≠ τ → G τ' = 1) :
    IsInfEl θ W G (atTau θ W τ g) := by
  obtain rfl := Formalism.IndefR.Eqv.eq_thetaC D hθ
  rw [Formalism.IndefR.Eqv.atTau_eq D W τ g hg]
  have h := Formalism.IndefR.Eqv.isAtTau_atH D W τ g hg
  refine ⟨h.1, fun τ' => ?_⟩
  by_cases e : τ' = τ
  · subst e; rw [h.2.1, hG]
  · rw [h.2.2 τ' e, hG' τ' e]
end Formalism.IndefR.Fock.IoExist
