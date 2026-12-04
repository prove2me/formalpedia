-- Prove2me | solution 1 for Formalism.IndefR.Eqv.dH_smul_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:40:41.043552+00:00
-- url     : https://prove2.me/submissions/81c3d33f-2e80-4532-97fd-a6e23373099a

import Definitions.hex_15.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobDer
import Definitions.hex_6d.hex_99.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_Sobolev2
import Theorems.hex_7f.hex_e0.Thm_Formalism_IndefR_Eqv_natCast_lt_inf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {f : WO S T → ℂ} {L : (Fin k → ℝ) →+ WO S T} {n : ℕ} (l : Fin n → Fin k) {x y : WO S T}
    (c : ℂ) (h : Gf ψ L f y = fun t => c * Gf ψ L f x t) (hs : ContDiff ℝ ∞ (Gf ψ L f x)) :
    dH ψ L l f y = c * dH ψ L l f x := by
  have e : dH ψ L l f y = iteratedFDeriv ℝ n (Gf ψ L f y) 0 (fun i => Pi.single (l i) 1) := rfl
  have e' : dH ψ L l f x = iteratedFDeriv ℝ n (Gf ψ L f x) 0 (fun i => Pi.single (l i) 1) := rfl
  rw [e, e', h]
  have h2 : (fun t => c * Gf ψ L f x t) = c • Gf ψ L f x := rfl
  have hs' : ContDiff ℝ n (Gf ψ L f x) := hs.of_le (natCast_lt_inf n).le
  rw [h2]
  first
    | (rw [iteratedFDeriv_const_smul_apply hs']; rfl)
    | (rw [iteratedFDeriv_const_smul_apply hs'.contDiffAt]; rfl)
    | (rw [iteratedFDeriv_const_smul_apply (hs.contDiffAt)]; rfl)
end Formalism.IndefR.Eqv
