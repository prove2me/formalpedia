-- Prove2me | solution 1 for GlobalTheory.MiTop.FirstVec.last_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:59:02.565651+00:00
-- url     : https://prove2.me/submissions/ee8a750a-28a6-4e51-a9f6-2b3c7591e95a

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
import Theorems.hex_4a.hex_8b.Thm_GlobalTheory_MiTop_FirstVec_last_dot
import Theorems.hex_a9.hex_42.Thm_GlobalTheory_MiTop_FirstVec_mulVec_single_at
import Theorems.hex_3d.hex_5c.Thm_GlobalTheory_MiTop_FirstVec_eq_of_psiE
import Theorems.hex_78.hex_80.Thm_GlobalTheory_MiTop_FirstVec_simpleSum_eq
import Theorems.hex_ca.hex_8b.Thm_GlobalTheory_MiTop_FirstVec_psiBes_one
import Theorems.hex_75.hex_49.Thm_GlobalTheory_MiTop_FirstVec_pX_Z
import Theorems.hex_e5.hex_85.Thm_GlobalTheory_MiTop_FirstVec_exists_transl
import Theorems.hex_e6.hex_ed.Thm_GlobalTheory_MiTop_FirstVec_upSum_one
import Theorems.hex_6f.hex_7a.Thm_GlobalTheory_MiTop_FirstVec_entry_rat
import Theorems.hex_4c.hex_a6.Thm_GlobalTheory_MiTop_FirstVec_jX_eq
import Theorems.hex_7d.hex_ae.Thm_GlobalTheory_MixPer_simpleSum_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
variable {d : HypDec S S₀ ρ} {d' : HypDec S S₁ ρ} {z : Fin S₀.rank → D.host.E} {z' : Fin S₁.rank → D.host.E}
namespace GlobalTheory.MiTop.FirstVec
theorem _root_.solution (hψ : ∃ s, psiE ψ s ≠ 1) (hz : z ≠ 0) (hz' : z' ≠ 0) (hZ : d.j0 *ᵥ ratV z = d'.j0 *ᵥ ratV z')
    (hN : flagN d = flagN d') (hc : ∀ n ∈ flagN d, psiBes ψ d 1 z n = psiBes ψ d' 1 z' n) (j : Fin ρ) (hj : j.1 + 1 = ρ) :
    UniRow (d'.pX ⬝ d.jX) j := by
  intro i _
  have hl : ∀ w : Fin ρ → AE D, ell D ρ ⬝ᵥ w = w j := fun w => last_dot w j hj
  refine eq_of_psiE hψ (entry_rat d d' j i) (by split_ifs; exacts [one_mem _, zero_mem _]) fun s => ?_
  obtain ⟨n, hn, h1, h2⟩ := exists_transl d hz (Pi.single i s)
  have h := hc n hn
  have h1' : mt S n ⬝ d'.jX = d'.jX := by
    conv_lhs => rw [jX_eq hz' hZ.symm hN.symm, ← Matrix.mul_assoc, h1, ← jX_eq hz' hZ.symm hN.symm]
  have e1 : simpleSum d z n = s * if i = j then 1 else 0 := by
    rw [simpleSum_eq, h1, h2, Matrix.mulVec_add, pX_Z, hl, d.pX_jX, upSum_one, mulVec_single_at, d.pX_jX, Matrix.one_apply]
    exact congrArg (s * ·) (if_congr eq_comm rfl rfl)
  have e2 : simpleSum d' z' n = s * (d'.pX ⬝ d.jX) j i := by
    rw [simpleSum_eq, h1', ← hZ, h2, Matrix.mulVec_add, hZ, pX_Z, hl, d'.pX_jX, upSum_one, mulVec_single_at]
  rw [psiBes_one, psiBes_one, e1, e2] at h
  exact h.symm
end GlobalTheory.MiTop.FirstVec
