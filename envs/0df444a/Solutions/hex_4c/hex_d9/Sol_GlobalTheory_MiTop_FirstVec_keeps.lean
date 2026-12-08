-- Prove2me | solution 1 for GlobalTheory.MiTop.FirstVec.keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:58:57.365515+00:00
-- url     : https://prove2.me/submissions/66d72977-4eeb-4bca-a470-ae7a6ee7ed8e

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_MiTop_FirstVec_mul_single_mul
import Theorems.hex_5c.hex_3f.Thm_GlobalTheory_MiTop_FirstVec_sum_single
import Theorems.hex_a3.hex_aa.Thm_GlobalTheory_MiTop_FirstVec_sum_scal
import Theorems.hex_e6.hex_ac.Thm_GlobalTheory_MiTop_FirstVec_zero_tidy
import Theorems.hex_3d.hex_5c.Thm_GlobalTheory_MiTop_FirstVec_eq_of_psiE
import Theorems.hex_78.hex_80.Thm_GlobalTheory_MiTop_FirstVec_simpleSum_eq
import Theorems.hex_ca.hex_8b.Thm_GlobalTheory_MiTop_FirstVec_psiBes_one
import Theorems.hex_75.hex_49.Thm_GlobalTheory_MiTop_FirstVec_pX_Z
import Theorems.hex_1c.hex_7b.Thm_GlobalTheory_MiTop_FirstVec_flag_act
import Theorems.hex_38.hex_67.Thm_GlobalTheory_MiTop_FirstVec_exists_elem
import Theorems.hex_e6.hex_ed.Thm_GlobalTheory_MiTop_FirstVec_upSum_one
import Theorems.hex_3c.hex_37.Thm_GlobalTheory_MiTop_FirstVec_upSum_add
import Theorems.hex_6f.hex_7a.Thm_GlobalTheory_MiTop_FirstVec_entry_rat
import Theorems.hex_4c.hex_a6.Thm_GlobalTheory_MiTop_FirstVec_jX_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7d.hex_ae.Thm_GlobalTheory_MixPer_simpleSum_eq
import Theorems.hex_ee.hex_19.Thm_GlobalTheory_MixPer_upSum_add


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
set_option maxHeartbeats 1000000
namespace GlobalTheory.MiTop.FirstVec
theorem _root_.solution (hψ : ∃ s, psiE ψ s ≠ 1) (hz' : z' ≠ 0) (hZ : d.j0 *ᵥ ratV z = d'.j0 *ᵥ ratV z')
    (hN : flagN d = flagN d') (hc : ∀ n ∈ flagN d, psiBes ψ d 1 z n = psiBes ψ d' 1 z' n) :
    Keeps (d'.pX ⬝ d.jX) (d.pX ⬝ d'.jX) := by
  intro i j hij
  have hV := jX_eq hz' hZ.symm hN.symm
  have key : ∀ (s : AE D) (n : GA D S), mt S n ⬝ d.jX = d.jX ⬝ (1 + Matrix.single i j s) →
      d'.pX ⬝ (mt S n ⬝ d'.jX) = 1 + Matrix.of fun p q => s * ((d'.pX ⬝ d.jX) p i * (d.pX ⬝ d'.jX) j q) := fun s n h1 => by
    conv_lhs => rw [hV, ← Matrix.mul_assoc (mt S n), h1, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, ← hV, Matrix.mul_add,
      d'.pX_jX, Matrix.mul_assoc, ← Matrix.mul_assoc d'.pX, mul_single_mul]
  refine ⟨fun p q hpq => ?_, ?_⟩
  · obtain ⟨n, hn, h1, -⟩ := exists_elem d (ratV z) hij 1
    have := (flag_act d' (ratV z') (hN ▸ hn)).1 p q hpq
    rw [key 1 n h1] at this
    rw [Matrix.add_apply, add_eq_left, Matrix.of_apply, one_mul] at this
    exact this
  · refine eq_of_psiE hψ (sum_mem fun p _ => sum_mem fun q _ => ?_) (by split_ifs; exacts [one_mem _, zero_mem _]) fun s => ?_
    · split_ifs
      exacts [mul_mem (entry_rat d d' _ _) (entry_rat d' d _ _), zero_mem _]
    obtain ⟨n, hn, h1, h2⟩ := exists_elem d (ratV z) hij s
    have h := hc n hn
    have e1 : simpleSum d z n = s * if j.1 = i.1 + 1 then 1 else 0 := by
      rw [simpleSum_eq, h1, h2, pX_Z, ← Matrix.mul_assoc, d.pX_jX, Matrix.one_mul, upSum_add, upSum_one, zero_tidy]
      exact sum_single i j s
    have e2 : simpleSum d' z' n = s * ∑ p : Fin ρ, ∑ q : Fin ρ,
        (if q.1 = p.1 + 1 then (d'.pX ⬝ d.jX) p i * (d.pX ⬝ d'.jX) j q else 0) := by
      rw [simpleSum_eq, key s n h1, ← hZ, h2, hZ, pX_Z, upSum_add, upSum_one, zero_tidy]
      exact sum_scal _ s
    rw [psiBes_one, psiBes_one, e1, e2] at h
    exact h.symm
end GlobalTheory.MiTop.FirstVec
