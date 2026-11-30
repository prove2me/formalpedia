-- Prove2me | solution 1 for PositivityTheory.RgJS.completeHomogeneousGenerating.pi_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:34:38.07116+00:00
-- url     : https://prove2.me/submissions/78b13359-8a18-458a-9210-acba75bacd0c

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_2e.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_HGenerators_CompleteHomogeneousGenerating
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


section
noncomputable section
open Finset
namespace PositivityTheory.RgJS
namespace completeHomogeneousGenerating
private theorem summable_norm_mul_and_hasSum_mul_tsum {ι : Type} (a : ℕ → ℂ) (b : ι → ℂ) (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) :
    Summable (fun x : ℕ × ι => ‖a x.1 * b x.2‖) ∧
      HasSum (fun x : ℕ × ι => a x.1 * b x.2) ((∑' k, a k) * ∑' k, b k) := by
  refine ⟨?_, ?_⟩
  · refine (Summable.mul_of_nonneg ha hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun x => ?_
    exact (norm_mul _ _).symm
  · rw [tsum_mul_tsum_of_summable_norm ha hb]
    exact (summable_mul_of_summable_norm ha hb).hasSum
end completeHomogeneousGenerating
end PositivityTheory.RgJS
end
end

set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.completeHomogeneousGenerating
namespace PositivityTheory.RgJS.completeHomogeneousGenerating
theorem _root_.solution (m : ℕ) : ∀ (f : Fin m → ℕ → ℂ), (∀ i, Summable (fun n => ‖f i n‖)) →
    Summable (fun k : Fin m → ℕ => ‖∏ i, f i (k i)‖) ∧ HasSum (fun k : Fin m → ℕ => ∏ i, f i (k i)) (∏ i, ∑' n, f i n) := by
  induction m with
  | zero =>
    intro f _
    refine ⟨Summable.of_finite, ?_⟩
    simpa using (hasSum_fintype (fun k : Fin 0 → ℕ => ∏ i, f i (k i)))
  | succ n ih =>
    intro f hf
    obtain ⟨hs1, hh1⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    obtain ⟨hN2, hH2⟩ := summable_norm_mul_and_hasSum_mul_tsum (f 0) (fun k : Fin n → ℕ => ∏ i, f i.succ (k i)) (hf 0)
      (hs1.congr fun _ => rfl)
    rw [hh1.tsum_eq] at hH2
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    have hcomp : ∀ x : ℕ × (Fin n → ℕ),
        ∏ i, f i (e x i) = f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i) := by
      intro x
      rw [Fin.prod_univ_succ]
      simp [e, Fin.consEquiv]
    constructor
    · rw [← e.summable_iff]
      refine hN2.congr fun x => ?_
      simp only [Function.comp_apply]
      rw [hcomp]
    · rw [← e.hasSum_iff]
      have hfun : ((fun k : Fin (n + 1) → ℕ => ∏ i, f i (k i)) ∘ e) =
          fun x => f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i) := funext hcomp
      rw [hfun, Fin.prod_univ_succ]
      exact hH2
end PositivityTheory.RgJS.completeHomogeneousGenerating
