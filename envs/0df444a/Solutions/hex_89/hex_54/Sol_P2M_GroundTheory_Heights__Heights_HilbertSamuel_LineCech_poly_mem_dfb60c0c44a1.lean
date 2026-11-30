-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_poly_mem_dfb60c0c44a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:09:50.150163+00:00
-- url     : https://prove2.me/submissions/2b6547a3-06c7-4395-90a0-626c5eae8583

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_60.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_monomial_ee65d3fff713
import Theorems.hex_06.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_one_mem_5b8726b66713
import Theorems.hex_20.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_zero_mem_f633eea6586e
import Theorems.hex_37.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_add_same_3ff85b175c6d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}
variable (S)
variable {S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution (c : Unit → ℤ) (hc : 0 ≤ c ()) (i j : ℕ) (p : MRingOver S L)
    (hp : IsMultiHomog p (fun _ => (c ()).toNat + (i + j)))
    (hT : Xc S 0 ^ i * Xc S 1 ^ j ∈ KH.cellMon S c01.1) :
    LocalizedModule.mk (Ideal.Quotient.mk ⊥ p : QM S) (⟨_, hT⟩ : KH.cellMon S c01.1) ∈ cobAt S c := by
  classical
  let φ : QM S →+ LocalizedModule (KH.cellMon S c01.1) (QM S) :=
    AddMonoidHom.mk' (fun m => LocalizedModule.mk m ⟨_, hT⟩) fun a b => mk_add_same a b _
  have hφ : ∀ m, LocalizedModule.mk m (⟨_, hT⟩ : KH.cellMon S c01.1) = φ m := fun _ => rfl
  rw [hφ, p.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [← hφ]
  have hdeg : μ ⟨(), 0⟩ + μ ⟨(), 1⟩ = (c ()).toNat + (i + j) := by
    have := hp μ hμ ()
    rwa [show ∑ x : Fin 2, μ ⟨(), x⟩ = μ ⟨(), 0⟩ + μ ⟨(), 1⟩ from Fin.sum_univ_two _] at this
  by_cases h0 : i ≤ μ ⟨(), 0⟩
  · have hle : Finsupp.single (⟨(), 0⟩ : Σ _ : Unit, Fin 2) i ≤ μ := Finsupp.single_le_iff.mpr h0
    have hmono : monomial μ (coeff μ p) =
        Xc S 0 ^ i * monomial (μ - Finsupp.single ⟨(), 0⟩ i) (coeff μ p) := by
      rw [Xc, X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le hle]
    rw [hmono]
    refine chart_one_mem c i j ((c ()).toNat + j) (by omega) _ (isMultiHomog_monomial ?_ _) hT
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    simp
    omega
  · have h1 : j ≤ μ ⟨(), 1⟩ := by omega
    have hle : Finsupp.single (⟨(), 1⟩ : Σ _ : Unit, Fin 2) j ≤ μ := Finsupp.single_le_iff.mpr h1
    have hmono : monomial μ (coeff μ p) =
        Xc S 1 ^ j * monomial (μ - Finsupp.single ⟨(), 1⟩ j) (coeff μ p) := by
      rw [Xc, X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le hle]
    rw [hmono]
    refine chart_zero_mem c i j ((c ()).toNat + i) (by omega) _ (isMultiHomog_monomial ?_ _) hT
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    simp
    omega
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
