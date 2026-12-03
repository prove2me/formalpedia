-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adj_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:06:57.309875+00:00
-- url     : https://prove2.me/submissions/01e99134-dc55-4dc7-8740-aa71fe69177e

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_cb.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_anti
import Theorems.hex_92.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_interlace_nat
import Theorems.hex_63.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sgNat_eq
import Theorems.hex_6c.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_facts
import Theorems.hex_81.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_scaleMat_conjTranspose
import Theorems.hex_5c.hex_fa.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_scale_cancel
import Theorems.hex_c6.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_hw_pos
import Theorems.hex_80.hex_0f.Thm_Formalism_BranchingDeterminantCap_branch_norm_trace
import Theorems.hex_0e.hex_98.Thm_Formalism_GradedWeylDivisibility_fockRowAdj
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_31.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colEmb_inj
import Theorems.hex_91.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_rename
import Theorems.hex_ed.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_adjoint_bound
import Theorems.hex_9d.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_self_eq_re
import Theorems.hex_4c.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowAct_rename
import Theorems.hex_d8.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_scaleMat_transpose
import Theorems.hex_15.hex_97.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sqAct_of_last_zero
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg) (T : ℕ) (hT : 0 < T) (G : GL (Fin (n + 1)) ℂ)
    (hG : (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = scaleMat n T)
    (io : ↥(dualWeyl ℂ n n (sgNat sg)) →ₗ[ℂ] MvPolynomial (Fin (n + 1) × Fin n) ℂ)
    (hio2 : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (f f' : ↥(dualWeyl ℂ n n (sgNat sg))),
        (f' : MvPolynomial (Fin n × Fin n) ℂ) = rowAct ℂ g (f : MvPolynomial (Fin n × Fin n) ℂ) →
          io f' = rowAct ℂ (Formalism.BranchingDeterminantCap.extM ℂ g) (io f))
    (hio3 : ∀ h : ↥(dualWeyl ℂ n n (sgNat sg)), (h : MvPolynomial (Fin n × Fin n) ℂ) = hw ℂ le_rfl (sgNat sg) →
        io h = ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) : ℤ) : ℂ) •
          Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg))
    (hio4 : ∀ f, ∀ m ∈ (io f).support, rowDeg m (Fin.last n) = ∑ i, (lamNat lt i - sgNat sg i))
    (P0 : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ)
    (hP0V : ∀ F, P0 F ∈ delSq ℂ n sg)
    (hP0 : ∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
      fockF (P0 F) v = fockF F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩)))
    (F : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) :
    (fockF (P0 F) (P0 F)).re ≤
      ((1 / Real.sqrt T) ^ (2 * ∑ i, (lamNat lt i - sgNat sg i)) *
        ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) : ℤ) : ℝ) ^ 2 *
        (fockF (Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg)) (Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg))).re /
        (fockF (hw ℂ le_rfl sg.natW) (hw ℂ le_rfl sg.natW)).re) *
      (fockF (sqAct ℂ (n + 1) lt G F) (sqAct ℂ (n + 1) lt G F)).re := by
  set d := ∑ i, (lamNat lt i - sgNat sg i) with hd
  set t : ℝ := 1 / Real.sqrt T with ht
  set c := Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) with hc
  set ξ := Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg) with hξ
  obtain ⟨tw1, -, tw3⟩ := twist_facts lt sg h0 hI
  have hmem : dpow n sg.detShift.toNat * P0 F ∈ dualWeyl ℂ n n (sgNat sg) :=
    Formalism.GradedWeylDivisibility.weylLeDual ℂ n n le_rfl _ (fun a b h => by
      rw [sgNat_eq lt sg h0 hI]; exact Nat.add_le_add_right (natW_anti sg h) _) (tw1 _ (hP0V F))
  set y : ↥(dualWeyl ℂ n n (sgNat sg)) := ⟨_, hmem⟩ with hy
  have hNT := (Formalism.BranchingDeterminantCap.branch_norm_trace n (lamNat lt) (sgNat sg) t (interlace_nat lt sg h0 hI) io hio2 hio3 hio4).2 y
  have hrat := tw3 (P0 F) (hP0V F)
  set Z := rowAct ℂ (Formalism.BranchingDeterminantCap.zScale n t) (io y) with hZ
  set J := rename (colEmb (n + 1) n) Z with hJ

  have hr : ∀ {σ : Type} (f : MvPolynomial σ ℂ), fockF f f = (((fockF f f).re : ℝ) : ℂ) :=
    fun f => fock_self_eq_re f
  set a := (fockF Z Z).re
  set hn := (fockF (hw ℂ le_rfl (sgNat sg)) (hw ℂ le_rfl (sgNat sg))).re
  set x := (fockF ξ ξ).re
  set yy := (fockF (y : MvPolynomial (Fin n × Fin n) ℂ) y).re
  set p := (fockF (P0 F) (P0 F)).re
  set hs := (fockF (hw ℂ le_rfl sg.natW) (hw ℂ le_rfl sg.natW)).re
  have hn0 : 0 < hn := fock_hw_pos le_rfl _
  have hs0 : 0 < hs := fock_hw_pos le_rfl _
  have e1 : a * hn = t ^ (2 * d) * (c : ℝ) ^ 2 * x * yy := by
    rw [hr Z, hr (hw ℂ le_rfl (sgNat sg)), hr ξ, hr (y : MvPolynomial (Fin n × Fin n) ℂ)] at hNT
    exact_mod_cast hNT
  have e2 : yy * hs = p * hn := by
    rw [hr (dpow n sg.detShift.toNat * P0 F), hr (hw ℂ le_rfl (sgNat sg)), hr (P0 F),
      hr (hw ℂ le_rfl sg.natW)] at hrat
    have h' : yy / hn = p / hs := by exact_mod_cast hrat
    rw [div_eq_div_iff hn0.ne' hs0.ne'] at h'
    exact h'
  have hx0 : 0 ≤ x := fock_self_re_nonneg ξ
  have hK : 0 ≤ t ^ (2 * d) * (c : ℝ) ^ 2 * x / hs := by
    have : 0 ≤ t := by rw [ht]; positivity
    positivity
  apply fock_adjoint_bound (P0 F) (sqAct ℂ (n + 1) lt G F) J _ hK
  · rw [hP0 F (P0 F) (hP0V F) hmem, sqAct_of_last_zero ℂ lt h0 G F, hG, scaleMat_transpose, Formalism.GradedWeylDivisibility.fockRowAdj,
      scaleMat_conjTranspose, hJ, rowAct_rename, hZ, scale_cancel n d T hT _ (hio4 y)]
  · rw [hJ, fockF_rename _ (colEmb_inj _ _)]
    apply le_of_eq
    have e3 : (a * hs) * hn = (t ^ (2 * d) * (c : ℝ) ^ 2 * x * p) * hn := by
      linear_combination hs * e1 + (t ^ (2 * d) * (c : ℝ) ^ 2 * x) * e2
    have e4 := mul_right_cancel₀ hn0.ne' e3
    field_simp
    linarith
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
