-- Prove2me | solution 1 for Formalism.L2.Col.ctl_lamGBS_lamJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:06:55.89902+00:00
-- url     : https://prove2.me/submissions/de370c93-6fd3-4d19-9730-9e330a2b55ec

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Theorems.hex_92.hex_38.Thm_Formalism_L2_Col_ctl_ent
import Theorems.hex_68.hex_3c.Thm_Formalism_L2_Col_entB_zero_eq_atN
import Theorems.hex_74.hex_d0.Thm_Formalism_L2_Col_ctl_unitV_glm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_24.hex_b8.Thm_Formalism_L2_Col_ciIntAt_sum
import Theorems.hex_d8.hex_29.Thm_Formalism_L2_Col_glmPsi_apply
import Theorems.hex_5b.hex_3f.Thm_Formalism_L2_Col_ocbS_atN_of_lt
import Theorems.hex_c3.hex_75.Thm_Formalism_L2_Col_ocbS_eN_single
import Theorems.hex_04.hex_0c.Thm_Formalism_L2_Col_redP_det
import Theorems.hex_4d.hex_0b.Thm_Formalism_L2_Col_redP_sum
import Theorems.hex_71.hex_a9.Thm_Formalism_L2_Col_sl_supSum_eq
import Theorems.hex_5d.hex_3f.Thm_Formalism_L2_Col_sl_sup_ins
import Theorems.hex_2b.hex_67.Thm_Formalism_L2_Col_supSum_map_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {K k' : Type} [Field K] [Field k'] (e : (𝓞 E ⧸ P.asIdeal) ≃+* k') (σ₀ : K →+* ℂ)
    (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ r t j n : ℕ} (hkr : k₀ < r) (hrn : r + j * t ≤ n)
    {κ : Sp E n ≃ₗ[E] Sp E n} (hκ : κ ∈ GLint E n P) {H : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)}
    (hred : ∀ x ∈ stdAt E n P, redV P (κ x) = H.mulVec (redV P x)) :
    σ₀ (LocE.lamGBS q ψ₀ χ k₀ r t j n 0 κ.toLinearMap) =
      Formalism.L2.Forms.lamJ (glmPsi e σ₀ ψ₀) (fun s => glmChi e σ₀ (χ s)) r t j k₀ (H.map e) := by
  classical
  have hM : ∀ p p', p < n → p' < n →
      IntAt P (LocE.entB q k₀ 0 n 0 n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap p p') ∧
      redP P (LocE.entB q k₀ 0 n 0 n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap p p') = ctlE H p p' := by
    intro p p' hp hp'
    rw [entB_zero_eq_atN (z := κ.toLinearMap) hp hp', ocbS_eN_single (show p' < n + 0 from hp'), ocbS_atN_of_lt _ (show p < n + 0 from hp)]
    have h1 := ctl_ent (g := κ.toLinearMap) (fun x hx => (hκ x).2 hx) hred ⟨p, hp⟩ ⟨p', hp'⟩
    exact ⟨h1.1, h1.2.trans (by unfold ctlE; rw [dif_pos ⟨hp, hp'⟩])⟩
  have hS : ∀ x, x + 1 < r → (x ∈ SPsymF r k₀ ↔ x + 1 ≠ k₀) := by
    intro x hx
    unfold SPsymF
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  unfold LocE.lamGBS LocE.lamGvS Formalism.L2.Forms.lamJ
  rw [map_mul]
  congr 1
  · rw [← supSum_map_eq e (SPsymF r k₀) hS H, glmPsi_apply]
    congr 2
    have hI1 : ∀ i ∈ Finset.range (k₀ - 1), IntAt P (LocE.entB q k₀ 0 n 0 n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap i (i + 1)) :=
      fun i hi => (hM _ _ (by have := Finset.mem_range.1 hi; omega) (by have := Finset.mem_range.1 hi; omega)).1
    have hI2 : ∀ i ∈ Finset.range (r - k₀ - 1),
        IntAt P (LocE.entB q k₀ 0 n 0 n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap (k₀ + i) (k₀ + i + 1)) :=
      fun i hi => (hM _ _ (by have := Finset.mem_range.1 hi; omega) (by have := Finset.mem_range.1 hi; omega)).1
    rw [reduction_add (ciIntAt_sum _ _ hI1) (ciIntAt_sum _ _ hI2), redP_sum _ _ hI1, redP_sum _ _ hI2,
      Finset.sum_congr rfl fun i hi => (hM _ _ (by have := Finset.mem_range.1 hi; omega) (by have := Finset.mem_range.1 hi; omega)).2,
      Finset.sum_congr rfl fun i (hi : i ∈ Finset.range (r - k₀ - 1)) =>
        (hM _ _ (by have := Finset.mem_range.1 hi; omega) (by have := Finset.mem_range.1 hi; omega)).2]
    have hins := sl_sup_ins (r := r) (k := k₀) (c := 0) (j := r - k₀) (by omega) (ctlE H) (ctlE H) (fun _ _ => rfl)
      (fun i h1 h2 => by omega) (fun i _ => by rw [Nat.sub_zero])
    rw [show r - k₀ - 1 = r - k₀ - 1 from rfl, ← hins, sl_supSum_eq]
    symm
    have hsub : Finset.range r ⊆ Finset.range n := fun x hx =>
      Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) (show r ≤ n by omega))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hc : i + 1 < r ∧ i + 1 ≠ k₀
      · rw [if_pos ⟨hc.1, (hS i hc.1).2 hc.2⟩, if_pos hc, dif_pos (show i + 1 < n by omega)]
        unfold ctlE
        rw [dif_pos ⟨by omega, by omega⟩]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, (hS i h.1).1 h.2⟩)]
    · intro i _ hi
      rw [Finset.mem_range] at hi
      rw [if_neg (fun h => by omega)]
  · rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hbd : ∀ s : Fin t, r + i * t + s.1 < n := fun s => by
      have h1 : (i + 1) * t ≤ j * t := Nat.mul_le_mul_right t hi'
      rw [Nat.succ_mul] at h1
      have := s.2
      omega
    rw [ctl_unitV_glm e σ₀ (χ i)]
    congr 1
    rw [redP_det (Matrix.of fun s s' : Fin t => LocE.entB q k₀ 0 n 0 n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap
      (r + i * t + s.1) (r + i * t + s'.1)) (fun s s' => (hM _ _ (hbd s) (hbd s')).1)]
    refine (RingHom.map_det e.toRingHom _).trans ?_
    congr 1
    ext s s'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.of_apply, (hM _ _ (hbd s) (hbd s')).2]
    unfold Formalism.L2.Forms.blkMat Formalism.L2.Forms.entN ctlE
    rw [dif_pos ⟨hbd s, hbd s'⟩, dif_pos ⟨hbd s, hbd s'⟩]
    rfl
end Formalism.L2.Col
