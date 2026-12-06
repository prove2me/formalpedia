-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.offOpen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:12:52.43956+00:00
-- url     : https://prove2.me/submissions/220fcc21-a439-4940-98a2-040fc1bf5e2b

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_ThK_Dbl_IsEmb_rat
import Theorems.hex_ce.hex_91.Thm_GlobalTheory_ThK_Dbl_IsPar_inv
import Theorems.hex_6e.hex_89.Thm_GlobalTheory_ThK_Dbl_IsPar_mul
import Theorems.hex_e3.hex_70.Thm_GlobalTheory_ThK_Dbl_Off_Gen_cols
import Theorems.hex_8f.hex_20.Thm_GlobalTheory_ThK_Dbl_Off_Gen_conj
import Theorems.hex_22.hex_77.Thm_GlobalTheory_ThK_Dbl_Off_Gen_det
import Theorems.hex_7a.hex_71.Thm_GlobalTheory_ThK_Dbl_Off_Gen_fix
import Theorems.hex_6f.hex_0b.Thm_GlobalTheory_ThK_Dbl_Off_det_ne
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_ThK_Dbl_Off_det_one
import Theorems.hex_bd.hex_ef.Thm_GlobalTheory_ThK_Dbl_Off_exists_gi
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_ThK_Dbl_Off_form_mul
import Theorems.hex_f7.hex_20.Thm_GlobalTheory_ThK_Dbl_Off_frame
import Theorems.hex_6f.hex_f2.Thm_GlobalTheory_ThK_Dbl_Off_incM_zero
import Theorems.hex_e9.hex_3c.Thm_GlobalTheory_ThK_Dbl_Off_inj
import Theorems.hex_55.hex_ed.Thm_GlobalTheory_ThK_Dbl_Off_mm
import Theorems.hex_2a.hex_44.Thm_GlobalTheory_ThK_Dbl_Off_par_iff
import Theorems.hex_48.hex_93.Thm_GlobalTheory_ThK_Dbl_incM_conj
import Theorems.hex_0d.hex_38.Thm_GlobalTheory_ThK_Dbl_incM_inj
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_ThK_Dbl_incM_mul
import Theorems.hex_b9.hex_0f.Thm_GlobalTheory_ThK_Dbl_mem_parabolic_GL2_iff
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_ThK_Dbl_par_rat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open Off
theorem solution : OffOpen := by
  intro F E _ _ _ _ _ σ B₀ n Y r s _ hY e he γ hγ hno
  obtain ⟨A, B, hL, iso⟩ := frame (inv_mem hγ)
  obtain ⟨S, hS⟩ := exists_gi A
  set K := 1 - S * A with hK
  have aK : A * K = 0 := by rw [hK, Matrix.mul_sub, ← Matrix.mul_assoc, hS]; simp
  have kK : ∀ Z : Matrix (Fin n) (Fin n) E, A * Z = 0 → K * Z = Z := fun Z h => by rw [hK, Matrix.sub_mul, Matrix.mul_assoc, h]; simp
  have bC : Bᵀ * Y.J * (B * K).map σ = 0 := by
    rw [mm, ← Matrix.mul_assoc, ← iso, Matrix.mul_assoc, ← mm, aK, Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
  have cC : (B * K)ᵀ * Y.J * (B * K).map σ = 0 := by
    rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, bC, Matrix.mul_zero]
  have norm : ∀ δ : UA σ Y.J, ∀ d, mat δ = incM F d → δ ∈ ratU σ Y.J → γ * e (1, δ) * γ⁻¹ ∈ par2 σ Y →
      ∃ T, d * (B * K) = B * K * T := fun δ d hd hδ hp => by
    obtain ⟨t, ht⟩ := mem_parabolic_GL2_iff.1 hp
    obtain ⟨T, hT⟩ := par_rat ht (mul_mem (mul_mem hγ ((he _ _).rat (one_mem _) hδ)) (inv_mem hγ))
    obtain ⟨a, b⟩ := (par_iff hL (he _ _)).1 ht
    rw [hT, ← incM_mul] at a
    rw [hT, hd, ← incM_mul, ← incM_mul] at b
    refine ⟨T * K, ?_⟩
    rw [Matrix.mul_assoc B, kK _ (by rw [← Matrix.mul_assoc, incM_inj a, aK]), ← Matrix.mul_assoc, ← incM_inj b, Matrix.mul_assoc]
  refine ⟨LinearMap.range (B * K).mulVecLin, fun h0 => hno ?_, ?_, fun m hm => ?_, fun δ hδ hp m hm => ?_⟩
  · have c0 : B * K = 0 := toLin'.injective (by rw [map_zero]; exact LinearMap.range_eq_bot.1 h0)
    have k0 : K = 0 := incM_inj (F := F) ((inj hL (by rw [← incM_mul, aK, incM_zero]) (by rw [← incM_mul, c0, incM_zero])).trans
      incM_zero.symm)
    obtain ⟨a, rfl⟩ : IsUnit A := (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (sub_eq_zero.1 k0).symm)
    obtain ⟨b, rfl⟩ : IsUnit B := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun h0 => by
      have := congrArg det iso
      rw [det_mul, det_mul, det_mul, det_mul, det_transpose, det_transpose, h0, zero_mul, zero_mul,
        show (a.1.map σ).det = σ a.1.det from (RingHom.map_det σ.toRingHom _).symm] at this
      have d : a.1.det ≠ 0 := GeneralLinearGroup.det_ne_zero a
      exact mul_ne_zero (mul_ne_zero d (det_ne hY)) ((map_ne_zero σ).2 d) this)
    have ud : (b * a⁻¹).1ᵀ * Y.J * (b * a⁻¹).1.map σ = Y.J := by
      calc _ = (a⁻¹).1ᵀ * (b.1ᵀ * Y.J * b.1.map σ) * (a⁻¹).1.map σ := by
            simp only [Units.val_mul, mm, transpose_mul, Matrix.mul_assoc]
        _ = (a * a⁻¹).1ᵀ * Y.J * (a * a⁻¹).1.map σ := by
            rw [← iso]; simp only [Units.val_mul, mm, transpose_mul, Matrix.mul_assoc]
        _ = Y.J := by simp
    let δ : UA σ Y.J := ⟨GeneralLinearGroup.map (inclR (F := F) (AF F)) (b * a⁻¹), by
      show (incM F (b * a⁻¹).1)ᵀ * incM F Y.J * (incM F (b * a⁻¹).1).map (cA σ) = incM F Y.J
      rw [incM_conj, show (incM F (b * a⁻¹).1)ᵀ = incM F (b * a⁻¹).1ᵀ from rfl, ← incM_mul, ← incM_mul, ud]⟩
    refine ⟨δ⁻¹, inv_mem ⟨_, rfl⟩, inv_mem_iff.1 (mem_parabolic_GL2_iff.2 ⟨GeneralLinearGroup.map (inclR (F := F) (AF F)) a, ?_⟩)⟩
    rw [_root_.mul_inv_rev, inv_inv]
    show mat2 (e (1, δ⁻¹)) * mat2 γ⁻¹ * dC n (AE F E) = dC n (AE F E) * incM F a.1
    rw [Matrix.mul_assoc, hL, he, fromBlocks_mul_fromRows, dC, diagCols, fromRows_mul,
      show mat δ⁻¹ = incM F ((b * a⁻¹)⁻¹).1 from rfl, ← incM_mul, ← Units.val_mul, show mat (1 : UA σ Y.J) = 1 from rfl]
    simp
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, form_mul, cC]; simp [form]
  · induction hm using Subgroup.closure_induction with
    | mem m hm =>
      obtain ⟨X, hX⟩ := Gen.cols hm bC
      have kk : incM F K * incM F K = incM F K := by rw [← incM_mul, kK _ aK]
      have a0 : incM F A * incM F K = 0 := by rw [← incM_mul, aK, incM_zero]
      have d1 : (1 + incM F K * X).det = 1 := det_one (Q := incM F K) (by rw [← Matrix.mul_assoc, kk]) (inj hL
        (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a0]; simp) (by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← incM_mul, ← sub_eq_of_eq_add' hX, Matrix.sub_mul, Matrix.mul_assoc,
            ← incM_mul, Gen.fix hm, sub_self]))
      obtain ⟨t, ht⟩ := (isUnit_iff_isUnit_det _).2 (d1 ▸ isUnit_one)
      refine ⟨t, (par_iff hL (he _ _)).2 ⟨?_, ?_⟩, Units.ext (ht ▸ d1 : t.1.det = 1), Units.ext (Gen.det hm cC)⟩
      · rw [ht, Matrix.mul_add, ← Matrix.mul_assoc, a0]; simp
      · rw [ht, Matrix.mul_add, ← Matrix.mul_assoc, ← incM_mul, hX, Matrix.mul_one]
    | one => exact ⟨1, (par_iff hL (he _ _)).2 ⟨Matrix.mul_one _, (Matrix.mul_one _).trans (Matrix.one_mul _).symm⟩, map_one _, map_one _⟩
    | mul m m' _ _ h h' =>
      obtain ⟨t, a, b, c⟩ := h
      obtain ⟨t', a', b', c'⟩ := h'
      refine ⟨t * t', ?_, by rw [map_mul, b, b', mul_one], by rw [Subgroup.coe_mul, map_mul, c, c', mul_one]⟩
      convert a.mul a' using 1
      rw [show ((1, m * m') : UA σ Y.J × UA σ Y.J) = (1, m) * (1, m') by simp, map_mul]; group
    | inv m _ h =>
      obtain ⟨t, a, b, c⟩ := h
      refine ⟨t⁻¹, ?_, by rw [map_inv, b, inv_one], by rw [Subgroup.coe_inv, map_inv, c, inv_one]⟩
      convert a.inv using 1
      rw [show ((1, m⁻¹) : UA σ Y.J × UA σ Y.J) = (1, m)⁻¹ by simp, map_inv]; group
  · obtain ⟨d, hd⟩ := id hδ
    have h1 : mat δ = incM F d.1 := (congrArg Units.val hd).symm
    have h2 : mat δ⁻¹ = incM F (d⁻¹).1 := (congrArg Units.val ((map_inv _ d).trans (congrArg _ hd))).symm
    obtain ⟨T, hT⟩ := norm δ _ h1 hδ hp
    obtain ⟨T', hT'⟩ := norm δ⁻¹ _ h2 (inv_mem hδ) (by
      convert inv_mem hp using 1
      rw [show ((1, δ⁻¹) : UA σ Y.J × UA σ Y.J) = (1, δ)⁻¹ by simp, map_inv]; group)
    exact (Subgroup.closure_le ((unipU σ Y _).comap (MulAut.conj δ).toMonoidHom)).2
      (fun m hm => Subgroup.subset_closure (Gen.conj hm h1 h2 hT hT')) hm
