-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.jtR_conj_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:02:30.937637+00:00
-- url     : https://prove2.me/submissions/73d4f32e-4219-44fb-b34d-91f5bc3360c1

import Definitions.hex_52.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellP
import Definitions.hex_ec.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_TracePairSums_ShellConj
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Theorems.hex_92.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_OswLocFin_exists_nhds_invariant
import Theorems.hex_f1.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_OswLocFin_measurePreserving_of_addEquiv
import Theorems.hex_f8.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_nM_rowMix_le
import Theorems.hex_a4.hex_af.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_rowMix_add
import Theorems.hex_c4.hex_b4.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_rowMix_mul
import Theorems.hex_92.hex_2a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_rowMix_one
import Theorems.hex_8d.hex_fe.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_rowMix_one_add
import Theorems.hex_cc.hex_64.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_trPair_conj
import Theorems.hex_6a.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_ballM_subset
import Theorems.hex_73.hex_9b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_bound_nM
import Theorems.hex_23.hex_79.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_isUnit_det
import Theorems.hex_4f.hex_d8.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_mul
import Theorems.hex_ed.hex_cf.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_sig
import Theorems.hex_39.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isCompact_ballM
import Theorems.hex_19.hex_09.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isOpen_ballM
import Theorems.hex_56.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_add_eq_of_lt
import Theorems.hex_a3.hex_c3.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_eq_zero
import Theorems.hex_78.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_nonneg
import Theorems.hex_e4.hex_9b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
open PositivityTheory.SiegelWeilFormula.SwLocFin HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter
  Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem jtR_conj_inv' (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {M n : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (ψR : Fv F v → ℂ) (μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E))
    [μv.IsAddHaarMeasure] (Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ) (hΦ : IsSB Φv) :
    ∃ r > 0, ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x ≤ r → ∀ b b' : HermR (Fv F v) σ n,
      (b' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) = ((1 + x).map (sigR (Fv F v) σ))ᵀ * b * (1 + x) →
      jtR (Fv F v) σ J ψR μv Φv b' = jtR (Fv F v) σ J ψR μv Φv b := by
  classical
  obtain ⟨C1, hC1, hmul⟩ := exists_nM_mul v (E := E) n n M
  obtain ⟨Cs, hCs, hsig⟩ := exists_nM_sig v σ n n
  obtain ⟨U, hU, hinvU⟩ := PositivityTheory.SiegelWeilFormula.OswLocFin.exists_nhds_invariant hΦ
  obtain ⟨ρ, hρ, hball⟩ := exists_ballM_subset (v := v) (p := n) (q := M) hU
  obtain ⟨R0, hR0⟩ := exists_bound_nM (v := v) (p := n) (q := M) hΦ.2.isCompact
  obtain ⟨r0, hr0, hdet⟩ := exists_isUnit_det v (E := E) n
  set R : ℝ := max R0 1 with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K : ℝ := C1 * Cs + 1 with hKdef
  have hKpos : 0 < K := by positivity
  refine ⟨min r0 (min (1 / (2 * K)) (ρ / (K * R))), lt_min hr0 (lt_min (by positivity) (by positivity)), ?_⟩
  intro x hx b b' hb'
  have hx0 : nM v x ≤ r0 := hx.trans (min_le_left _ _)
  have hx1 : nM v x ≤ 1 / (2 * K) := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx2 : nM v x ≤ ρ / (K * R) := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  set x' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := x.map (sigR (Fv F v) σ) with hx'def
  set C : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := (1 + x).map (sigR (Fv F v) σ) with hCdef
  have hC : C = 1 + x' := by
    rw [hCdef, hx'def, Matrix.map_add _ (fun a b => map_add _ a b), Matrix.map_one _ (map_zero _) (map_one _)]
  have hnx' : nM v x' ≤ Cs * nM v x := hsig x
  have hsmall : C1 * nM v x' ≤ 1 / 2 := by
    have h1 : C1 * nM v x' ≤ C1 * Cs * nM v x := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnx' hC1
    have h2 : C1 * Cs * nM v x ≤ C1 * Cs * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hx1 (by positivity)
    have h3 : C1 * Cs * (1 / (2 * K)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hsmall2 : C1 * nM v x' * R ≤ ρ := by
    have h1 : C1 * nM v x' ≤ C1 * Cs * nM v x := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnx' hC1
    have h2 : C1 * Cs * nM v x ≤ C1 * Cs * (ρ / (K * R)) := mul_le_mul_of_nonneg_left hx2 (by positivity)
    have h3 : C1 * Cs * (ρ / (K * R)) * R ≤ ρ := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : C1 * Cs ≤ K := by rw [hKdef]; linarith
      nlinarith [mul_le_mul_of_nonneg_right this (le_of_lt (mul_pos hρ hRpos))]
    calc C1 * nM v x' * R ≤ C1 * Cs * (ρ / (K * R)) * R :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hRpos.le
      _ ≤ ρ := h3

  have hnorm : ∀ Y : Fin n → Fin M → Fv F v ⊗[F] E, nM v (rowMix C Y) = nM v Y := by
    intro Y
    rw [hC, rowMix_one_add]
    by_cases hY : Y = 0
    · subst hY
      have : rowMix x' (0 : Fin n → Fin M → Fv F v ⊗[F] E) = 0 := by funext c i; simp [rowMix]
      rw [this, add_zero]
    · have hpos : 0 < nM v Y := lt_of_le_of_ne (nM_nonneg Y) (fun h => hY (nM_eq_zero.1 h.symm))
      refine nM_add_eq_of_lt ?_
      calc nM v (rowMix x' Y) ≤ C1 * nM v x' * nM v Y := nM_rowMix_le v C1 hmul x' Y
        _ ≤ 1 / 2 * nM v Y := mul_le_mul_of_nonneg_right hsmall hpos.le
        _ < nM v Y := by linarith

  have hΦC : ∀ Y, Φv (rowMix C Y) = Φv Y := by
    intro Y
    by_cases hY : nM v Y ≤ R
    · rw [hC, rowMix_one_add]
      refine hinvU Y _ (hball ?_)
      show nM v (rowMix x' Y) ≤ ρ
      calc nM v (rowMix x' Y) ≤ C1 * nM v x' * nM v Y := nM_rowMix_le v C1 hmul x' Y
        _ ≤ C1 * nM v x' * R := mul_le_mul_of_nonneg_left hY (mul_nonneg hC1 (nM_nonneg _))
        _ ≤ ρ := hsmall2
    · have h1 : Y ∉ tsupport Φv := fun h => hY ((hR0 Y h).trans (le_max_left _ _))
      have h2 : rowMix C Y ∉ tsupport Φv := fun h => hY ((hnorm Y) ▸ ((hR0 _ h).trans (le_max_left _ _)))
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]

  have hCu : IsUnit C.det := by
    have := hdet x hx0
    rw [hCdef, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact this.map _
  let e : (Fin n → Fin M → Fv F v ⊗[F] E) ≃+ (Fin n → Fin M → Fv F v ⊗[F] E) :=
    { toFun := rowMix C
      invFun := rowMix C⁻¹
      left_inv := fun Y => by rw [rowMix_mul, Matrix.nonsing_inv_mul C hCu, rowMix_one]
      right_inv := fun Y => by rw [rowMix_mul, Matrix.mul_nonsing_inv C hCu, rowMix_one]
      map_add' := rowMix_add C }
  have hcont : ∀ P : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), Continuous (rowMix (M := M) P) := by
    intro P
    refine continuous_pi fun c => continuous_pi fun i => continuous_finsetSum _ fun k _ => ?_
    exact continuous_const.mul ((continuous_apply i).comp (continuous_apply k))
  have hmp : MeasurePreserving e μv μv := by
    refine PositivityTheory.SiegelWeilFormula.OswLocFin.measurePreserving_of_addEquiv μv e (hcont C) (hcont C⁻¹)
      {Y | nM v Y ≤ 1} (isCompact_ballM 1) ?_ ?_
    · refine ⟨0, ?_⟩
      rw [(isOpen_ballM (v := v) (p := n) (q := M) one_pos).interior_eq]
      show nM v (0 : Fin n → Fin M → Fv F v ⊗[F] E) ≤ 1
      rw [nM_zero]; exact zero_le_one
    · ext Y
      show nM v (rowMix C Y) ≤ 1 ↔ nM v Y ≤ 1
      rw [hnorm]
  have hemb : MeasurableEmbedding e :=
    (Homeomorph.mk e.toEquiv (hcont C) (hcont C⁻¹)).measurableEmbedding
  unfold jtR
  rw [hb']
  have hint : ∀ Y, Φv Y * ψR (trPair (Fv F v) ((C)ᵀ * (b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) * (1 + x))
      (gramR (Fv F v) σ J Y)) =
      (fun Z => Φv Z * ψR (trPair (Fv F v) (b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (gramR (Fv F v) σ J Z))) (e Y) := by
    intro Y
    show _ = Φv (rowMix C Y) * _
    rw [hΦC, hCdef, trPair_conj (Fv F v) σ hcm J (1 + x) b Y]
    rfl
  simp_rw [hint]
  exact hmp.integral_comp hemb (fun Z => Φv Z * ψR (trPair (Fv F v) (b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (gramR (Fv F v) σ J Z)))
end PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {M n : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (ψR : Fv F v → ℂ) (μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E))
    [μv.IsAddHaarMeasure] (Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ) (hΦ : IsSB Φv) :
    ∃ r > 0, ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x ≤ r → ∀ b b' : HermR (Fv F v) σ n,
      (b' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) = ((1 + x).map (sigR (Fv F v) σ))ᵀ * b * (1 + x) →
      jtR (Fv F v) σ J ψR μv Φv b' = jtR (Fv F v) σ J ψR μv Φv b := by
  exact SwSplit.jtR_conj_inv' v σ hcm J ψR μv Φv hΦ
