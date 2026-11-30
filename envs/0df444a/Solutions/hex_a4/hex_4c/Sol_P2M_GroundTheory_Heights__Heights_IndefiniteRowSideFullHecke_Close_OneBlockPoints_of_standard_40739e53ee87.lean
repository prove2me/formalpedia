-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_of_standard_40739e53ee87
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:06:49.276475+00:00
-- url     : https://prove2.me/submissions/da6d70b3-0536-4599-b1e0-c2dbd206b5b2

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
import Theorems.hex_1f.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_mul_isIntegral_fin_0c6fc3184b5f
import Theorems.hex_74.hex_69.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_lattice_integral_439cf3b88f97
import Theorems.hex_cb.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_int_comb_oneBlockForms_85f229a384a6
import Theorems.hex_f9.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_latticeForm_single_b95cd1d722b9
import Theorems.hex_44.hex_23.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_eq_latticePoint_iff_13db18f299e8
import Theorems.hex_fb.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_intCast_mul_apply_fa3240012416
import Theorems.hex_eb.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_zsmul_sum_mul_7974e148c55e
import Theorems.hex_c6.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_comb_comb_6a27f6b4ccc4
import Theorems.hex_ce.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_latticeForm_sum_zsmul_5d159962edbd
import Theorems.hex_48.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_evalCone_eq_cf74c104fe90
import Theorems.hex_4d.hex_26.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_linear_relation_5292b741be00
import Theorems.hex_36.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_mem_conePoints_iff_a6c2c57083d0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
theorem _root_.solution (hB : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints.Statement) : Heights.OneBlockPoints.Statement := by
  intro K _ _ r N F φ hφ
  classical
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℤ (𝓞 K) = e + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℤ) (M := 𝓞 K)).ne'
  let om : Module.Basis (Fin (e + 1)) ℤ (𝓞 K) := (Module.finBasis ℤ (𝓞 K)).reindex (finCongr he)
  obtain ⟨hP1, ⟨Minv, hM, -⟩, hP3⟩ := hB K (e + 1) om r
  set ψ := oneBlockForms (r := r) om with hψ

  obtain ⟨D, hD, hDint⟩ := exists_nat_lattice_integral F.lattice F.fg
  have hC : ∀ p, ∃ c : Fin (N + 1) → ℤ, ∑ b, c b • φ b = (D : ℤ) • ψ p := by
    intro p
    have hmem : (D : ℤ) • ψ p ∈ Submodule.span ℤ (Set.range φ) := by
      rw [hφ.span_eq, Submodule.restrictScalars_mem]
      intro v hv
      obtain ⟨t, ht⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp
        (hDint v hv (oneBlockIndex e r p).2)
      refine ⟨om (oneBlockIndex e r p).1 * t, ?_⟩
      rw [map_mul, ht, smul_dotProduct, hψ]
      simp only [oneBlockForms, single_dotProduct, zsmul_eq_mul, Int.cast_natCast,
        ← RingOfIntegers.coe_eq_algebraMap]
      ring
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  choose Cm hCm using hC

  have hQ : ∀ b, ∃ E : ℕ, 0 < E ∧ ∃ q : Fin (oneBlockSize e r + 1) → ℤ,
      ∑ p, q p • ψ p = (E : ℤ) • φ b := by
    intro b
    obtain ⟨E, hE, hi⟩ := exists_nat_mul_isIntegral_fin (φ b)
    obtain ⟨q, hq⟩ := exists_int_comb_oneBlockForms om ((E : ℤ) • φ b) (fun j ↦ by simpa using hi j)
    exact ⟨E, hE, q, hq⟩
  choose E hE Q hQ using hQ
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'

  let zz : Cone (fun _ : Unit ↦ N) ℂ → Cone (oneBlockSizes e r) ℂ := fun z _ p ↦ ∑ b, Cm p b • z () b
  have hzzpt : ∀ τ w, zz (latticePoint φ τ w) = latticePoint ψ τ ((D : ℂ) • w) := by
    intro τ w
    funext u p
    simp only [zz, latticePoint]
    rw [sum_zsmul_sum_mul, hCm p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [zsmul_eq_mul]
    ring

  have hrec : ∀ z ∈ Heights.conePoints (latticeIdeal φ) ℂ, ∀ b,
      ((D : ℤ) * E b) • z () b = ∑ p, Q b p • zz z () p := by
    intro z hz b
    have h := linear_relation hz (fun b' ↦ ((D : ℤ) * E b) * if b' = b then 1 else 0)
      (fun b' ↦ ∑ p, Q b p * Cm p b') (by
        rw [sum_comb_comb]
        simp_rw [hCm, smul_comm (Q b _) ((D : ℤ)), ← Finset.smul_sum, hQ b, smul_smul]
        simp [mul_smul])
    rw [sum_comb_comb] at h
    simpa [mul_smul, zz] using h
  have hzzmem : ∀ z ∈ Heights.conePoints (latticeIdeal φ) ℂ,
      zz z ∈ Heights.conePoints (Heights.oneBlockIdeal om) ℂ := by
    intro z hz
    refine ⟨fun u hu ↦ hz.1 () ?_, fun g hg ↦ ?_⟩
    · funext b
      have h := hrec z hz b
      have hu' : zz z () = 0 := hu
      simp only [hu', Pi.zero_apply, smul_zero, Finset.sum_const_zero] at h
      have hDE : ((D : ℤ) * E b) ≠ 0 := mul_ne_zero (by exact_mod_cast hD.ne') (by exact_mod_cast (hE b).ne')
      exact (smul_eq_zero.mp h).resolve_left hDE
    · let Θ : MvPolynomial (Coord (oneBlockSizes e r)) ℤ →+* MvPolynomial (Coord (fun _ : Unit ↦ N)) ℤ :=
        eval₂Hom (Int.castRingHom _) fun v ↦ ∑ b, Cm v.2 b • X ⟨(), b⟩
      let sc : MvPolynomial (Fin (r + 1)) K →+* MvPolynomial (Fin (r + 1)) K :=
        eval₂Hom C fun j ↦ C (D : K) * X j
      have hΘ : (latticeMap φ).comp Θ = sc.comp (Heights.oneBlockMap om) := by
        refine MvPolynomial.ringHom_ext (fun a ↦ by simp [Θ, sc]) fun v ↦ ?_
        simp only [RingHom.comp_apply, Θ, sc, coe_eval₂Hom, eval₂_X, map_sum, map_zsmul,
          Heights.oneBlockMap, eval₂_mul, eval₂_C]
        simp only [latticeMap, coe_eval₂Hom, eval₂_X]
        rw [latticeForm_sum_zsmul, hCm, hψ]
        simp only [oneBlockForms]
        rw [← Pi.single_smul', latticeForm_single, zsmul_eq_mul, Int.cast_natCast, C_mul]
        ring
      have hev : evalCone z (Θ g) = evalCone (zz z) g := by
        rw [evalCone_eq, evalCone_eq, ← RingHom.comp_apply]
        congr 1
        refine MvPolynomial.ringHom_ext (fun a ↦ by simp [Θ]) fun v ↦ ?_
        rw [RingHom.comp_apply]
        simp only [Θ, eval₂Hom_X', map_sum, map_zsmul]
        rfl
      rw [← hev]
      refine hz.2 _ ?_
      rw [latticeIdeal, RingHom.mem_ker, ← RingHom.comp_apply, hΘ, RingHom.comp_apply]
      rw [Heights.oneBlockIdeal, RingHom.mem_ker] at hg
      rw [hg, map_zero]
  refine ⟨fun z hz ↦ ?_, fun σ w hw ↦ ⟨fun u hu ↦ hw ?_, fun f hf ↦ ?_⟩, fun σ j₀ ↦ ?_⟩
  ·
    have hm := hzzmem z hz
    rw [mem_conePoints_iff] at hm
    obtain ⟨σ, ⟨w, hw, hzw⟩, huniq⟩ := hP1 _ hm
    rw [← eq_latticePoint_iff] at hzw
    refine ⟨σ, ⟨(D : ℂ)⁻¹ • w, smul_ne_zero (inv_ne_zero hD0) hw, ?_⟩,
      fun τ ⟨w', hw', hzw'⟩ ↦ huniq τ ⟨(D : ℂ) • w', smul_ne_zero hD0 hw', ?_⟩⟩
    · funext u b
      have h1 := hrec z hz b
      rw [hzw] at h1
      simp only [latticePoint] at h1 ⊢
      rw [sum_zsmul_sum_mul, hQ b] at h1
      have hS : ∑ j, σ ((((E b : ℕ) : ℤ) • φ b) j) * w j = (E b : ℂ) * ∑ j, σ (φ b j) * w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [zsmul_eq_mul]
        ring
      rw [hS, zsmul_eq_mul] at h1
      push_cast at h1
      have hE0 : (E b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hE b).ne'
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ (D : ℂ)⁻¹]
      rw [← Finset.mul_sum, eq_inv_mul_iff_mul_eq₀ hD0]
      apply mul_left_cancel₀ hE0
      linear_combination h1
    · rw [← eq_latticePoint_iff, hzw', hzzpt]
  ·
    have h0 : zz (latticePoint φ σ w) = 0 := by
      funext u' p
      have hu' : latticePoint φ σ w () = 0 := hu
      simp [zz, hu']
    have hform := (eq_latticePoint_iff om _ σ _).mp (hzzpt σ w)
    funext j
    have := hP3 Minv hM _ σ _ hform j
    rw [h0] at this
    simp only [coneToPairs, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Pi.smul_apply,
      smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left hD0
  ·
    have hval : ∀ f' : MvPolynomial (Coord (fun _ : Unit ↦ N)) ℤ,
        evalCone (latticePoint φ σ w) f' = eval w (map σ (latticeMap φ f')) := by
      intro f'
      have hh : (eval₂Hom (Int.castRingHom ℂ) fun v ↦ latticePoint φ σ w v.1 v.2) =
          ((eval w).comp (MvPolynomial.map σ)).comp (latticeMap φ) :=
        MvPolynomial.ringHom_ext (fun a ↦ by simp) fun v ↦ by
          simp [latticeMap, latticeForm, latticePoint]
      rw [evalCone_eq, hh]
      rfl
    rw [hval, latticeIdeal, RingHom.mem_ker] at *
    rw [hf, map_zero, map_zero]
  ·
    refine ⟨fun b ↦ (D : ℂ)⁻¹ * ∑ a, Minv σ a * (Cm ((oneBlockIndex e r).symm (a, j₀)) b : ℂ),
      fun τ j ↦ ?_⟩
    have hstep : ∀ a, ∑ b, (Cm ((oneBlockIndex e r).symm (a, j₀)) b : ℂ) * τ (φ b j) =
        (D : ℂ) * τ (ψ ((oneBlockIndex e r).symm (a, j₀)) j) := by
      intro a
      rw [sum_intCast_mul_apply, hCm]
      simp [zsmul_eq_mul]
    calc ∑ b, ((D : ℂ)⁻¹ * ∑ a, Minv σ a * (Cm ((oneBlockIndex e r).symm (a, j₀)) b : ℂ)) * τ (φ b j)
        = (D : ℂ)⁻¹ * ∑ a, Minv σ a *
            ∑ b, (Cm ((oneBlockIndex e r).symm (a, j₀)) b : ℂ) * τ (φ b j) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
      _ = ∑ a, Minv σ a * τ (ψ ((oneBlockIndex e r).symm (a, j₀)) j) := by
          simp_rw [hstep, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          field_simp
      _ = if τ = σ ∧ j = j₀ then 1 else 0 := by
          have hM' := congrFun (congrFun hM σ) τ
          simp only [Matrix.mul_apply, embMat, Matrix.of_apply, Matrix.one_apply] at hM'
          by_cases hj : j = j₀
          · subst hj
            simp only [hψ, oneBlockForms, Equiv.apply_symm_apply, Pi.single_eq_same]
            rw [hM']
            by_cases hστ : σ = τ
            · subst hστ; simp
            · simp [hστ, Ne.symm hστ]
          · simp [hψ, oneBlockForms, hj]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
