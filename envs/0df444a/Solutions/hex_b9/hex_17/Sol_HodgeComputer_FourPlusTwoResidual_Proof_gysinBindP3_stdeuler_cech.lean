-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_stdeuler_cech
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:52:13.205159+00:00
-- url     : https://prove2.me/submissions/f15535a0-5729-4821-96b4-5669441fb11b

import Definitions.hex_45.hex_0a.Def_HodgeComputerFPT_GysinBindP3_StdEulerCech
import Definitions.hex_cd.hex_a3.Def_HodgeComputerFPT_GysinBindP3_Matrix
import Theorems.hex_a0.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_mat_alg
import Theorems.hex_07.hex_61.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_pre_public
import Theorems.hex_3b.hex_2b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_stdeuler_aux

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma permDetR_eq_zero_of_not_injective.{u} {R : Type u} [CommRing R] {α : Fin 4 → Fin 4}
    (hα : ¬ Function.Injective α) : permDetR R α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_eq_zero_of_not_injective hα
private lemma laplace_col0_comb_eq_zero.{u} {R : Type u} [CommRing R]
    (g : Fin 5 → R) (Q : Fin 5 → Fin 4 → R) (c : Fin 4 → R)
    (hcomb : ∀ r : Fin 5, g r = ∑ k : Fin 4, Q r k * c k) :
    ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.laplace_col0_comb_eq_zero g Q c hcomb

private lemma cechDiff_33_smul_eq_zero {X : Scheme.{0}} {sX : X ⟶ SpecK}
    (V : Fin 4 → X.Opens) (c : cechObj sX V 3 3) (α : Fin 5 → Fin 4)
    (k0 : Fin 4) (hk0 : opensInter V α ≤ V k0) (ω : deRhamSec sX (V k0) 3)
    (s : Fin 5 → Sec sX (opensInter V α))
    (hface : ∀ i : Fin 5, deRhamSecRes sX (opensInter_le_face V α i) 3 (c (α ∘ i.succAbove)) =
      s i • deRhamSecRes sX hk0 3 ω)
    (hsum : ∑ i : Fin 5, (-1 : Sec sX (opensInter V α)) ^ i.1 * s i = 0) :
    cechDiff sX V 3 3 c α = 0 := by
  change ∑ i : Fin 5, (-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (opensInter_le_face V α i) 3 (c (α ∘ i.succAbove)) = 0
  have h1 : (∑ i : Fin 5, (-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (opensInter_le_face V α i) 3 (c (α ∘ i.succAbove))) =
      (∑ i : Fin 5, (-1 : Sec sX (opensInter V α)) ^ i.1 * s i) • deRhamSecRes sX hk0 3 ω := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hface i, ← Int.cast_smul_eq_zsmul (Sec sX (opensInter V α)), smul_smul,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [h1, hsum, zero_smul]

private lemma deRhamSecRes_smul_comp_trans {X : Scheme.{0}} {sX : X ⟶ SpecK}
    {U V W : X.Opens} (hUV : W ≤ V) (hVW : V ≤ U) (p : ℕ)
    {c : deRhamSec sX V p} {a : Sec sX V} {b : Sec sX W}
    {ω : deRhamSec sX U p} {target : deRhamSec sX W p}
    (hc : c = a • deRhamSecRes sX hVW p ω)
    (hab : secRes sX hUV a = b)
    (ht : b • deRhamSecRes sX (hUV.trans hVW) p ω = target) :
    deRhamSecRes sX hUV p c = target := by
  rw [hc]
  change deRhamMap (secRes sX hUV) p (a • deRhamSecRes sX hVW p ω) = target
  rw [deRhamMap_smul, hab]
  have hcomp : deRhamMap (secRes sX hUV) p (deRhamSecRes sX hVW p ω) =
      deRhamSecRes sX (hUV.trans hVW) p ω :=
    LinearMap.congr_fun (deRhamSecRes_comp sX hUV hVW p) ω
  rw [hcomp]
  exact ht

private lemma permDetR_laplace_zero {R : Type*} [CommRing R] (α : Fin 5 → Fin 4) :
    ∑ i : Fin 5, (-1 : R) ^ i.1 * permDetR R (α ∘ i.succAbove) = 0 := by
  have hlap := laplace_col0_comb_eq_zero (R := R)
    (fun _ : Fin 5 => (1 : R))
    (fun m c => if α m = c then (1 : R) else 0)
    (fun _ : Fin 4 => (1 : R))
    (fun m => by
      refine ((Finset.sum_congr rfl fun c _ => mul_one _).trans
        ((Finset.sum_ite_eq Finset.univ (α m) fun _ => (1 : R)).trans
          (if_pos (Finset.mem_univ _)))).symm)
  simpa only [mul_one, permDetR, Function.comp_apply] using hlap

private lemma isUnit_p3Coord_on_inter {k0 ℓ : Fin 4} {W : P3_K.Opens}
    (hk0 : W ≤ p3Open k0) (hℓ : W ≤ p3Open ℓ) :
    IsUnit (secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public.isUnit_p3Coord_on_inter hk0 hℓ
private lemma stdEulerScalar_eq_of_isUnit (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W : P3_K.Opens}
    (hW : W ≤ p3Open k) (α : Fin 4 → Fin 4)
    (hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) :
    stdEulerScalar N e k hW α =
      (permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_stdeuler_aux.stdEulerScalar_eq_of_isUnit N e k hW α hu
private lemma stdEulerScalar_res (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W V : P3_K.Opens}
    (hW : W ≤ p3Open k) (hVW : V ≤ W) (α : Fin 4 → Fin 4)
    (hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) :
    secRes sP3 hVW (stdEulerScalar N e k hW α) = stdEulerScalar N e k (hVW.trans hW) α :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_stdeuler_aux.stdEulerScalar_res N e k hW hVW α hu
private lemma stdEulerForm_chart_change {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) (k ℓ : Fin 4) {W : P3_K.Opens}
    (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ) (α : Fin 4 → Fin 4) :
    stdEulerScalar N e ℓ hℓ α • deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      stdEulerScalar N e k hk α • deRhamSecRes sP3 hk 3 (omegaP3_P3 k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_stdeuler_aux.stdEulerForm_chart_change hN e he k ℓ hk hℓ α

private lemma stdEulerCocycle_apply_33 (N : ℕ) (e : Fin 4 →₀ ℕ) (α : Fin 4 → Fin 4) :
    stdEulerCocycle N e 3 3 ⟨rfl⟩ α =
      stdEulerScalar N e (α 0) (opensInter_le p3StdCover.open_ α 0) α •
        deRhamSecRes sP3 (opensInter_le p3StdCover.open_ α 0) 3 (omegaP3_P3 (α 0)) :=
  congrFun (dif_pos (⟨rfl, rfl⟩ : 3 = 3 ∧ 3 = 3)) α

theorem stdEulerCocycle_cech_34 {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) (α : Fin 5 → Fin 4) :
    cechDiff sP3 p3StdCover.open_ 3 3 (stdEulerCocycle N e 3 3 ⟨rfl⟩) α = 0 := by
  let k0 := α 0
  let W := opensInter p3StdCover.open_ α
  have hk0 : W ≤ p3Open k0 := opensInter_le p3StdCover.open_ α 0
  refine cechDiff_33_smul_eq_zero p3StdCover.open_ (stdEulerCocycle N e 3 3 ⟨rfl⟩) α k0 hk0
    (omegaP3_P3 k0) (fun i => stdEulerScalar N e k0 hk0 (α ∘ i.succAbove)) ?_ ?_
  · intro i
    let ki := α (i.succAbove 0)
    let Wi := opensInter p3StdCover.open_ (α ∘ i.succAbove)
    have hWi : Wi ≤ p3Open ki := opensInter_le p3StdCover.open_ (α ∘ i.succAbove) 0
    have hki : W ≤ p3Open ki := (opensInter_le_face p3StdCover.open_ α i).trans hWi
    have hui : ∀ r : Fin 4, IsUnit (secRes sP3 hWi (p3ChartSecEquiv ki (p3CoordAlg ki (α (i.succAbove r)))) ^ N) :=
      fun r => (isUnit_p3Coord_on_inter hWi (opensInter_le p3StdCover.open_ (α ∘ i.succAbove) r)).pow N
    exact deRhamSecRes_smul_comp_trans (opensInter_le_face p3StdCover.open_ α i) hWi 3
      (stdEulerCocycle_apply_33 N e (α ∘ i.succAbove))
      (stdEulerScalar_res N e ki hWi (opensInter_le_face p3StdCover.open_ α i) (α ∘ i.succAbove) hui)
      (stdEulerForm_chart_change hN e he k0 ki hk0 hki (α ∘ i.succAbove))
  · by_cases hsurj : Function.Surjective α
    · have huAll : ∀ j : Fin 4, IsUnit (secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 j)) ^ N) := by
        intro j
        obtain ⟨m, hm⟩ := hsurj j
        have h1 := isUnit_p3Coord_on_inter hk0 (opensInter_le p3StdCover.open_ α m)
        rw [hm] at h1
        exact h1.pow N
      have hterm : ∀ i : Fin 5,
          stdEulerScalar N e k0 hk0 (α ∘ i.succAbove) =
            permDetR (Sec sP3 W) (α ∘ i.succAbove) *
              ((∏ j : Fin 4, secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 j)) ^ e j) *
                ∏ j : Fin 4, (huAll j).unit⁻¹.1) := by
        intro i
        rw [stdEulerScalar_eq_of_isUnit N e k0 hk0 (α ∘ i.succAbove) (fun r => huAll (α (i.succAbove r)))]
        by_cases hinj : Function.Injective (α ∘ i.succAbove)
        · let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (α ∘ i.succAbove)
            (Finite.injective_iff_bijective.mp hinj)
          have hprod : (∏ r : Fin 4, (huAll (α (i.succAbove r))).unit⁻¹.1) =
              ∏ j : Fin 4, (huAll j).unit⁻¹.1 :=
            Equiv.prod_comp σ (fun j => (huAll j).unit⁻¹.1)
          rw [hprod, mul_assoc]
        · rw [permDetR_eq_zero_of_not_injective hinj, zero_mul, zero_mul, zero_mul]
      simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
      rw [permDetR_laplace_zero (R := Sec sP3 W) α, zero_mul, zero_mul]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hnotinj : ¬ Function.Injective (α ∘ i.succAbove) := fun hinj => by
        have hbij := Finite.injective_iff_bijective.mp hinj
        exact hsurj fun j => let ⟨r, hr⟩ := hbij.2 j; ⟨i.succAbove r, hr⟩
      have h0 : stdEulerScalar N e k0 hk0 (α ∘ i.succAbove) = 0 := by
        unfold stdEulerScalar
        split_ifs
        · rw [permDetR_eq_zero_of_not_injective hnotinj, zero_mul, zero_mul]
        · rfl
      rw [h0, mul_zero]

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3StdEulerCechBundle where
  stdEulerCocycle_cech_34 := FptGysinBindP3.stdEulerCocycle_cech_34
