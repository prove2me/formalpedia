-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_proof_3cbc50ab574c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:06:53.991528+00:00
-- url     : https://prove2.me/submissions/e123663a-e551-4cad-a330-8f2b3ca0c1ba

import Mathlib
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
import Theorems.hex_0a.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_zero_ae4855c6bdca
import Theorems.hex_c8.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_sub_9ecd04a12915
import Theorems.hex_ed.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_sum_9d9ecfb4d414
import Theorems.hex_53.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_mul_159687e8fd32
import Theorems.hex_dd.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_prod_cd59385a6e80
import Theorems.hex_9a.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_pow_86c21a7d20a0
import Theorems.hex_07.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_C_mul_f2f78bee920c
import Theorems.hex_a3.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_X__0a4211aacc92
import Theorems.hex_40.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_bind__078624ca5999
import Theorems.hex_e8.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_mul_6865d7e3338e
import Theorems.hex_db.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_prod_12bd8768cbe4
import Theorems.hex_91.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_smul_2a2b173e09f0
import Theorems.hex_50.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_congr_block_8ecb4fdbf909
import Theorems.hex_ac.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_eval_map_int_69a681756d31
import Theorems.hex_9e.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_mCoordIdeal_iff_3516757ce070
import Theorems.hex_1f.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_coneMap_of_isMultiHomog_b086c80ed1c0
import Theorems.hex_30.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_coordIdeal_iff_91c59b5516d7
import Theorems.hex_01.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_linear_46e7bab31e1b
import Theorems.hex_40.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_sum_mul_sum_cb50ea55f4a2
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_ea.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_zero_48fd3347fd23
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
noncomputable section
set_option maxHeartbeats 1000000
open BlockImageInverse
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BlockImageInverse
theorem _root_.solution : BlockImageInverse.Statement := by
  intro D K _ _ ι _ Ω _ _ y k₀ r M N x J hA hB hI _ hJ hJy
  classical

  have hrel : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := by
    intro k
    obtain ⟨i, hi⟩ := hA.2.1.2.2 k
    refine ⟨i, fun h0 => hi ?_⟩
    rw [mem_mCoordIdeal_iff y (isMultiHomog_X' _), aeval_X]
    exact h0
  choose c hc using hrel

  have hrat : ∀ k i, ∃ (n : ℕ) (g' h' : MRing ι), IsMultiHomog g' (blockDeg k₀ n) ∧
      IsMultiHomog h' (blockDeg k₀ n) ∧ aeval y h' ≠ 0 ∧
      aeval y (X ⟨k, i⟩ : MRing ι) * aeval y h' = aeval y g' * aeval y (X ⟨k, c k⟩ : MRing ι) :=
    fun k i => hB (blockDeg k 1) (X ⟨k, i⟩) (X ⟨k, c k⟩) (isMultiHomog_X' _) (isMultiHomog_X' _)
      (by rw [aeval_X]; exact hc k)
  choose nn gg hh hgg hhh hhy hgh using hrat
  simp only [aeval_X] at hgh

  obtain ⟨g, a, hgJ, hga, hgy⟩ : ∃ (g : MRing ι) (a : K → ℕ), g ∈ J ∧ IsMultiHomog g a ∧ aeval y g ≠ 0 := by
    obtain ⟨S, hS, rfl⟩ := hJ
    by_contra hno
    push Not at hno
    apply hJy
    rw [Ideal.span_le]
    intro f hf
    obtain ⟨a, ha⟩ := hS f hf
    exact (mem_mCoordIdeal_iff y ha).mpr (hno f a (Ideal.subset_span hf) ha)

  obtain ⟨ma, hma⟩ : ∃ ma : MRing ι, ma = ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ a k := ⟨_, rfl⟩
  have hmaH : IsMultiHomog ma a := by
    have := isMultiHomog_prod Finset.univ (f := fun k => (X ⟨k, c k⟩ : MRing ι) ^ a k)
      (a := fun k => a k • blockDeg k 1) (fun k _ => isMultiHomog_pow (isMultiHomog_X' _) _)
    rw [hma]
    convert this using 1
    funext k'
    simp [blockDeg, Finset.sum_apply]
  have hmaz : ∀ {S : Type} [CommRing S] [Algebra ℤ S] (v : (Σ k, ι k) → S),
      aeval v ma = ∏ k, v ⟨k, c k⟩ ^ a k := by
    intro S _ _ v
    simp [hma, map_prod]
  have hmay : aeval y ma ≠ 0 := by
    rw [hmaz]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
  obtain ⟨n₀, g₀, h₀, hg₀, hh₀, hh₀y, hgh₀⟩ := hB a g ma hga hmaH hmay
  have hg₀y : aeval y g₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hgh₀
    exact mul_ne_zero hgy hh₀y hgh₀

  obtain ⟨Bf, hBf⟩ : ∃ Bf : MRing ι, Bf = g₀ * X ⟨k₀, c k₀⟩ * ∏ k, (gg k (c k) * ∏ i, hh k i) := ⟨_, rfl⟩
  have hBH : IsMultiHomog Bf (blockDeg k₀ (n₀ + 1 + ∑ k, (nn k (c k) + ∑ i, nn k i))) := by
    rw [hBf]
    refine isMultiHomog_blockDeg_mul (isMultiHomog_blockDeg_mul hg₀ (isMultiHomog_X' _))
      (isMultiHomog_blockDeg_prod _ fun k _ => isMultiHomog_blockDeg_mul (hgg k (c k))
        (isMultiHomog_blockDeg_prod _ fun i _ => hhh k i))
  have hBfac : ∀ v : (Σ k, ι k) → ℂ, aeval v Bf ≠ 0 → aeval v g₀ ≠ 0 ∧ v ⟨k₀, c k₀⟩ ≠ 0 ∧
      (∀ k, aeval v (gg k (c k)) ≠ 0) ∧ ∀ k i, aeval v (hh k i) ≠ 0 := by
    intro v hv
    rw [hBf] at hv
    simp only [map_mul, map_prod, aeval_X, ne_eq, mul_eq_zero, not_or, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, not_exists] at hv
    exact ⟨hv.1.1, hv.1.2, fun k => (hv.2 k).1, fun k i => (hv.2 k).2 i⟩
  have hgg_c : ∀ k, aeval y (gg k (c k)) = aeval y (hh k (c k)) := fun k =>
    (mul_left_cancel₀ (hc k) ((hgh k (c k)).trans (mul_comm _ _))).symm
  have hBy : aeval y Bf ≠ 0 := by
    rw [hBf]
    simp only [map_mul, map_prod, aeval_X]
    refine mul_ne_zero (mul_ne_zero hg₀y (hc k₀)) (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
    rw [hgg_c k]
    exact mul_ne_zero (hhy k (c k)) (Finset.prod_ne_zero_iff.mpr fun i _ => hhy k i)

  obtain ⟨σ, hσ⟩ : ∃ σ : (Σ k, ι k) → MRing (GlobalTheory (Fin r)), σ = fun p =>
      if h : p.1 = k₀ then ∑ j, C (N (cast (congrArg ι h) p.2) j) * X j else 0 := ⟨_, rfl⟩
  have hσ0 : ∀ i, σ ⟨k₀, i⟩ = ∑ j, C (N i j) * X j := by
    intro i
    simp [hσ]
  have hXu : ∀ j : Ix (Fin r), IsMultiHomog (ι := GlobalTheory (Fin r)) (X j : MRing (GlobalTheory (Fin r))) (fun _ => 1) := by
    intro j
    convert isMultiHomog_X' (ι := GlobalTheory (Fin r)) j using 1
    funext u
    simp [blockDeg]
  have hσH : ∀ p : (Σ k, ι k), IsMultiHomog (ι := GlobalTheory (Fin r)) (σ p)
      ((fun k (_ : Unit) => if k = k₀ then 1 else 0) p.1) := by
    rintro ⟨k, i⟩
    by_cases hk : k = k₀
    · subst hk
      rw [hσ0]
      simp only [if_true]
      exact isMultiHomog_sum _ fun j _ => isMultiHomog_C_mul (hXu j) _
    · simp only [hσ, dif_neg hk, if_neg hk]
      exact isMultiHomog_zero _
  have hpull : ∀ {P : MRing ι} {n : ℕ}, IsMultiHomog P (blockDeg k₀ n) →
      IsMultiHomog (ι := GlobalTheory (Fin r)) (bind₁ σ P) (fun _ => n) := by
    intro P n hP
    have := isMultiHomog_bind₁ hP σ (fun k (_ : Unit) => if k = k₀ then 1 else 0) hσH
    convert this using 1
    funext u
    rw [Finset.sum_apply, Finset.sum_eq_single k₀]
    · simp [blockDeg]
    · intro b _ hb
      simp [blockDeg, hb]
    · simp
  have heval : ∀ {S : Type} [CommRing S] [Algebra ℤ S] {P : MRing ι} {n : ℕ}, IsMultiHomog P (blockDeg k₀ n) →
      ∀ (u : Ix (Fin r) → S) (v : (Σ k, ι k) → S), (∀ i, v ⟨k₀, i⟩ = ∑ j, (N i j : S) * u j) →
      aeval u (bind₁ σ P) = aeval v P := by
    intro S _ _ P n hP u v hv
    rw [aeval_bind₁]
    refine aeval_congr_block hP fun i => ?_
    rw [hσ0, hv i]
    simp [map_sum]

  set e := n₀ + 1 + ∑ k, (nn k (c k) + ∑ i, nn k i) with he
  obtain ⟨F, hF⟩ : ∃ F : MRing (GlobalTheory (Fin r)), F = bind₁ σ Bf := ⟨_, rfl⟩
  have hFH : IsMultiHomog (ι := GlobalTheory (Fin r)) F (fun _ => e) := hF ▸ hpull hBH
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ix (Fin r) → MRing ι, ρ = fun j => ∑ i, C (M j i) * X ⟨k₀, i⟩ := ⟨_, rfl⟩
  have hρH : ∀ j, IsMultiHomog (ρ j) ((fun (_ : Unit) => blockDeg k₀ 1) j.1) := by
    intro j
    rw [hρ]
    exact isMultiHomog_sum _ fun i _ => isMultiHomog_C_mul (isMultiHomog_X' _) _
  have hGH := isMultiHomog_bind₁ hFH ρ (fun _ => blockDeg k₀ 1) hρH
  have hGz : ∀ z : (Σ k, ι k) → ℂ, aeval z (bind₁ ρ F) = aeval (blockMapC k₀ M z) F := by
    intro z
    rw [aeval_bind₁]
    refine congrArg (fun φ => aeval φ F) (funext fun j => ?_)
    simp [hρ, blockMapC, map_sum]
  have hFx : aeval x F = aeval y Bf := hF ▸ heval hBH x y fun i => hI.2 i
  have hGy : aeval y (bind₁ ρ F) = aeval x F := by
    rw [aeval_bind₁]
    refine congrArg (fun φ => aeval φ F) (funext fun j => ?_)
    simp [hρ, hI.1 j, map_sum]

  obtain ⟨Q, hQ⟩ : ∃ Q : ∀ k, ι k → MRing ι, Q = fun k i => gg k i * ∏ i' ∈ Finset.univ.erase i, hh k i' :=
    ⟨_, rfl⟩
  have hQH : ∀ k i, IsMultiHomog (Q k i) (blockDeg k₀ (∑ i', nn k i')) := by
    intro k i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hQ]
    exact isMultiHomog_blockDeg_mul (hgg k i) (isMultiHomog_blockDeg_prod _ fun i' _ => hhh k i')
  have hQv : ∀ {S : Type} [CommRing S] [Algebra ℤ S] (v : (Σ k, ι k) → S) k i,
      aeval v (Q k i) = aeval v (gg k i) * ∏ i' ∈ Finset.univ.erase i, aeval v (hh k i') := by
    intro S _ _ v k i
    simp [hQ, map_prod]
  obtain ⟨Dg, hDg⟩ : ∃ Dg : K → ℕ, Dg = fun k => if k = k₀ then 1 else ∑ i', nn k i' := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : (Σ k, ι k) → MRing (GlobalTheory (Fin r)),
      τ = fun p => if p.1 = k₀ then σ p else bind₁ σ (Q p.1 p.2) := ⟨_, rfl⟩
  have hτH : ∀ p : (Σ k, ι k), IsMultiHomog (ι := GlobalTheory (Fin r)) (τ p) (fun _ => Dg p.1) := by
    rintro ⟨k, i⟩
    by_cases hk : k = k₀
    · subst hk
      simp only [hτ, hDg, if_true]
      simpa using hσH ⟨k, i⟩
    · simp only [hτ, hDg, if_neg hk]
      exact hpull (hQH k i)
  obtain ⟨lam, hlam⟩ : ∃ lam : K → Ω,
      lam = fun k => if k = k₀ then 1 else (∏ i, aeval y (hh k i)) / y ⟨k, c k⟩ := ⟨_, rfl⟩
  have hτx : ∀ p : (Σ k, ι k), aeval x (τ p) = lam p.1 * y p := by
    rintro ⟨k, i⟩
    by_cases hk : k = k₀
    · subst hk
      simp only [hτ, hlam, if_true, one_mul, hσ0]
      rw [show aeval x (∑ j, C (N i j) * X j : MRing (GlobalTheory (Fin r))) = ∑ j, (N i j : Ω) * x j from
        aeval_linear _ _ _]
      exact (hI.2 i).symm
    · simp only [hτ, hlam, if_neg hk]
      rw [heval (hQH k i) x y (fun i => hI.2 i), hQv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        div_mul_eq_mul_div, eq_div_iff (hc k)]
      linear_combination (-(∏ i' ∈ Finset.univ.erase i, aeval y (hh k i'))) * hgh k i

  have key : ∀ (ψ : MvPolynomial K Ω →+* Polynomial Ω) (f : MRing ι),
      ψ (mConeMap y f) = aeval (fun p => ψ (C (y p) * X p.1)) f := by
    intro ψ f
    rw [mConeMap, aeval_def, aeval_def, eval₂_comp_left,
      show ψ.comp (algebraMap ℤ (MvPolynomial K Ω)) = algebraMap ℤ (Polynomial Ω) from RingHom.ext_int _ _]
    rfl
  have hZ1 : ∀ f ∈ mCoordIdeal y, bind₁ τ f ∈ coordIdeal ℤ x := by
    intro f hf
    have hf0 : mConeMap y f = 0 := RingHom.mem_ker.mp hf
    rw [coordIdeal, RingHom.mem_ker]
    change aeval (fun i => Polynomial.C (x i) * Polynomial.X) (bind₁ τ f) = 0
    rw [aeval_bind₁]
    let ψ : MvPolynomial K Ω →+* Polynomial Ω :=
      (aeval (fun k => Polynomial.C (lam k) * Polynomial.X ^ Dg k) : MvPolynomial K Ω →ₐ[Ω] Polynomial Ω).toRingHom
    have hc' : (fun p => aeval (fun i => Polynomial.C (x i) * Polynomial.X) (τ p)) =
        fun p : (Σ k, ι k) => ψ (C (y p) * X p.1) := by
      funext p
      rw [coneMap_of_isMultiHomog x (hτH p), hτx p]
      simp [ψ, Polynomial.C_mul]
      ring
    rw [hc', ← key ψ f, hf0, map_zero]

  have hvan : ∀ z ∈ mcPts (mCoordIdeal y), ∀ f ∈ mCoordIdeal y, aeval z f = 0 :=
    fun z hz f hf => by rw [← eval_map_int]; exact hz.2 f hf
  have hRz : ∀ z ∈ mcPts (mCoordIdeal y), ∀ k i,
      z ⟨k, i⟩ * aeval z (hh k i) = aeval z (gg k i) * z ⟨k, c k⟩ := by
    intro z hz k i
    have h1 := isMultiHomog_mul (isMultiHomog_X' ⟨k, i⟩) (hhh k i)
    have h2 := isMultiHomog_mul (hgg k i) (isMultiHomog_X' ⟨k, c k⟩)
    rw [add_comm] at h2
    have hmem : (X ⟨k, i⟩ * hh k i - gg k i * X ⟨k, c k⟩ : MRing ι) ∈ mCoordIdeal y :=
      (mem_mCoordIdeal_iff y (isMultiHomog_sub h1 h2)).mpr (by
        simp only [map_sub, map_mul, aeval_X]
        rw [hgh k i, sub_self])
    have := hvan z hz _ hmem
    simpa [sub_eq_zero] using this
  have hSz : ∀ z ∈ mcPts (mCoordIdeal y), aeval z g * aeval z h₀ = aeval z g₀ * aeval z ma := by
    intro z hz
    have h1 := isMultiHomog_mul hga hh₀
    have h2 := isMultiHomog_mul hg₀ hmaH
    rw [add_comm] at h2
    have hmem : (g * h₀ - g₀ * ma : MRing ι) ∈ mCoordIdeal y :=
      (mem_mCoordIdeal_iff y (isMultiHomog_sub h1 h2)).mpr (by
        simp only [map_sub, map_mul]
        rw [hgh₀, sub_self])
    have := hvan z hz _ hmem
    simpa [sub_eq_zero] using this
  have hLz : ∀ z ∈ mcPts (mCoordIdeal y), ∀ i, z ⟨k₀, i⟩ = ∑ j, (N i j : ℂ) * blockMapC k₀ M z j := by
    intro z hz i
    have hL : IsMultiHomog (X ⟨k₀, i⟩ - ∑ l, C ((N * M) i l) * X ⟨k₀, l⟩ : MRing ι) (blockDeg k₀ 1) :=
      isMultiHomog_sub (isMultiHomog_X' _) (isMultiHomog_sum _ fun l _ => isMultiHomog_C_mul (isMultiHomog_X' _) _)
    have hyNM : y ⟨k₀, i⟩ = ∑ l, ((N * M) i l : Ω) * y ⟨k₀, l⟩ := by
      rw [← sum_mul_sum N M (fun l => y ⟨k₀, l⟩) i, hI.2 i]
      exact Finset.sum_congr rfl fun j _ => by rw [hI.1 j]
    have hmem := (mem_mCoordIdeal_iff y hL).mpr (by
      rw [map_sub, aeval_X, show aeval y (∑ l, C ((N * M) i l) * X ⟨k₀, l⟩ : MRing ι) =
        ∑ l, ((N * M) i l : Ω) * y ⟨k₀, l⟩ from aeval_linear _ _ _]
      exact sub_eq_zero.mpr hyNM)
    have := hvan z hz _ hmem
    rw [map_sub, aeval_X, show aeval z (∑ l, C ((N * M) i l) * X ⟨k₀, l⟩ : MRing ι) =
      ∑ l, ((N * M) i l : ℂ) * z ⟨k₀, l⟩ from aeval_linear _ _ _, sub_eq_zero] at this
    rw [this, ← sum_mul_sum N M (fun l => z ⟨k₀, l⟩) i]
    rfl
  have hFz : ∀ z ∈ mcPts (mCoordIdeal y), aeval (blockMapC k₀ M z) F = aeval z Bf :=
    fun z hz => hF ▸ heval hBH _ z (hLz z hz)
  have hcz : ∀ z ∈ mcPts (mCoordIdeal y), aeval z Bf ≠ 0 → ∀ k, z ⟨k, c k⟩ ≠ 0 := by
    intro z hz hBz k h0
    obtain ⟨i, hi⟩ := hz.1 k
    have := hRz z hz k i
    rw [h0, mul_zero] at this
    exact hi ((mul_eq_zero.mp this).resolve_right ((hBfac z hBz).2.2.2 k i))
  have hgz : ∀ z ∈ mcPts (mCoordIdeal y), aeval z Bf ≠ 0 → aeval z g ≠ 0 := by
    intro z hz hBz h0
    have := hSz z hz
    rw [h0, zero_mul, hmaz] at this
    exact mul_ne_zero (hBfac z hBz).1
      (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hcz z hz hBz k)) this.symm
  refine ⟨F, e, bind₁ ρ F, _, hFH, ?_, hGH, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_coordIdeal_iff x hFH, hFx]
    exact hBy
  · rw [mem_mCoordIdeal_iff y hGH, hGy, hFx]
    exact hBy
  · intro z
    rw [eval_map_int, eval_map_int, hGz]
  · intro u hu hFu
    rw [eval_map_int] at hFu
    have hu0 : ∀ f ∈ coordIdeal ℤ x, aeval u f = 0 := fun f hf => by
      rw [← eval_map_int]
      exact hu.2 f hf
    obtain ⟨z, hz⟩ : ∃ z : (Σ k, ι k) → ℂ, z = fun p => aeval u (τ p) := ⟨_, rfl⟩
    have hzk₀ : ∀ i, z ⟨k₀, i⟩ = ∑ j, (N i j : ℂ) * u j := by
      intro i
      simp [hz, hτ, hσ0, map_sum]
    have hzB : aeval z Bf = aeval u F := by
      rw [hF]
      exact (heval hBH u z hzk₀).symm
    have hfac := hBfac z (hzB ▸ hFu)
    have hzc : ∀ k, z ⟨k, c k⟩ ≠ 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk
        exact hfac.2.1
      · have : z ⟨k, c k⟩ = aeval u (bind₁ σ (Q k (c k))) := by
          rw [hz]
          simp only [hτ, if_neg hk]
        rw [this, heval (hQH k (c k)) u z hzk₀, hQv]
        exact mul_ne_zero (hfac.2.2.1 k) (Finset.prod_ne_zero_iff.mpr fun i _ => hfac.2.2.2 k i)
    have hzmem : z ∈ mcPts (mCoordIdeal y) := by
      refine ⟨fun k => ⟨c k, hzc k⟩, fun f hf => ?_⟩
      rw [eval_map_int]
      have := hu0 _ (hZ1 f hf)
      rwa [aeval_bind₁, ← hz] at this
    have hMN : blockMapC k₀ M z = u := by
      funext j
      have hLx : (X j - ∑ l, C ((M * N) j l) * X l : MRing (GlobalTheory (Fin r))) ∈ coordIdeal ℤ x := by
        refine (mem_coordIdeal_iff x (e := 1) (isMultiHomog_sub (hXu j) (isMultiHomog_sum _ fun l _ =>
          isMultiHomog_C_mul (hXu l) _))).mpr ?_
        rw [map_sub, aeval_X, show aeval x (∑ l, C ((M * N) j l) * X l : MRing (GlobalTheory (Fin r))) =
          ∑ l, ((M * N) j l : Ω) * x l from aeval_linear _ _ _, sub_eq_zero,
          ← sum_mul_sum M N x j, hI.1 j]
        exact Finset.sum_congr rfl fun i _ => by rw [hI.2 i]
      have := hu0 _ hLx
      rw [map_sub, aeval_X, show aeval u (∑ l, C ((M * N) j l) * X l : MRing (GlobalTheory (Fin r))) =
        ∑ l, ((M * N) j l : ℂ) * u l from aeval_linear _ _ _, sub_eq_zero,
        ← sum_mul_sum M N u j] at this
      rw [this]
      simp only [blockMapC, hzk₀]
    refine ⟨z, hzmem, fun hzJ => hgz z hzmem (hzB ▸ hFu) ?_, ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩⟩
    · rw [← eval_map_int]
      exact hzJ.2 g hgJ
    · rw [hMN]
      funext p
      simp
  · intro z hz hFz' hzJ
    rw [eval_map_int, hFz z hz] at hFz'
    exact hgz z hz hFz' (by rw [← eval_map_int]; exact hzJ.2 g hgJ)
  · intro z hz z' hz' hF0 hor
    rw [eval_map_int, hFz z hz] at hF0
    obtain ⟨cc, hcc, hczz⟩ := hor
    have ht : cc () ≠ 0 := hcc ()
    have hk₀ : ∀ i, z ⟨k₀, i⟩ = cc () * z' ⟨k₀, i⟩ := by
      intro i
      rw [hLz z hz i, hLz z' hz' i, hczz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨⟨⟩, j⟩ := j
      dsimp only
      ring
    have hscale : ∀ {P : MRing ι} {n : ℕ}, IsMultiHomog P (blockDeg k₀ n) →
        aeval z P = cc () ^ n * aeval z' P := by
      intro P n hP
      rw [aeval_congr_block hP (v := z) (w := fun p => (fun k => if k = k₀ then cc () else 1) p.1 * z' p)
        (by intro i; simp [hk₀]), aeval_smul hP (fun k => if k = k₀ then cc () else 1) z']
      congr 1
      rw [Finset.prod_eq_single k₀]
      · simp [blockDeg]
      · intro b _ hb
        simp [blockDeg, hb]
      · simp
    have hB' : aeval z' Bf ≠ 0 := by
      intro h0
      apply hF0
      rw [hscale hBH, h0, mul_zero]
    refine ⟨fun k => if k = k₀ then cc () else z ⟨k, c k⟩ / z' ⟨k, c k⟩, fun k => ?_, ?_⟩
    · show (if k = k₀ then cc () else z ⟨k, c k⟩ / z' ⟨k, c k⟩) ≠ 0
      split_ifs
      · exact ht
      · exact div_ne_zero (hcz z hz hF0 k) (hcz z' hz' hB' k)
    · funext p
      obtain ⟨k, i⟩ := p
      by_cases hk : k = k₀
      · subst hk
        simp [hk₀]
      · simp only [if_neg hk]
        have h1 := hRz z hz k i
        have h2 := hRz z' hz' k i
        rw [hscale (hhh k i), hscale (hgg k i)] at h1
        have hh' := (hBfac z' hB').2.2.2 k i
        have hc' := hcz z' hz' hB' k
        have h3 : (z ⟨k, i⟩ * z' ⟨k, c k⟩ - z ⟨k, c k⟩ * z' ⟨k, i⟩) * (cc () ^ nn k i * aeval z' (hh k i)) = 0 := by
          linear_combination z' ⟨k, c k⟩ * h1 - cc () ^ nn k i * z ⟨k, c k⟩ * h2
        have h4 := (mul_eq_zero.mp h3).resolve_right (mul_ne_zero (pow_ne_zero _ ht) hh')
        rw [div_mul_eq_mul_div, eq_div_iff hc']
        linear_combination h4
end BlockImageInverse
end GroundTheory.Heights₂.Heights.HilbertSamuel
