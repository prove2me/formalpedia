-- Prove2me | solution 1 for Formalism.ExponentWindows.descent_estimate_up_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:42:00.811708+00:00
-- url     : https://prove2.me/submissions/117d47f1-fdd5-4878-aba9-e4e7485f404d

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_59.hex_ee.Thm_P2M_Formalism_ExponentWindows_coprimeRat__prod_right_af274c2cf01c
import Theorems.hex_0d.hex_d8.Thm_P2M_Formalism_ExponentWindows_coprimeRat__pow_pow_128430f34803
import Theorems.hex_f7.hex_d2.Thm_Formalism_ExponentWindows_dvd_of_dvd_mul_coprimeRat
import Theorems.hex_cc.hex_32.Thm_Formalism_ExponentWindows_prod_dvd_of_coprimeRat
import Theorems.hex_85.hex_bc.Thm_Formalism_ExponentWindows_isSat_pow_of_unitDist
import Theorems.hex_42.hex_99.Thm_Formalism_ExponentWindows_linExt_proj
import Theorems.hex_e7.hex_32.Thm_Formalism_ExponentWindows_linExt_sub
import Theorems.hex_18.hex_82.Thm_Formalism_ExponentWindows_linExt_mem_of_mem_ext
import Theorems.hex_06.hex_54.Thm_Formalism_ExponentWindows_vecExt_mem_ext
import Theorems.hex_85.hex_d4.Thm_Formalism_ExponentWindows_exists_proj_of_saturated
import Theorems.hex_77.hex_96.Thm_Formalism_ExponentWindows_exists_const_decomp
import Theorems.hex_b8.hex_6d.Thm_Formalism_ExponentWindows_ne_zero_of_unitDist
import Theorems.hex_9f.hex_64.Thm_Formalism_ExponentWindows_coord_levelRel
import Theorems.hex_8e.hex_b4.Thm_Formalism_ExponentWindows_dvd_of_levelRel
import Theorems.hex_47.hex_2f.Thm_Formalism_ExponentWindows_linExt_levelRel
import Theorems.hex_48.hex_2e.Thm_Formalism_ExponentWindows_linExt_eq_zero_of_mem_ext
import Theorems.hex_80.hex_1f.Thm_Formalism_ExponentWindows_key_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
set_option maxHeartbeats 4000000
namespace Formalism.ExponentWindows
theorem _root_.solution : MUD := by
  intro O _ _ _ ϖ hϖ ℓ ell r p H b kind V hℓ hPS hsat hub s₀ s₁ h01 h1ell hk1 hk0 hthin c α β
    hαβ hnot y
  have h0ell : s₀ < ell := lt_trans h01 h1ell
  have hs01 : s₀ ≠ s₁ := Nat.ne_of_lt h01
  have hUD := hPS.1
  have hCop := hPS.2
  have hb1 : b s₁ ≤ H s₁ := hub s₁ h1ell hk1
  have hSat : ∀ s < ell, ∀ k, IsSat ϖ (p s ^ k) := fun s hs k =>
    isSat_pow_of_unitDist ϖ hϖ _ (p s) (hUD s hs) k
  have hcopPow : ∀ s < ell, ∀ t < ell, s ≠ t → ∀ m n, CoprimeRat ϖ (p s ^ m) (p t ^ n) :=
    fun s hs t ht hst m n => coprimeRat₂_pow_pow ϖ _ _ (hCop s hs t ht hst) m n

  set Q1 := ∏ s ∈ (Finset.range ell).erase s₁, p s ^ H s with hQ1
  have hLam : abelian₂ p H ell = p s₁ ^ H s₁ * Q1 :=
    (Finset.mul_prod_erase _ _ (Finset.mem_range.2 h1ell)).symm
  have hLL : LamLess p H ell s₁ (b s₁) = p s₁ ^ (H s₁ - b s₁) * Q1 := rfl
  have hpow1 : p s₁ ^ H s₁ = p s₁ ^ (H s₁ - b s₁) * p s₁ ^ b s₁ := by
    rw [← pow_add, Nat.sub_add_cancel hb1]
  set P : ℕ → PowerSeries O := fun s => p s ^ (if s = s₁ then H s₁ - b s₁ else H s) with hP
  have hPne : ∀ s, s ≠ s₁ → P s = p s ^ H s := fun s hs => by simp [hP, hs]
  have hLLprod : LamLess p H ell s₁ (b s₁) = ∏ s ∈ Finset.range ell, P s := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 h1ell), hLL]
    congr 1
    · simp [hP]
    · exact Finset.prod_congr rfl fun s hs => (hPne s (Finset.ne_of_mem_erase hs)).symm
  set R₀ := ∏ s ∈ (Finset.range ell).erase s₀, P s with hR₀
  have hLL0 : LamLess p H ell s₁ (b s₁) = p s₀ ^ H s₀ * R₀ := by
    rw [hLLprod, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 h0ell), hPne s₀ hs01]
  have hcopR₀ : CoprimeRat ϖ (p s₀ ^ b s₀) R₀ := by
    apply coprimeRat₂_prod_right
    intro t ht
    have ht' := Finset.mem_range.1 (Finset.mem_of_mem_erase ht)
    exact hcopPow s₀ h0ell t ht' (Finset.ne_of_mem_erase ht).symm _ _
  have hcopQ1 : CoprimeRat ϖ (p s₁ ^ b s₁) Q1 := by
    apply coprimeRat₂_prod_right
    intro t ht
    have ht' := Finset.mem_range.1 (Finset.mem_of_mem_erase ht)
    exact hcopPow s₁ h1ell t ht' (Finset.ne_of_mem_erase ht).symm _ _
  have hLamE : abelian₂ p H ell = p s₀ ^ H s₀ * R₀ * p s₁ ^ b s₁ := by
    rw [← hLL0, hLam, hLL, hpow1]; ring
  have hdvdLam : ∀ s < ell, p s ^ H s ∣ abelian₂ p H ell := fun s hs =>
    Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hs)
  have hdvdLL : ∀ s < ell, s ≠ s₁ → ∃ X, LamLess p H ell s₁ (b s₁) = p s ^ H s * X := by
    intro s hs hne
    rw [hLLprod, ← hPne s hne]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hs)
  have hG : p s₀ ^ H s₀ ≠ 0 := pow_ne_zero _ (ne_zero_of_unitDist ϖ hϖ _ _ (hUD s₀ h0ell))
  constructor
  ·
    intro hII
    choose! dd kk hdk using hII

    have hdivY : ∀ s ∈ Finset.range ell, ∀ i, P s ∣ y i := by
      intro s hs i
      have hs' := Finset.mem_range.1 hs
      have h := hdk s hs'
      by_cases h1 : s = s₁
      · subst h1
        rw [hk1] at h
        obtain ⟨N, c', z, -, heq⟩ := h
        have hi := congrFun heq i
        rw [coord_levelRel] at hi
        have hPs : P s = p s ^ (H s - b s) := by simp [hP]
        rw [hPs]
        refine dvd_of_levelRel ϖ (p s ^ (H s - b s)) (abelian₂ p H ell) (y i) (dd s i) N (kk s) ?_
          (hSat _ hs' _) ⟨c' i + p s ^ b s * z i, ?_⟩
        · rw [hLam, hpow1]; exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
        · rw [hi]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hpow1]; ring
      · rw [hPne s h1]
        by_cases h0 : s = s₀
        · subst h0
          rw [hk0] at h
          obtain ⟨N, c', z, -, heq⟩ := h
          have hi := congrFun heq i
          rw [coord_levelRel] at hi
          refine dvd_of_levelRel ϖ (p s ^ H s) (abelian₂ p H ell) (y i) (dd s i) N (kk s)
            (hdvdLam s hs') (hSat _ hs' _) ⟨c' i + p s ^ b s * z i, ?_⟩
          rw [hi]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [pow_add]; ring
        · rw [hthin s hs' h0 h1] at h
          obtain ⟨N, z, heq⟩ := h
          have hi := congrFun heq i
          rw [coord_levelRel] at hi
          refine dvd_of_levelRel ϖ (p s ^ H s) (abelian₂ p H ell) (y i) (dd s i) N (kk s)
            (hdvdLam s hs') (hSat _ hs' _) ⟨z i, ?_⟩
          rw [hi]; simp only [Pi.smul_apply, smul_eq_mul]

    have hdivLL : ∀ i, LamLess p H ell s₁ (b s₁) ∣ y i := by
      intro i
      rw [hLLprod]
      refine prod_dvd_of_coprimeRat ϖ _ P (fun s hs => hSat s (Finset.mem_range.1 hs) _) ?_ _
        (fun s hs => hdivY s hs i)
      intro s hs t ht hst
      exact hcopPow s (Finset.mem_range.1 hs) t (Finset.mem_range.1 ht) hst _ _
    choose W hW using hdivLL
    have hyW : y = LamLess p H ell s₁ (b s₁) • W := funext fun i => by
      rw [hW i]; rfl

    obtain ⟨f, hfC, hfid⟩ := exists_proj_of_saturated ϖ hϖ (V s₁) (hsat s₁ h1ell)
    have hfW : ∀ j, p s₁ ^ b s₁ ∣ vecExt f W j := by
      intro j
      have h := hdk s₁ h1ell
      rw [hk1] at h
      obtain ⟨N, c', z, hc', heq⟩ := h
      have hj := congrArg (linExt (LinearMap.proj j ∘ₗ f)) heq
      rw [linExt_levelRel, map_add, map_smul, map_smul,
        linExt_eq_zero_of_mem_ext _ (V s₁) (fun v hv => by simp [hfC v hv]) c' hc', hyW,
        map_smul, hLam, hLL] at hj
      have hj' : p s₁ ^ (H s₁ - b s₁) * (Q1 * (C (ϖ ^ (N + kk s₁)) * vecExt f W j)) =
          p s₁ ^ (H s₁ - b s₁) * (p s₁ ^ b s₁ *
            (linExt (LinearMap.proj j ∘ₗ f) z + C (ϖ ^ N) * Q1 * C ((LinearMap.proj j ∘ₗ f) (dd s₁)))) := by
        simp only [smul_eq_mul] at hj
        rw [pow_add, map_mul]
        have : vecExt f W j = linExt (LinearMap.proj j ∘ₗ f) W := rfl
        rw [this]
        rw [hpow1] at hj
        linear_combination hj
      have hne : p s₁ ^ (H s₁ - b s₁) ≠ 0 :=
        pow_ne_zero _ (ne_zero_of_unitDist ϖ hϖ _ _ (hUD s₁ h1ell))
      exact dvd_of_dvd_mul_coprimeRat ϖ _ Q1 _ (hSat s₁ h1ell _) hcopQ1 (N + kk s₁)
        ⟨_, mul_left_cancel₀ hne hj'⟩
    choose zW hzW using hfW
    set u := vecExt (LinearMap.id - f) W with hu
    have huC : u ∈ ext (V s₁) := vecExt_mem_ext _ _ (fun v => by simpa using hfid v) W
    have hWu : W = u + p s₁ ^ b s₁ • zW := by
      funext j
      have : u j = W j - vecExt f W j := by
        simp only [hu, vecExt, LinearMap.comp_sub, LinearMap.comp_id, linExt_sub, linExt_proj]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, this, hzW j]
      ring

    have h0 := hdk s₀ h0ell
    rw [hk0] at h0
    obtain ⟨N₀, c₀, z₀, hc₀, heq₀⟩ := h0
    have hkey : ∀ (φ : (Fin r → O) →ₗ[O] O) (n : ℕ), (∀ v ∈ V s₀, φ v = 0) →
        (∀ v ∈ V s₁, φ v ∈ Ideal.span {ϖ ^ n}) →
        ϖ ^ (kk s₀ + min n c) ∣ ϖ ^ c * φ (dd s₀) := by
      intro φ n hφF hφC
      have hj := congrArg (linExt φ) heq₀
      rw [linExt_levelRel, map_add, map_smul, map_smul,
        linExt_eq_zero_of_mem_ext _ (V s₀) hφF c₀ hc₀, hyW, map_smul, hWu, map_add, map_smul]
        at hj
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (linExt_mem_of_mem_ext φ (V s₁) _ hφC u huC)
      rw [← hg] at hj
      refine key_scalar ϖ hϖ (p s₀ ^ b s₀) (p s₁ ^ b s₁) (p s₀ ^ H s₀) R₀ α β g (linExt φ zW)
        (linExt φ z₀) c (kk s₀) n N₀ (φ (dd s₀)) (hSat s₀ h0ell _) hcopR₀ hG hαβ hnot ?_
      simp only [smul_eq_mul] at hj
      rw [hLL0, hLamE, pow_add] at hj
      linear_combination hj

    obtain ⟨lam, lam', hlam'C, hD⟩ :=
      exists_const_decomp ϖ hϖ (V s₀) (V s₁) (hsat s₀ h0ell) c (kk s₀) (dd s₀) hkey

    refine ⟨lam, lam', y - abelian₂ p H ell • cst lam - (α * LamLess p H ell s₁ (b s₁)) • cst lam',
      hlam'C, ?_, by abel⟩
    intro s hs
    by_cases h1 : s = s₁
    · subst h1
      have h := hdk s hs
      rw [hk1] at h ⊢
      obtain ⟨N, c', z, hc', heq⟩ := h
      refine ⟨N + kk s, c' - (C (ϖ ^ (N + kk s)) * α * Q1) • cst lam',
        fun i => z i + C (ϖ ^ N) * Q1 * C (dd s i) - C (ϖ ^ (N + kk s)) * Q1 * C (lam i), ?_, ?_⟩
      · exact Submodule.sub_mem _ hc' (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hlam'C, rfl⟩))
      · funext i
        have hi := congrFun heq i
        rw [coord_levelRel] at hi
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cst] at hi ⊢
        rw [hLam] at hi ⊢
        rw [hLL, pow_add, map_mul]
        linear_combination hi
    · by_cases h0 : s = s₀
      · subst h0
        have h := hdk s hs
        rw [hk0] at h ⊢
        obtain ⟨N, c', z, hc', heq⟩ := h
        refine ⟨N + kk s + c,
          C (ϖ ^ c) • c' + (C (ϖ ^ N) * R₀ * p s₁ ^ b s₁) •
            cst (ϖ ^ c • dd s - ϖ ^ (kk s + c) • lam - ϖ ^ kk s • lam'),
          fun i => C (ϖ ^ c) * z i + C (ϖ ^ (N + kk s)) * R₀ * β * C (lam' i), ?_, ?_⟩
        · exact Submodule.add_mem _ (Submodule.smul_mem _ _ hc')
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hD, rfl⟩))
        · funext i
          have hi := congrFun heq i
          rw [coord_levelRel] at hi
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cst, map_sub,
            map_mul, map_pow] at hi ⊢
          rw [hLamE] at hi ⊢
          rw [hLL0]
          simp only [pow_add, map_mul, map_pow] at hi ⊢
          have hαβ' := hαβ
          rw [map_pow] at hαβ'
          linear_combination (C ϖ ^ c) * hi +
            p s ^ H s * C ϖ ^ N * R₀ * C ϖ ^ kk s * C (lam' i) * hαβ'
      · have hs' := hthin s hs h0 h1
        have h := hdk s hs
        rw [hs'] at h ⊢
        obtain ⟨N, z, heq⟩ := h
        obtain ⟨X, hX⟩ := hdvdLL s hs h1
        obtain ⟨Y, hY⟩ := hdvdLam s hs
        refine ⟨N + kk s, fun i => z i + C (ϖ ^ N) * Y * C (dd s i) -
          C (ϖ ^ (N + kk s)) * Y * C (lam i) - C (ϖ ^ (N + kk s)) * α * X * C (lam' i), ?_⟩
        funext i
        have hi := congrFun heq i
        rw [coord_levelRel] at hi
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cst] at hi ⊢
        rw [hY] at hi ⊢
        rw [hX, pow_add, map_mul]
        linear_combination hi
  ·
    rintro ⟨lam, lam', ν, hlam'C, hν, rfl⟩
    intro s hs
    by_cases h1 : s = s₁
    · subst h1
      refine ⟨0, 0, ?_⟩
      have h := hν s hs
      rw [hk1] at h ⊢
      obtain ⟨N, c', z, hc', heq⟩ := h
      refine ⟨N, c' + (C (ϖ ^ N) * α * Q1) • cst lam', fun i => z i + C (ϖ ^ N) * Q1 * C (lam i),
        Submodule.add_mem _ hc' (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hlam'C, rfl⟩)), ?_⟩
      funext i
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cst, Pi.zero_apply, map_zero, pow_zero,
        map_one, one_mul, mul_zero, sub_zero] at hi ⊢
      rw [hLam, hLL]
      linear_combination hi
    · by_cases h0 : s = s₀
      · subst h0
        refine ⟨ϖ ^ c • lam + lam', c, ?_⟩
        have h := hν s hs
        rw [hk0] at h ⊢
        obtain ⟨N, c', z, hc', heq⟩ := h
        refine ⟨N, C (ϖ ^ c) • c', fun i => C (ϖ ^ c) * z i - C (ϖ ^ N) * β * R₀ * C (lam' i),
          Submodule.smul_mem _ _ hc', ?_⟩
        funext i
        have hi := congrFun heq i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cst, map_add, map_mul]
          at hi ⊢
        rw [hLamE, hLL0]
        rw [pow_add] at hi ⊢
        linear_combination (C (ϖ ^ c)) * hi - C (ϖ ^ N) * p s ^ H s * R₀ * C (lam' i) * hαβ
      · have hs' := hthin s hs h0 h1
        refine ⟨0, 0, ?_⟩
        have h := hν s hs
        rw [hs'] at h ⊢
        obtain ⟨N, z, heq⟩ := h
        obtain ⟨X, hX⟩ := hdvdLL s hs h1
        obtain ⟨Y, hY⟩ := hdvdLam s hs
        refine ⟨N, fun i => z i + C (ϖ ^ N) * Y * C (lam i) + C (ϖ ^ N) * α * X * C (lam' i), ?_⟩
        funext i
        have hi := congrFun heq i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cst, Pi.zero_apply, map_zero, pow_zero,
          map_one, one_mul, mul_zero, sub_zero] at hi ⊢
        rw [hY, hX]
        linear_combination hi
end Formalism.ExponentWindows
