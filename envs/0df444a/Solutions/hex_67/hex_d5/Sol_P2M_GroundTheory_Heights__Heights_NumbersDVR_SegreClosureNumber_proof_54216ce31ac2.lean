-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreClosureNumber_proof_54216ce31ac2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:00:58.584996+00:00
-- url     : https://prove2.me/submissions/55aaece2-68fb-4973-8ca9-136b9b9a8a5a

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
import Theorems.hex_4b.hex_83.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_zero_right_82b536c6cc5b
import Theorems.hex_dd.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_zero_succ_15f87ba617c5
import Theorems.hex_a7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_succ_succ_b7b4e5b23721
import Theorems.hex_18.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_flagHsymm_880bdb2d48f5
import Theorems.hex_f0.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_eq_rename_7c1973d9f441
import Theorems.hex_af.hex_51.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_add_expansion_396860ae8a73
import Theorems.hex_7d.hex_43.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_zero_expansion_7d4cf7e32627
import Theorems.hex_9e.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isPairExpansion_zero_zero_769e34682eac
import Theorems.hex_16.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagClosurePt_top_922d9d3c3788
import Theorems.hex_8b.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_isPairExpansion_08f53602d8c8
import Theorems.hex_35.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isPairExpansion_add_d18806d51dde
import Theorems.hex_39.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isPairExpansion_push_f1807b2e66f9
import Theorems.hex_12.hex_20.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_pushExpansion_bef8f5d6e996


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace SegreClosureNumber
theorem _root_.solution (hExp : PairNumberExpansionIndependence.Statement)
    (hMod : SegreFlagClosureModel.Statement) (hCut : SegreFlagClosureCut.Statement)
    (hPull : SegreFlagClosurePullback.Statement) : SegreClosureNumber.Statement := by
  intro O _ _ _ ϖ hϖ Ω _ _ K _ _ ι _ y d hV N hN E _ _ B B' hBB' w w' x x' f g hF M M' a₀ a₀' φ φ'
    hφ hφ' Φ _ _ _ _ e t ht hZ f₀ g₀ hD₀ hD₀gen n z z' fz gz hz a r R hR As hAs Cs hCs Q hQ
  classical
  have hvert : ∀ i, IsVerticalDivisor (pointIdeal O y) ϖ (Fin.append x z i - Fin.append x' z' i)
      (Fin.append f fz i) (Fin.append g gz i) := fun i =>
    Fin.addCases (fun i => by simpa only [Fin.append_left] using hF.vertical i)
      (fun j => by simpa only [Fin.append_right] using hz j) i

  have hVexp : ∀ (m : ℕ) (G : MvPolynomial (Fin (N + n)) ℤ), G.IsHomogeneous m →
      ∀ Gs Hs, IsPairExpansion m G Gs → IsPairExpansion m G Hs →
      ∀ Q' : List (K → ℤ), Q'.length + m = d + 1 →
      pairNum (pointIdeal O y) (Fin.append x z) (Fin.append x' z') (Fin.append f fz) (Fin.append g gz) Gs Q' =
        pairNum (pointIdeal O y) (Fin.append x z) (Fin.append x' z') (Fin.append f fz) (Fin.append g gz) Hs Q' :=
    fun m G hG Gs Hs hGs hHs Q' hQ' =>
      hExp O ϖ hϖ K ι (pointIdeal O y) d hV (N + n) _ _ _ _ hvert m G hG Gs Hs hGs hHs Q' hQ'

  have stepCore : ∀ (k : ℕ) (hk : k < N) (f₁ g₁ f₂ g₂ : MRing (bundleIdx (bundleIdx ι M) M') O),
      IsVerticalDivisor (pointIdeal O (flagClosurePt y w e φ φ' t (k + 1))) ϖ
        (zetaFirst a₀ - zetaSecond a₀') f₁ g₁ →
      aeval (flagClosurePt y w e φ φ' t (k + 1)) f₁ = aeval (flagClosurePt y w e φ φ' t (k + 1)) g₁ →
      (0 < k → IsVerticalDivisor (pointIdeal O (flagClosurePt y w e φ φ' t k)) ϖ
          (zetaFirst a₀ - zetaSecond a₀') f₂ g₂ ∧
        aeval (flagClosurePt y w e φ φ' t k) f₂ = aeval (flagClosurePt y w e φ φ' t k) g₂) →
      (∀ (i r : ℕ) (Bf : MvPolynomial (Fin (N + n)) ℤ), Bf.IsHomogeneous r →
        ∀ Ds, IsPairExpansion (i + r)
          (X (Fin.castAdd (N + n) (0 : Fin 1)) ^ i * rename (Fin.natAdd 1) Bf) Ds →
        ∀ Fs, IsPairExpansion (i + 1 - k + r) (flagHsymm N n k (i + 1 - k) * Bf) Fs →
        ∀ Q' : List (K → ℤ), Q'.length + (i + r) = d + k →
        (if k = 0 then (0 : ℤ) else
          pairNum (pointIdeal O (flagClosurePt y w e φ φ' t k))
            (closureDeg (zetaFirst a₀) (Fin.append x z)) (closureDeg (zetaSecond a₀') (Fin.append x' z'))
            (closureForm M M' f₂ (Fin.append f fz)) (closureForm M M' g₂ (Fin.append g gz)) Ds
            (Q'.map liftPairDeg)) =
          if k ≤ i + 1 then (-1) ^ (i + 1 - k) *
            pairNum (pointIdeal O y) (Fin.append x z) (Fin.append x' z') (Fin.append f fz)
              (Fin.append g gz) Fs Q'
          else 0) →
      ∀ (i r : ℕ) (Bf : MvPolynomial (Fin (N + n)) ℤ), Bf.IsHomogeneous r →
        ∀ Es, IsPairExpansion (i + r)
          (X (Fin.castAdd (N + n) (0 : Fin 1)) ^ i * rename (Fin.natAdd 1) Bf) Es →
        ∀ Fs, IsPairExpansion (i - k + r) (flagHsymm N n (k + 1) (i - k) * Bf) Fs →
        ∀ Q' : List (K → ℤ), Q'.length + (i + r) = d + (k + 1) →
        pairNum (pointIdeal O (flagClosurePt y w e φ φ' t (k + 1)))
            (closureDeg (zetaFirst a₀) (Fin.append x z)) (closureDeg (zetaSecond a₀') (Fin.append x' z'))
            (closureForm M M' f₁ (Fin.append f fz)) (closureForm M M' g₁ (Fin.append g gz)) Es
            (Q'.map liftPairDeg) =
          if k ≤ i then (-1) ^ (i - k) *
            pairNum (pointIdeal O y) (Fin.append x z) (Fin.append x' z') (Fin.append f fz)
              (Fin.append g gz) Fs Q'
          else 0 := by
    intro k hk f₁ g₁ f₂ g₂ hv₁ hg₁ h₂ outer i
    induction i with
    | zero =>

      intro r Bf hB Es hEs Fs hFs Q' hQ'
      have hEs' : IsPairExpansion r (rename (Fin.natAdd 1) Bf) Es := by
        simpa only [pow_zero, one_mul, zero_add] using hEs
      obtain ⟨Bs, hBs⟩ := exists_isPairExpansion hB
      rw [hPull O ϖ hϖ Ω K ι y d hV N E B B' hBB' w w' x x' f g hF M M' a₀ a₀' φ φ' hφ hφ' Φ e t ht
        (k + 1) (by omega) (by omega) f₁ g₁ hv₁ hg₁ n z z' fz gz hz r Bf hB Es Bs hEs' hBs Q' (by omega)]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [if_pos rfl, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul]
        refine hVexp r Bf hB Bs Fs hBs ?_ Q' (by omega)
        simpa only [Nat.sub_self, zero_add, flagHsymm_zero_right, one_mul] using hFs
      · rw [if_neg (by omega), if_neg (by omega)]
    | succ i ih =>
      intro r Bf hB Es hEs Fs hFs Q' hQ'
      have hfv : flagVar N n k = X (Fin.castAdd n ⟨k, hk⟩) := by
        unfold flagVar
        rw [dif_pos hk]
      have hxB : (X (Fin.castAdd n ⟨k, hk⟩) * Bf : MvPolynomial (Fin (N + n)) ℤ).IsHomogeneous (r + 1) := by
        have h := (isHomogeneous_X ℤ (Fin.castAdd n ⟨k, hk⟩)).mul hB
        rwa [add_comm 1 r] at h
      have hA : (X (Fin.castAdd (N + n) (0 : Fin 1)) ^ i * rename (Fin.natAdd 1) Bf).IsHomogeneous (i + r) := by
        have h := ((isHomogeneous_X ℤ (Fin.castAdd (N + n) (0 : Fin 1))).pow i).mul
          (hB.rename_isHomogeneous (f := (Fin.natAdd 1 : Fin (N + n) → Fin (1 + (N + n)))))
        convert h using 1
        ring
      have hT : (X (Fin.castAdd (N + n) (0 : Fin 1)) ^ i *
          rename (Fin.natAdd 1) (X (Fin.castAdd n ⟨k, hk⟩) * Bf)).IsHomogeneous (i + (r + 1)) := by
        have h := ((isHomogeneous_X ℤ (Fin.castAdd (N + n) (0 : Fin 1))).pow i).mul
          (hxB.rename_isHomogeneous (f := (Fin.natAdd 1 : Fin (N + n) → Fin (1 + (N + n)))))
        convert h using 1
        ring
      obtain ⟨Ts, hTs⟩ := exists_isPairExpansion hT
      obtain ⟨Ds, hDs⟩ := exists_isPairExpansion hA

      have hsum : IsPairExpansion (i + r + 1)
          ((X (Fin.castAdd (N + n) (0 : Fin 1)) + X (Fin.natAdd 1 (Fin.castAdd n ⟨k, hk⟩))) *
            (X (Fin.castAdd (N + n) (0 : Fin 1)) ^ i * rename (Fin.natAdd 1) Bf)) (Es + Ts) := by
        have hTs' : IsPairExpansion (i + 1 + r) (X (Fin.castAdd (N + n) (0 : Fin 1)) ^ i *
            rename (Fin.natAdd 1) (X (Fin.castAdd n ⟨k, hk⟩) * Bf)) Ts := by
          rw [show i + 1 + r = i + (r + 1) by omega]
          exact hTs
        have h := isPairExpansion_add hEs hTs'
        have hpoly : X (Fin.castAdd (N + n) (0 : Fin 1)) ^ (i + 1) * rename (Fin.natAdd 1) Bf +
            X (Fin.castAdd (N + n) (0 : Fin 1)) ^ i * rename (Fin.natAdd 1) (X (Fin.castAdd n ⟨k, hk⟩) * Bf) =
            (X (Fin.castAdd (N + n) (0 : Fin 1)) + X (Fin.natAdd 1 (Fin.castAdd n ⟨k, hk⟩))) *
              (X (Fin.castAdd (N + n) (0 : Fin 1)) ^ i * rename (Fin.natAdd 1) Bf) := by
          rw [map_mul, rename_X]
          ring
        rw [← hpoly, show i + r + 1 = i + 1 + r by omega]
        exact h
      have hcut := hCut O ϖ hϖ Ω K ι y d hV N E B B' hBB' w w' x x' f g hF M M' a₀ a₀' φ φ' hφ hφ' Φ e t ht
        k hk f₁ g₁ f₂ g₂ hv₁ hg₁ h₂ n z z' fz gz hz (i + r) _ hA (Es + Ts) Ds hsum hDs Q' (by omega)
      rw [pairNum_add_expansion] at hcut

      obtain ⟨Fs₁, hFs₁⟩ := exists_isPairExpansion ((isHomogeneous_flagHsymm N n (k + 1) (i - k)).mul hxB)
      have hTv := ih (r + 1) _ hxB Ts hTs Fs₁ hFs₁ Q' (by omega)

      obtain ⟨Fs₂, hFs₂⟩ := exists_isPairExpansion ((isHomogeneous_flagHsymm N n k (i + 1 - k)).mul hB)
      have hOv := outer i r Bf hB Ds hDs Fs₂ hFs₂ Q' (by omega)
      have hEv : pairNum (pointIdeal O (flagClosurePt y w e φ φ' t (k + 1)))
            (closureDeg (zetaFirst a₀) (Fin.append x z)) (closureDeg (zetaSecond a₀') (Fin.append x' z'))
            (closureForm M M' f₁ (Fin.append f fz)) (closureForm M M' g₁ (Fin.append g gz)) Es
            (Q'.map liftPairDeg) =
          (if k ≤ i + 1 then (-1) ^ (i + 1 - k) *
            pairNum (pointIdeal O y) (Fin.append x z) (Fin.append x' z') (Fin.append f fz)
              (Fin.append g gz) Fs₂ Q' else 0) -
          (if k ≤ i then (-1) ^ (i - k) *
            pairNum (pointIdeal O y) (Fin.append x z) (Fin.append x' z') (Fin.append f fz)
              (Fin.append g gz) Fs₁ Q' else 0) := by
        rw [← hOv, ← hTv, ← hcut]
        ring
      rw [hEv]
      rcases lt_trichotomy k (i + 1) with hlt | heq | hgt
      ·
        have hki : k ≤ i := by omega
        rw [if_pos hlt.le, if_pos hki, if_pos hlt.le]
        have hc : i + 1 - k = i - k + 1 := by omega
        have hFs₁' : IsPairExpansion (i + 1 - k + r) (flagHsymm N n (k + 1) (i - k) *
            (X (Fin.castAdd n ⟨k, hk⟩) * Bf)) Fs₁ := by
          rw [show i + 1 - k + r = i - k + (r + 1) by omega]
          exact hFs₁
        have h12 := isPairExpansion_add hFs₂ hFs₁'
        have hpoly : flagHsymm N n k (i + 1 - k) * Bf +
            flagHsymm N n (k + 1) (i - k) * (X (Fin.castAdd n ⟨k, hk⟩) * Bf) =
            flagHsymm N n (k + 1) (i + 1 - k) * Bf := by
          rw [hc, flagHsymm_succ_succ, hfv]
          ring
        rw [hpoly] at h12
        rw [hVexp _ _ ((isHomogeneous_flagHsymm N n (k + 1) (i + 1 - k)).mul hB) Fs (Fs₂ + Fs₁) hFs h12 Q'
          (by omega), pairNum_add_expansion, hc, pow_succ]
        ring
      ·
        subst heq
        rw [if_pos le_rfl, if_neg (by omega), if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, sub_zero, one_mul]
        refine hVexp _ _ hB Fs₂ Fs ?_ ?_ Q' (by omega)
        · simpa only [Nat.sub_self, zero_add, flagHsymm_zero_right, one_mul] using hFs₂
        · simpa only [Nat.sub_self, zero_add, flagHsymm_zero_right, one_mul] using hFs
      ·
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]

  have claim : ∀ (k : ℕ) (hk : k < N) (f₁ g₁ : MRing (bundleIdx (bundleIdx ι M) M') O),
      IsVerticalDivisor (pointIdeal O (flagClosurePt y w e φ φ' t (k + 1))) ϖ
        (zetaFirst a₀ - zetaSecond a₀') f₁ g₁ →
      aeval (flagClosurePt y w e φ φ' t (k + 1)) f₁ = aeval (flagClosurePt y w e φ φ' t (k + 1)) g₁ →
      ∀ (i r : ℕ) (Bf : MvPolynomial (Fin (N + n)) ℤ), Bf.IsHomogeneous r →
        ∀ Es, IsPairExpansion (i + r)
          (X (Fin.castAdd (N + n) (0 : Fin 1)) ^ i * rename (Fin.natAdd 1) Bf) Es →
        ∀ Fs, IsPairExpansion (i - k + r) (flagHsymm N n (k + 1) (i - k) * Bf) Fs →
        ∀ Q' : List (K → ℤ), Q'.length + (i + r) = d + (k + 1) →
        pairNum (pointIdeal O (flagClosurePt y w e φ φ' t (k + 1)))
            (closureDeg (zetaFirst a₀) (Fin.append x z)) (closureDeg (zetaSecond a₀') (Fin.append x' z'))
            (closureForm M M' f₁ (Fin.append f fz)) (closureForm M M' g₁ (Fin.append g gz)) Es
            (Q'.map liftPairDeg) =
          if k ≤ i then (-1) ^ (i - k) *
            pairNum (pointIdeal O y) (Fin.append x z) (Fin.append x' z') (Fin.append f fz)
              (Fin.append g gz) Fs Q'
          else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk f₁ g₁ hv₁ hg₁
      refine stepCore 0 hk f₁ g₁ f₁ g₁ hv₁ hg₁ (fun h => absurd h (lt_irrefl 0)) ?_
      intro i r Bf hB Ds hDs Fs hFs Q' hQ'
      have hFs' : IsPairExpansion (i + 1 - 0 + r) 0 Fs := by
        simpa only [Nat.sub_zero, flagHsymm_zero_succ, zero_mul] using hFs
      rw [if_pos rfl, if_pos (Nat.zero_le _), hVexp _ 0 (isHomogeneous_zero _ _ _) Fs 0 hFs'
        isPairExpansion_zero_zero Q' (by omega), pairNum_zero_expansion, mul_zero]
    | succ k ihk =>
      intro hk f₁ g₁ hv₁ hg₁
      obtain ⟨-, f₂, g₂, hv₂, hg₂⟩ := hMod O ϖ hϖ Ω K ι y d hV N E B B' hBB' w w' x x' f g hF M M' a₀ a₀'
        φ φ' hφ hφ' Φ e t ht (k + 1) (by omega) (by omega)
      refine stepCore (k + 1) hk f₁ g₁ f₂ g₂ hv₁ hg₁ (fun _ => ⟨hv₂, hg₂⟩) ?_
      intro i r Bf hB Ds hDs Fs hFs Q' hQ'
      rw [if_neg (Nat.succ_ne_zero k), ihk (by omega) f₂ g₂ hv₂ hg₂ i r Bf hB Ds hDs Fs
        (by simpa only [Nat.add_sub_add_right] using hFs) Q' hQ']
      simp only [Nat.add_sub_add_right, Nat.add_le_add_iff_right]

  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hpt : flagClosurePt y w e φ φ' t (k + 1) = pairProjCoord y e φ φ' t := flagClosurePt_top y w e φ φ' t
  have hv₀ : IsVerticalDivisor (pointIdeal O (flagClosurePt y w e φ φ' t (k + 1))) ϖ
      (zetaFirst a₀ - zetaSecond a₀') f₀ g₀ := by
    rw [hpt]
    exact hD₀
  have hg₀ : aeval (flagClosurePt y w e φ φ' t (k + 1)) f₀ = aeval (flagClosurePt y w e φ φ' t (k + 1)) g₀ := by
    rw [hpt]
    exact hD₀gen

  let σ : Fin (1 + n) → Fin (1 + (k + 1 + n)) :=
    Fin.append (fun _ : Fin 1 => Fin.castAdd (k + 1 + n) (0 : Fin 1)) (fun j => Fin.natAdd 1 (Fin.natAdd (k + 1) j))
  have hσ0 : σ (Fin.castAdd n (0 : Fin 1)) = Fin.castAdd (k + 1 + n) (0 : Fin 1) := Fin.append_left _ _ _
  have hσ1 : σ ∘ Fin.natAdd 1 = Fin.natAdd 1 ∘ Fin.natAdd (k + 1) := funext fun j => Fin.append_right _ _ _
  have hσR : rename σ (zetaPowTimes n (k + 1 - 1 + a) R) =
      X (Fin.castAdd (k + 1 + n) (0 : Fin 1)) ^ (k + 1 - 1 + a) *
        rename (Fin.natAdd 1) (rename (Fin.natAdd (k + 1)) R) := by
    rw [zetaPowTimes, map_mul, map_pow, rename_X, rename_rename, rename_rename, hσ0, hσ1]
  have hEs := isPairExpansion_push σ hCs
  rw [hσR] at hEs
  have hi : k + 1 - 1 + a - k = a := by omega
  have hcast : (fun i : Fin (k + 1) => Fin.castAdd n (Fin.castLE (le_refl (k + 1)) i)) = Fin.castAdd n :=
    funext fun i => Fin.ext rfl
  have hAs' : IsPairExpansion (k + 1 - 1 + a - k + r)
      (flagHsymm (k + 1) n (k + 1) (k + 1 - 1 + a - k) * rename (Fin.natAdd (k + 1)) R) As := by
    rw [hi, flagHsymm_eq_rename (k + 1) n (k + 1) le_rfl a, hcast]
    exact hAs
  have hcl := claim k (by omega) f₀ g₀ hv₀ hg₀ (k + 1 - 1 + a) r _ hR.rename_isHomogeneous _ hEs As hAs' Q
    (by omega)
  rw [if_pos (by omega), pairNum_pushExpansion, hi, hpt] at hcl
  have e1 : closureDeg (zetaFirst a₀) (Fin.append x z) ∘ σ =
      Fin.append (fun _ : Fin 1 => zetaFirst a₀) (fun j => liftPairDeg (z j)) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [σ, closureDeg, Fin.append_left, Fin.append_right]
  have e2 : closureDeg (zetaSecond a₀') (Fin.append x' z') ∘ σ =
      Fin.append (fun _ : Fin 1 => zetaSecond a₀') (fun j => liftPairDeg (z' j)) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [σ, closureDeg, Fin.append_left, Fin.append_right]
  have e3 : closureForm M M' f₀ (Fin.append f fz) ∘ σ =
      Fin.append (fun _ : Fin 1 => f₀) (fun j => liftPairForm M M' (fz j)) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [σ, closureForm, Fin.append_left, Fin.append_right]
  have e4 : closureForm M M' g₀ (Fin.append g gz) ∘ σ =
      Fin.append (fun _ : Fin 1 => g₀) (fun j => liftPairForm M M' (gz j)) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [σ, closureForm, Fin.append_left, Fin.append_right]
  rw [e1, e2, e3, e4] at hcl
  rw [hcl, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
end SegreClosureNumber
end GroundTheory.Heights₂.Heights.NumbersDVR
