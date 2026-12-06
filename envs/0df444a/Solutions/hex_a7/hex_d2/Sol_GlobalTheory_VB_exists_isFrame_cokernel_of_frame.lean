-- Prove2me | solution 1 for GlobalTheory.VB.exists_isFrame_cokernel_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:00:04.229763+00:00
-- url     : https://prove2.me/submissions/26cd9e47-1592-483a-9f78-c533b301e8d5

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExists
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_b9.hex_86.Thm_GlobalTheory_VB_CokerFrame_isFrame_of_injective_of_local
import Theorems.hex_60.hex_3b.Thm_GlobalTheory_VB_CokerFrame_sum_eq_sum_last
import Theorems.hex_b4.hex_02.Thm_GlobalTheory_VB_exists_app_eq_of_epi
import Theorems.hex_f2.hex_e1.Thm_P2M_GlobalTheory_VB_Sub_cokernel___app_eq_zero_iff_d25d49db9efb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.LB (exists_fun_of_cover)
open GlobalTheory.VB.CokerFrame
theorem solution :
    ∀ {X : Scheme.{0}} {F : X.Modules} {U : X.Opens} {N : ℕ} (P : VB.Sub F) (c : Fin N → Γ(F, U)),
      VB.IsFrame c → ∀ (l : ℕ), l ≤ N →
      (∀ (V : X.Opens) (h : V ≤ U) (a : Fin N → Γ(X, V)),
        (∑ j, a j • resM F h (c j)) ∈ P.sec V ↔ ∀ j : Fin N, l ≤ (j : ℕ) → a j = 0) →
      ∃ e : Fin (N - l) → Γ(cokernel P.incl, U), VB.IsFrame e := by
  intro X F U N P c hc l hl hP
  set π := cokernel.π P.incl

  have hlow (V : X.Opens) (h : V ≤ U) (j : Fin N) (hj : (j : ℕ) < l) :
      π.app V (resM F h (c j)) = 0 := by
    classical
    rw [VB.Sub.cokernel_π_app_eq_zero_iff]
    have := (hP V h (Pi.single j 1)).2 fun j' hj' => by
      rw [Pi.single_apply, if_neg (fun e => by subst e; omega)]
    simpa [Pi.single_apply] using this
  refine ⟨fun k => π.app U (c ⟨l + k, by omega⟩), isFrame_of_injective_of_local ?_ ?_⟩
  · intro V h
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    classical
    let b : Fin N → Γ(X, V) := fun j => if hj : l ≤ (j : ℕ) then a ⟨j - l, by omega⟩ else 0
    have hsum : (∑ j, b j • resM F h (c j)) =
        ∑ k : Fin (N - l), a k • resM F h (c ⟨l + k, by omega⟩) := by
      rw [sum_eq_sum_last hl]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [b, dif_pos (Nat.le_add_right l k)]
        congr 2
        ext
        simp
      · intro j hj
        simp only [b, dif_neg (by omega : ¬ l ≤ (j : ℕ)), zero_smul]
    have hmem : (∑ j, b j • resM F h (c j)) ∈ P.sec V := by
      rw [hsum, ← VB.Sub.cokernel_π_app_eq_zero_iff]
      rw [Fintype.linearCombination_apply] at ha
      rw [map_sum]
      simpa only [Scheme.Modules.Hom.app_smul, app_resM] using ha
    have hb := (hP V h b).1 hmem
    funext k
    have := hb ⟨l + k, by omega⟩ (Nat.le_add_right l k)
    simpa [b] using this
  · intro V h t x hx
    obtain ⟨W, h', hxW, s, hs⟩ := VB.exists_app_eq_of_epi π t hx
    obtain ⟨β, hβ⟩ := (hc W (h'.trans h)).2 s
    refine ⟨W, h', hxW, fun k => β ⟨l + k, by omega⟩, ?_⟩
    rw [← hs, ← hβ, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum,
      sum_eq_sum_last hl]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Scheme.Modules.Hom.app_smul, app_resM]
    · intro j hj
      rw [Scheme.Modules.Hom.app_smul, hlow W (h'.trans h) j hj, smul_zero]
