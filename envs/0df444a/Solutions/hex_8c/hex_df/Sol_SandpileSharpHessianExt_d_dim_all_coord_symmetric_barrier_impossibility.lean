-- Prove2me | solution 1 for SandpileSharpHessianExt.d_dim_all_coord_symmetric_barrier_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:16:26.819603+00:00
-- url     : https://prove2.me/submissions/0b58f544-68c1-4d88-ae90-abe44ebc3397

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_03.hex_d1.Thm_SandpileSharpHessianExt_d_dim_anisotropic_lemma2_impossibility

open SandpileSharpHessianExt

theorem solution
    {d : Nat} (i j : Fin d) (hij : i ≠ j)
    (S c ε : Int) (hS : 1 ≤ S) (hc : 0 ≤ c) (hε : 0 < ε) (h8c : 8 * c + 2 * ε < S)
    (b : Fin d → Int)
    (hb_lo : ∀ k, -S ≤ 2 * b k) (hb_hi : ∀ k, 2 * b k ≤ S)
    (g : (Fin d → Int) → Int)
    (hg0 : g (zeroVec d) = 0)
    (hsup0 : discLapD g (zeroVec d) ≤ 0)
    (hsup_ei : discLapD g (addBasis (zeroVec d) i 1) ≤ 0)
    (hsup_mei : discLapD g (addBasis (zeroVec d) i (-1)) ≤ 0)
    (hsup_ej : discLapD g (addBasis (zeroVec d) j 1) ≤ 0)
    (hsup_mej : discLapD g (addBasis (zeroVec d) j (-1)) ≤ 0)
    (hlb_ring1_p : ∀ k, -2 * c + 2 * b k ≤ 2 * S * g (addBasis (zeroVec d) k 1))
    (hlb_ring1_m : ∀ k, -2 * c - 2 * b k ≤ 2 * S * g (addBasis (zeroVec d) k (-1)))
    (hlb_2e_p : ∀ k, 4 * (-2 * c) + 4 * b k ≤ 2 * S * g (addBasis (zeroVec d) k 2))
    (hlb_2e_m : ∀ k, 4 * (-2 * c) - 4 * b k ≤ 2 * S * g (addBasis (zeroVec d) k (-2)))
    (hlb_pair : ∀ (u v : Fin d) (su sv : Int), u ≠ v → (su = 1 ∨ su = -1) → (sv = 1 ∨ sv = -1) →
      -2 * c + (-2 * c) + 2 * su * sv * (-2 * c - ε) + 2 * su * b u + 2 * sv * b v ≤
      2 * S * g (addBasis (addBasis (zeroVec d) u su) v sv)) :
    False := by
  let B : Fin d → Fin d → Int := fun u v => if u = v then -2 * c else -2 * c - ε
  have hB_sym : ∀ u v, B u v = B v u := by
    intro u v; simp only [B]
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [h, h']
  unfold discLapD at hsup0 hsup_ei hsup_mei hsup_ej hsup_mej
  exact d_dim_anisotropic_lemma2_impossibility i j hij S hS B hB_sym b hb_lo hb_hi
    (fun k => by simp only [B, ite_true]; omega)
    (by simp only [B, ite_true]; omega)
    (by simp only [B, ite_true]; omega)
    (by simp only [B, ite_true, hij, ite_false]; omega)
    (by simp only [B, ite_true, hij, ite_false]; omega)
    (fun k hki _ => by have hne : i ≠ k := fun h => hki h.symm; simp only [B, ite_true, hne, ite_false]; omega)
    (fun k hki _ => by have hne : i ≠ k := fun h => hki h.symm; simp only [B, ite_true, hne, ite_false]; omega)
    (fun k _ hkj => by have hne : j ≠ k := fun h => hkj h.symm; simp only [B, ite_true, hne, ite_false]; omega)
    (fun k _ hkj => by have hne : j ≠ k := fun h => hkj h.symm; simp only [B, ite_true, hne, ite_false]; omega)
    g hg0
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun k => by simp only [B, ite_true]; exact hlb_ring1_p k)
    (fun k => by simp only [B, ite_true]; exact hlb_ring1_m k)
    (fun k => by simp only [B, ite_true]; exact hlb_2e_p k)
    (fun k => by simp only [B, ite_true]; exact hlb_2e_m k)
    (fun u v su sv huv hsu hsv => by
      simp only [B, ite_true, huv, ite_false]
      exact hlb_pair u v su sv huv hsu hsv)
