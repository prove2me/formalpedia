-- Prove2me | solution 1 for NUS.MinimalNUS.p_dvd_det_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:28:40.647033+00:00
-- url     : https://prove2.me/submissions/32ae3cb1-d38f-4828-83f8-0dcbc87dd5b6

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_df.hex_30.Thm_NUS_MinimalNUS_colLat_orth
import Theorems.hex_1e.hex_ee.Thm_NUS_MinimalNUS_Bt_rank

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
variable [Fact p.Prime]
namespace NUS.MinimalNUS
theorem _root_.solution (P : S.Pairing)
    (v : Fin (n - 1) → (Fin n → ℤ)) (hv : ∀ r, v r ∈ S.colLat P)
    (U : Matrix (Fin n) (Fin (n - 1)) ℤ) :
    (p : ℤ) ∣ (Matrix.of v * U).det := by
  classical
  have hn := S.two_le
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have key : (((Matrix.of v * U).det : ℤ) : ZMod p) =
      ((Matrix.of v * U).map ⇑(Int.castRingHom (ZMod p))).det :=
    RingHom.map_det (Int.castRingHom (ZMod p)) _
  rw [key, Matrix.map_mul]
  by_contra hdet
  -- the reduced row matrix has rank at most `n − 2` …
  have hzero : (Matrix.of v).map ⇑(Int.castRingHom (ZMod p)) * (Bt S)ᵀ = 0 := by
    ext r c
    have horth := S.colLat_orth P (hv r)
    fin_cases c
    · simpa [Matrix.mul_apply, Matrix.map_apply, Bt, modp, dotProduct,
        mul_comm] using horth.1
    · simpa [Matrix.mul_apply, Matrix.map_apply, Bt, modp, dotProduct,
        mul_comm] using horth.2
  have hrank2 := Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
  rw [Matrix.rank_transpose, Bt_rank S, Fintype.card_fin] at hrank2
  have hVrank : ((Matrix.of v).map ⇑(Int.castRingHom (ZMod p))).rank ≤ n - 2 := by omega
  have hprod : ((Matrix.of v).map ⇑(Int.castRingHom (ZMod p)) *
      U.map ⇑(Int.castRingHom (ZMod p))).rank ≤ n - 2 :=
    le_trans (Matrix.rank_mul_le_left _ _) hVrank
  -- … while a nonzero determinant would force rank `n − 1`
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hfull : ((Matrix.of v).map ⇑(Int.castRingHom (ZMod p)) *
      U.map ⇑(Int.castRingHom (ZMod p))).rank = n - 1 := by
    have := hli.rank_matrix
    simpa using this
  omega
end NUS.MinimalNUS
