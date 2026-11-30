-- Prove2me | solution 1 for NUS.MinimalNUS.p_dvd_maximal_minor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:59.309589+00:00
-- url     : https://prove2.me/submissions/88eb6114-76ff-4778-8544-ce69bef53eed

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_df.hex_30.Thm_NUS_MinimalNUS_colLat_orth
import Theorems.hex_63.hex_54.Thm_NUS_MinimalNUS_finrank_ker_Bt
import Theorems.hex_78.hex_17.Thm_NUS_MinimalNUS_mem_ker_Bt_of_orth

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
    (cols : Fin (n - 1) ↪ Fin n) :
    (p : ℤ) ∣ (Matrix.of fun r l => v r (cols l)).det := by
  classical
  have hn := S.two_le
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have key : ((Matrix.of fun r l => v r (cols l)).det : ZMod p) =
      (Matrix.of fun r l => ((v r (cols l) : ℤ) : ZMod p)).det :=
    RingHom.map_det (Int.castRingHom (ZMod p)) (Matrix.of fun r l => v r (cols l))
  rw [key]
  -- suppose the reduced square matrix were nonsingular
  by_contra hdet
  have hsq : LinearIndependent (ZMod p)
      (fun r => (Matrix.of fun r l => ((v r (cols l) : ℤ) : ZMod p)) r) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  -- then the full mod-p rows would be independent
  have hfull : LinearIndependent (ZMod p) (fun r => modp p (v r)) := by
    rw [Fintype.linearIndependent_iff] at hsq ⊢
    intro g hg
    apply hsq g
    funext l
    have := congrFun hg (cols l)
    simpa [modp, Matrix.map_apply, Finset.sum_apply] using this
  -- but they lie in a space of dimension n − 2
  have hmem : ∀ r, modp p (v r) ∈ LinearMap.ker (Bt S).mulVecLin := by
    intro r
    have horth := S.colLat_orth P (hv r)
    exact S.mem_ker_Bt_of_orth horth.1 horth.2
  have hres : LinearIndependent (ZMod p)
      (fun r => (⟨modp p (v r), hmem r⟩ : LinearMap.ker (Bt S).mulVecLin)) := by
    apply LinearIndependent.of_comp (LinearMap.ker (Bt S).mulVecLin).subtype
    exact hfull
  have hcard := hres.fintype_card_le_finrank
  rw [finrank_ker_Bt S, Fintype.card_fin] at hcard
  omega
end NUS.MinimalNUS
