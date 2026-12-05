-- Prove2me | solution 1 for HeightCancellation.stSing
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:27:06.985005+00:00
-- url     : https://prove2.me/submissions/1ed97518-9d0b-4cd0-b78b-01e2fc1cc572

import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
import Definitions.hex_df.hex_1f.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ValDetFac
import Definitions.hex_37.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_IsValueAtValAtOfRegAt
import Definitions.hex_a0.hex_64.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_BlockDiagMinorNeZero
import Definitions.hex_53.hex_8c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SameOrbitTrans
import Definitions.hex_a7.hex_9e.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_StSing
import Theorems.hex_0e.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_omBundle_dualFrame
import Theorems.hex_1c.hex_a8.Thm_HeightCancellation_G_bdA
import Theorems.hex_30.hex_a1.Thm_HeightCancellation_G_bd_blk
import Theorems.hex_56.hex_ae.Thm_HeightCancellation_G_blk_apply
import Theorems.hex_fd.hex_73.Thm_HeightCancellation_G_bmul
import Theorems.hex_c0.hex_53.Thm_HeightCancellation_G_c3o
import Theorems.hex_38.hex_7f.Thm_HeightCancellation_G_c3w
import Theorems.hex_27.hex_6f.Thm_HeightCancellation_G_det_col
import Theorems.hex_ba.hex_9d.Thm_HeightCancellation_G_det_inv_ne
import Theorems.hex_b9.hex_05.Thm_HeightCancellation_G_det_rev
import Theorems.hex_ac.hex_a0.Thm_HeightCancellation_G_exists_adapt
import Theorems.hex_c2.hex_d0.Thm_HeightCancellation_G_flagO
import Theorems.hex_3f.hex_f2.Thm_HeightCancellation_G_flagW
import Theorems.hex_ed.hex_5e.Thm_HeightCancellation_G_frame_up
import Theorems.hex_07.hex_bc.Thm_HeightCancellation_G_om_blk
import Theorems.hex_95.hex_6e.Thm_HeightCancellation_G_rev_mul
import Theorems.hex_0a.hex_ec.Thm_HeightCancellation_G_tinv_mul
import Theorems.hex_c4.hex_cd.Thm_HeightCancellation_G_tinv_rev
import Theorems.hex_be.hex_90.Thm_HeightCancellation_G_tinv_tinv
import Theorems.hex_89.hex_c1.Thm_HeightCancellation_G_tri_blk
import Theorems.hex_13.hex_59.Thm_HeightCancellation_G_tri_rev
import Theorems.hex_56.hex_9b.Thm_HeightCancellation_G_val_inv
import Theorems.hex_8b.hex_da.Thm_HeightCancellation_G_w_blk
import Theorems.hex_43.hex_1c.Thm_HeightCancellation_c2
import Theorems.hex_ab.hex_80.Thm_HeightCancellation_c4
import Theorems.hex_b8.hex_8a.Thm_SquareStatements_Sing_c0
import Theorems.hex_ed.hex_8d.Thm_SquareStatements_Sing_c5
import Theorems.hex_b5.hex_b7.Thm_SquareStatements_Sing_stSing_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
section Blocks
variable {R : Type} [CommRing R] {p q : ℕ}
theorem IsBlockDiag.eq_fromBlocks {T : Matrix (Fin (p + q)) (Fin (p + q)) R} (h : IsBlockDiag p T) :
    T.submatrix (blockEquiv p q) (blockEquiv p q) = Matrix.fromBlocks (omBlock T) 0 0 (wBlock T) := by
  ext (a | a) (b | b)
  · rfl
  · exact h _ _ (by show ¬ ((a : ℕ) < _ ↔ q + (b : ℕ) < _); omega)
  · exact h _ _ (by show ¬ (q + (a : ℕ) < _ ↔ (b : ℕ) < _); omega)
  · rfl
end Blocks
end GlobalTheory.CompanionTheory.Ar.PB
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
section Blocks
variable {R : Type} [CommRing R] {p q : ℕ}
theorem IsBlockDiag.det_eq_blocks {T : Matrix (Fin (p + q)) (Fin (p + q)) R} (h : IsBlockDiag p T) :
    T.det = (omBlock T).det * (wBlock T).det := by
  rw [← Matrix.det_submatrix_equiv_self (blockEquiv p q), h.eq_fromBlocks, Matrix.det_fromBlocks_zero₂₁]
end Blocks
end GlobalTheory.CompanionTheory.Ar.PB
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder
section Generic
variable {R : Type} [CommRing R] {N : ℕ} {Ψ : Type}
variable {j : ℕ} {S : Type} [CommRing S]
theorem IsBlockDiag.mul {A B : Matrix (Fin N) (Fin N) R} (hA : IsBlockDiag j A) (hB : IsBlockDiag j B) :
    IsBlockDiag j (A * B) := fun a b h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases e : ((a : ℕ) < N - j ↔ (c : ℕ) < N - j)
  · rw [hB c b fun e' => h (e.trans e'), mul_zero]
  · rw [hA a c e, zero_mul]
end Generic
end GlobalTheory.CompanionTheory.Ar.PB
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
theorem c1 : C1 := by
  intro E _ _ _ H D l Xo c Y S K _ ι _ Φ _ y M 𝔐 tie 𝔐' Fl pr j z F τ ht hF hW hO
  obtain ⟨⟨v, hv⟩, hv'⟩ := omBundle_dualFrame 𝔐 τ _ hO
  obtain ⟨U, h, tU, dU, dh, vU⟩ := exists_adapt 𝔐'.tie.gen (𝔐'.all _) (frame_up ht (.inl τ) hW) (Fl.sub (.inl τ))
    (flagW ht hF τ)
  obtain ⟨U', h', tU', dU', dh', vU'⟩ := exists_adapt 𝔐'.tie.gen (𝔐'.all _) (frame_up ht (.inr τ) (hv' v hv))
    (Fl.sub (.inr τ)) (flagO ht hF τ hv)
  obtain ⟨bA, dA⟩ := bdA hF τ
  set A := ((F.T τ).map (algebraMap M.Ω Φ))⁻¹ * M.g τ with hA
  have dA' : (omBlock A).det ≠ 0 := fun h0 => dA (by rw [bA.det_eq_blocks, h0, zero_mul])
  have d1 : (h'.submatrix id Fin.rev).det ≠ 0 := det_col dh'
  refine ⟨blk (U'ᵀ⁻¹.submatrix Fin.rev Fin.rev) U, blk (h'.submatrix id Fin.rev)ᵀ⁻¹ h, bd_blk _ _,
    tri_blk (tri_rev tU' dU') tU, ?_, bd_blk _ _, ?_, fun a b => ?_⟩
  · rw [(bd_blk _ _).det_eq_blocks, om_blk, w_blk, det_rev]
    exact mul_ne_zero (det_inv_ne dU') dU
  · rw [(bd_blk _ _).det_eq_blocks, om_blk, w_blk]
    exact mul_ne_zero (det_inv_ne d1) dh
  · obtain ⟨a, rfl⟩ := (blockEquiv D.p D.q).surjective a
    obtain ⟨b, rfl⟩ := (blockEquiv D.p D.q).surjective b
    have e := congrFun (congrFun (bA.mul (bd_blk (U'ᵀ⁻¹.submatrix Fin.rev Fin.rev) U)).eq_fromBlocks a) b
    rw [Matrix.submatrix_apply, (bmul bA (bd_blk _ _)).1, (bmul bA (bd_blk _ _)).2, om_blk, w_blk] at e
    rw [blk_apply]
    show ValAt _ _ ((A * blk (U'ᵀ⁻¹.submatrix Fin.rev Fin.rev) U) (blockEquiv D.p D.q a) (blockEquiv D.p D.q b)) _
    rw [e]
    have z0 : ValAt 𝔐'.ξ z 0 0 := ⟨𝔐'.all _, 0, map_zero _, map_zero _⟩
    rcases a with a | a <;> rcases b with b | b
    · have e1 : omBlock A * U'ᵀ⁻¹.submatrix Fin.rev Fin.rev =
          (((omBlock A)ᵀ⁻¹.submatrix id Fin.rev * U').submatrix id Fin.rev)ᵀ⁻¹ := by
        have e2 : ((omBlock A)ᵀ⁻¹.submatrix id Fin.rev * U').submatrix id Fin.rev =
            (omBlock A)ᵀ⁻¹ * U'.submatrix Fin.rev Fin.rev := by
          have e3 : U' = (U'.submatrix Fin.rev id).submatrix Fin.rev id := by
            ext s t; simp
          conv_lhs => rw [e3, rev_mul]
          rfl
        rw [e2, tinv_mul, tinv_tinv dA', tinv_rev]
      rw [e1]
      exact (val_inv (A := (((omBlock A)ᵀ⁻¹.submatrix id Fin.rev * U').submatrix id Fin.rev)ᵀ)
        (h := (h'.submatrix id Fin.rev)ᵀ) (𝔐'.all _) (fun a b => vU' _ _) (by rwa [Matrix.det_transpose])).2 a b
    · exact z0
    · exact z0
    · exact vU a b
end HeightCancellation.G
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
theorem solution : SquareStatements.StSing := by
  exact SquareStatements.Sing.stSing_of SquareStatements.Sing.c0 HeightCancellation.G.c1 HeightCancellation.c2 SquareStatements.Sing.c5 HeightCancellation.G.c3w HeightCancellation.G.c3o HeightCancellation.c4
