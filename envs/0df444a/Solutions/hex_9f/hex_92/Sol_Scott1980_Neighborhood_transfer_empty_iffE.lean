-- Prove2me | solution 1 for Scott1980.Neighborhood.transfer_empty_iffE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:15:58.3233+00:00
-- url     : https://prove2.me/submissions/e5cf43e7-6775-4821-aa53-32efbab2567c

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
import Theorems.hex_67.hex_af.Thm_Scott1980_Neighborhood_atomE_invariant
import Theorems.hex_e3.hex_ba.Thm_Scott1980_Neighborhood_atomE_eq_genAtom
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans
import Theorems.hex_1f.hex_19.Thm_Scott1980_Neighborhood_transfer_dir


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution {cs : List (ℕ × Bool)} {n : ℕ} (hn : ∀ p ∈ cs, p.1 < n) :
    {x ∈ Δ | ∀ p ∈ cs, (p.2 = true ↔ x ∈ X p.1)}.Nonempty ↔
      {y ∈ E.master | ∀ p ∈ cs, (p.2 = true ↔ y ∈ YseqE E split X Δ p.1)}.Nonempty := by
  have hcore : ∀ δ n, genAtom X Δ δ n = ∅ ↔ genAtom (YseqE E split X Δ) E.master δ n = ∅ :=
    fun δ n => (atomE_invariant E split X Δ hΔ hEmne hsplit n).1 δ
      |>.trans (by rw [atomE_eq_genAtom E split X Δ hΔ hEmne hsplit])
  have hcore' : ∀ δ n, genAtom (YseqE E split X Δ) E.master δ n = ∅ ↔ genAtom X Δ δ n = ∅ :=
    fun δ n => (hcore δ n).symm
  exact ⟨transfer_dir X Δ (YseqE E split X Δ) E.master hcore hn,
    transfer_dir (YseqE E split X Δ) E.master X Δ hcore' hn⟩
end Scott1980.Neighborhood
