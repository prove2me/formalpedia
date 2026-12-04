-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.exists_toF_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:10.817321+00:00
-- url     : https://prove2.me/submissions/1aa5a54d-9817-43a5-8ee8-9f5a403a3619

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_DIV_BlockDat_exists_vE_of_fix
import Theorems.hex_be.hex_db.Thm_Formalism_L2_DIV_BlockDat_exists_zE
import Theorems.hex_88.hex_18.Thm_Formalism_L2_DIV_BlockDat_goodF_stable
import Theorems.hex_d5.hex_48.Thm_Formalism_L2_DIV_BlockDat_good_part_coordinates_good_eq_top
import Theorems.hex_1f.hex_f2.Thm_Formalism_L2_DIV_BlockDat_mem_goodF
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff
import Theorems.hex_54.hex_bb.Thm_Formalism_L2_DIV_BlockDat_toF_apply
import Theorems.hex_f7.hex_00.Thm_Formalism_L2_DIV_BlockDat_zE_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (hrow : B.Ok s)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (Z : Submodule K B.S.Forms) (hZg : ∀ g, Z ≤ Z.comap (B.r g))
    (g : G) (x : Fin (B.dZ ⟨X, ⊥, 1⟩ Z) → K) :
    ∃ y, B.toF ⟨X, ⊥, 1⟩ Z y = B.r g (B.toF ⟨X, ⊥, 1⟩ Z x) := by
  have h1 : B.toF ⟨X, ⊥, 1⟩ Z x ∈ B.goodF X := by
    have : B.zE ⟨X, ⊥, 1⟩ Z *ᵥ x ∈ B.inV0 ⟨X, ⊥, 1⟩ (B.goodF X) := by
      rw [B.good_part_coordinates_good_eq_top ⟨X, ⊥, 1⟩ hv0 hX]; trivial
    rw [B.mem_goodPart_iff] at this
    exact this
  have h2 : B.r g (B.toF ⟨X, ⊥, 1⟩ Z x) ∈ B.goodF X := (B.goodF_stable hv0 hrow hX).2 g h1
  have h3 : B.toF ⟨X, ⊥, 1⟩ Z x ∈ Z := by
    have := B.zE_mem ⟨X, ⊥, 1⟩ Z x
    rw [BlockDat.Z0, B.mem_goodPart_iff] at this
    exact this
  have h4 : B.r g (B.toF ⟨X, ⊥, 1⟩ Z x) ∈ Z := hZg g h3
  obtain ⟨u, hu⟩ := B.exists_vE_of_fix ⟨X, ⊥, 1⟩ ((B.mem_goodF hv0 hX _).1 h2)
  have hu0 : u ∈ B.Z0 ⟨X, ⊥, 1⟩ Z := by rw [BlockDat.Z0, B.mem_goodPart_iff, hu]; exact h4
  obtain ⟨y, hy⟩ := B.exists_zE ⟨X, ⊥, 1⟩ Z hu0
  exact ⟨y, by rw [BlockDat.toF_apply, hy, hu]⟩
end Formalism.IndefR.CxPass.In
