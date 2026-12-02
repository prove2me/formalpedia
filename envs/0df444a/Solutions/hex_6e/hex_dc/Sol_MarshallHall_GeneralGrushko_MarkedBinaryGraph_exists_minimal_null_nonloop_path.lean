-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.MarkedBinaryGraph.exists_minimal_null_nonloop_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:26:58.180273+00:00
-- url     : https://prove2.me/submissions/ab0339bd-6c12-4700-ba28-b827aca2a155

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_fc.hex_90.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_exists_null_nonloop_path
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
namespace MarshallHall.GeneralGrushko.MarkedBinaryGraph
theorem _root_.solution [Fintype V]
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected)
    (hcard : 1 < Fintype.card V) :
    ∃ v : V, v ≠ M.base ∧
      ∃ p : @Path (Symmetrify V) _ M.base v,
        M.labeling.symmPathRead p = 1 ∧
        ∀ q : @Path (Symmetrify V) _ M.base v,
          M.labeling.symmPathRead q = 1 → ¬ q.length < p.length := by
  classical
  let good : ℕ → Prop := fun n =>
    ∃ v : V, v ≠ M.base ∧
      ∃ p : @Path (Symmetrify V) _ M.base v,
        p.length = n ∧ M.labeling.symmPathRead p = 1
  obtain ⟨v₀, hv₀, p₀, hp₀⟩ :=
    M.exists_null_nonloop_path hgen hconn hcard
  have hgood : ∃ n, good n := by
    refine ⟨p₀.length, v₀, hv₀, p₀, rfl, hp₀⟩
  obtain ⟨v, hv, p, hplen, hpread⟩ := by
    simpa [good] using Nat.find_spec hgood
  refine ⟨v, hv, p, hpread, ?_⟩
  intro q hq hlt
  have hlt' : q.length < Nat.find hgood := by
    rw [← hplen]
    exact hlt
  have hnot : ¬ good q.length := Nat.find_min hgood hlt'
  apply hnot
  exact ⟨v, hv, q, rfl, hq⟩
end MarshallHall.GeneralGrushko.MarkedBinaryGraph
