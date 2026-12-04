-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.mem_ker_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:06.161399+00:00
-- url     : https://prove2.me/submissions/a6862dca-2d24-4ffe-bcb9-3043f8ccde83

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (hZ : R.LRatZ F) (i : Fin D.R.m) (t : T) (w : (R.HV i t).H)
    (hw : ∀ f ∈ (R.toCx F).zs.Zl i t, inner ℂ (R.jV i t f) w = 0) : w ∈ LinearMap.ker (R.thG i t) := by
  have h1 := hZ.2 i t
  rw [← LinearMap.orthogonal_ker] at h1
  have h2 : (show (R.toCx F).FLC i t from Tw.mk (twAt D.what₂.embLL A.v0) w) ∈ (LinearMap.ker ((R.toCx F).θ' i t))ᗮᗮ := by
    rw [← h1]
    intro u hu
    have hle : Submodule.span ℂ ((R.toCx F).jL i t '' ((R.toCx F).Zl i t : Set _)) ≤
        (Submodule.span ℂ {(show (R.toCx F).FLC i t from Tw.mk (twAt D.what₂.embLL A.v0) w)})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      show cj (twAt D.what₂.embLL A.v0) (inner ℂ (R.jV i t f) w) = 0
      rw [hw f hf, map_zero]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hu)
  rw [Submodule.orthogonal_orthogonal] at h2
  exact h2
end GlobalTheory.Mem.LiftForms
