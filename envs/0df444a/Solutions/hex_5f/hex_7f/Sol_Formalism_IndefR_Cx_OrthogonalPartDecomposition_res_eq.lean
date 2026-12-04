-- Prove2me | solution 1 for Formalism.IndefR.Cx.OrthogonalPartDecomposition.res_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:28:11.767027+00:00
-- url     : https://prove2.me/submissions/aea8510e-e3a2-44c6-9f3e-bae5dea755b7

import Mathlib
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Definitions.hex_ac.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutPO
import Theorems.hex_1a.hex_5b.Thm_Formalism_L2_DIV_BlockDat_blockProd_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting Formalism.IndefR.Cx.EigenprojectionMatrices
open Formalism.IndefR.Cx.OrthogonalPartDecomposition
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} {Z : Submodule K B.S.Forms}
namespace Formalism.IndefR.Cx.OrthogonalPartDecomposition
theorem _root_.solution {Xg : Finset (G → K)} {Sg Sg' : Pl0 → K[X]} (h : Sg ∈ B.resSet Xg) (h' : Sg' ∈ B.resSet Xg)
    {x : B.Pl × ℕ → K} (hx : B.HasRes Sg x) (hx' : B.HasRes Sg' x) : Sg = Sg' := by
  funext P0
  by_cases hP : P0 ∈ Set.range B.pl
  · obtain ⟨P, rfl⟩ := hP
    exact mul_right_cancel₀ (B.blockProd_ne_zero P) ((hx P).symm.trans (hx' P))
  · rw [h.1 P0 hP, h'.1 P0 hP]
end Formalism.IndefR.Cx.OrthogonalPartDecomposition
