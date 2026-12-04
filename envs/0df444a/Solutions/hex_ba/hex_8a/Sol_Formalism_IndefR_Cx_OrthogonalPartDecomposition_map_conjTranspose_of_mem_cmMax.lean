-- Prove2me | solution 1 for Formalism.IndefR.Cx.OrthogonalPartDecomposition.map_conjTranspose_of_mem_cmMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:25:55.807081+00:00
-- url     : https://prove2.me/submissions/e9920f0f-8b7c-4d1f-a664-f7511dc079a1

import Mathlib
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Definitions.hex_ac.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutPO
import Theorems.hex_fb.hex_07.Thm_Formalism_DivisionValues_ConjugateWeightGram_isCMSub_cmMax
import Theorems.hex_55.hex_b7.Thm_P2M_Formalism_L2_DIV_map_conjTranspose__e871e98cff26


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
theorem _root_.solution {n d : ℕ} (σ : K →+* ℂ) (E : Matrix (Fin n) (Fin d) K) (hE : ∀ i a, E i a ∈ cmMax K) :
    (Eᴴ).map σ = (E.map σ)ᴴ :=
  map_conjTranspose' σ E fun i a => ConjugateWeightGram.isCMSub_cmMax σ _ (hE i a)
end Formalism.IndefR.Cx.OrthogonalPartDecomposition
