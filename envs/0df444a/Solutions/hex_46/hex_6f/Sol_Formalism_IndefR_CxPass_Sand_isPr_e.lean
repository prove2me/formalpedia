-- Prove2me | solution 1 for Formalism.IndefR.CxPass.Sand.isPr_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:14:05.637482+00:00
-- url     : https://prove2.me/submissions/b909d085-ad60-4df2-acce-9cec14fa0267

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Theorems.hex_9c.hex_90.Thm_Formalism_IndefR_CxPass_Sand_gaMat_mem
import Theorems.hex_01.hex_54.Thm_Formalism_IndefR_CxPass_Sand_actMat_alt
import Theorems.hex_32.hex_5a.Thm_Formalism_L2_DIV_group_action_matrix_adjoint
import Theorems.hex_4a.hex_5c.Thm_Formalism_L2_DIV_level_idempotent_spec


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
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.Sand
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (hOk : B.Ok s)
  {X : Finset (G → K)} (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (Z : Submodule K B.S.Forms)
  (hZ : ∀ g : G, Z ≤ Z.comap (B.r g)) (P : Subgroup G) (ψ : P →* Kˣ)
include hv0 hOk hX hZ
namespace Formalism.IndefR.CxPass.Sand
theorem _root_.solution {u p : Fin B.S.dim → K} (h : IsPr B.S.H (Wl B (Lvl.full X) Z) u p) :
    IsPr B.S.H (Wl B (Lvl.full X) Z) (B.S.gaMat B.r (lvlIdem P ψ) *ᵥ u)
      (B.S.gaMat B.r (lvlIdem P ψ) *ᵥ p) := by
  have hst : ∀ x ∈ Wl B (Lvl.full X) Z, B.S.gaMat B.r (lvlIdem P ψ) *ᵥ x ∈ Wl B (Lvl.full X) Z :=
    fun x hx => gaMat_mem B (actMat_alt B hX hZ) (lvlIdem P ψ) hx
  refine h.map hst hst ?_
  have h1 := group_action_matrix_adjoint K B.S G B.r hOk.act (lvlIdem P ψ)
  rw [(level_idempotent_spec K v0 hv0 G P ψ).1.selfAdj] at h1
  exact h1.symm
end Formalism.IndefR.CxPass.Sand
