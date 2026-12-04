-- Prove2me | solution 1 for Formalism.IndefR.CxPass.Sand.mem_WP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:24:41.053989+00:00
-- url     : https://prove2.me/submissions/795fe75e-46ee-4e5a-8484-74aa4193bc5e

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Theorems.hex_46.hex_d3.Thm_Formalism_IndefR_CxPass_Sand_range_vE_full
import Theorems.hex_1b.hex_77.Thm_Formalism_IndefR_CxPass_Sand_range_vE_lvl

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
include hX
namespace Formalism.IndefR.CxPass.Sand
theorem _root_.solution {p : Fin B.S.dim → K} (h : p ∈ Wl B (Lvl.full X) Z) (hp : p ∈ B.S.lvlPart B.r P ψ) :
    p ∈ Wl B ⟨X, P, ψ⟩ Z := by
  unfold Wl at h ⊢
  rw [range_vE_lvl B hX P ψ]
  rw [range_vE_full B X] at h
  exact ⟨h.1, h.2, hp⟩
end Formalism.IndefR.CxPass.Sand
