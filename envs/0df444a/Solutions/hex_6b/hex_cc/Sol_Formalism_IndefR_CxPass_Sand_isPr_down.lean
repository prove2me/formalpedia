-- Prove2me | solution 1 for Formalism.IndefR.CxPass.Sand.isPr_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:23:22.37615+00:00
-- url     : https://prove2.me/submissions/a2b08ce3-37f7-4652-96a3-d9b25964a514

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Theorems.hex_73.hex_60.Thm_Formalism_IndefR_CxPass_Sand_IsPr_unique
import Theorems.hex_f2.hex_59.Thm_Formalism_IndefR_CxPass_Sand_IsPr_mono
import Theorems.hex_c7.hex_3e.Thm_Formalism_IndefR_CxPass_Sand_aniso
import Theorems.hex_2b.hex_2c.Thm_Formalism_IndefR_CxPass_Sand_W_le
import Theorems.hex_6b.hex_38.Thm_Formalism_IndefR_CxPass_Sand_mem_WP
import Theorems.hex_46.hex_6f.Thm_Formalism_IndefR_CxPass_Sand_isPr_e
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_a2.hex_eb.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_aniso
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_d9.hex_f0.Thm_Formalism_L2_DIV_CSD_lvlIdem_mulVec_of_mem
import Theorems.hex_7c.hex_fd.Thm_Formalism_L2_DIV_level_part_spec
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_7d.hex_f0.Thm_Formalism_L2_NCov_W_le
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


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
theorem _root_.solution {u p : Fin B.S.dim → K} (h : IsPr B.S.H (Wl B (Lvl.full X) Z) u p)
    (hu : u ∈ B.S.lvlPart B.r P ψ) : IsPr B.S.H (Wl B ⟨X, P, ψ⟩ Z) u p := by
  have hH := aniso hv0 (hOk.hpos v0)
  have he := isPr_e B hv0 hOk hX Z hZ P ψ h
  rw [B.S.lvlIdem_mulVec_of_mem B.r P ψ u hu] at he
  have hep : B.S.gaMat B.r (lvlIdem P ψ) *ᵥ p = p := (h.unique hH he).symm
  have hpl : p ∈ B.S.lvlPart B.r P ψ := by
    rw [← level_part_spec K B.S G B.r P ψ]
    exact ⟨p, hep⟩
  exact h.mono (W_le B hX Z P ψ) (mem_WP B hX Z P ψ h.1 hpl)
end Formalism.IndefR.CxPass.Sand
