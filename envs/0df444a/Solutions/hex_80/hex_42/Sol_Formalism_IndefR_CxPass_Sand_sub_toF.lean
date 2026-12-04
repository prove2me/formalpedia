-- Prove2me | solution 1 for Formalism.IndefR.CxPass.Sand.sub_toF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:40:14.097408+00:00
-- url     : https://prove2.me/submissions/d300e4f0-faa2-4491-9a3b-60ebf345dc0d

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
import Theorems.hex_c7.hex_3e.Thm_Formalism_IndefR_CxPass_Sand_aniso
import Theorems.hex_5d.hex_ab.Thm_Formalism_IndefR_CxPass_Sand_toF_eq
import Theorems.hex_01.hex_39.Thm_Formalism_IndefR_CxPass_Sand_isPr_Phi
import Theorems.hex_46.hex_d3.Thm_Formalism_IndefR_CxPass_Sand_range_vE_full
import Theorems.hex_1b.hex_77.Thm_Formalism_IndefR_CxPass_Sand_range_vE_lvl
import Theorems.hex_6b.hex_cc.Thm_Formalism_IndefR_CxPass_Sand_isPr_down
import Theorems.hex_a2.hex_eb.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_aniso
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution : ∀ f ∈ B.Mt ⟨X, P, ψ⟩, ∃ f' ∈ B.Mt (Lvl.full X),
    B.toF ⟨X, P, ψ⟩ Z ((B.Pq ⟨X, P, ψ⟩ Z).mulVec f) = B.toF (Lvl.full X) Z ((B.Pq (Lvl.full X) Z).mulVec f') := by
  intro f hf
  have hH := aniso hv0 (hOk.hpos v0)
  have hfN : B.vE ⟨X, P, ψ⟩ *ᵥ f ∈ B.S.nabLat := hf
  have hmem := (range_vE_lvl B hX P ψ).le (⟨f, rfl⟩ : B.vE ⟨X, P, ψ⟩ *ᵥ f ∈ LinearMap.range (B.vE ⟨X, P, ψ⟩).mulVecLin)
  have hu : B.vE ⟨X, P, ψ⟩ *ᵥ f ∈ LinearMap.range (B.vE (Lvl.full X)).mulVecLin := by
    rw [range_vE_full]
    exact hmem.1
  obtain ⟨f', hf'⟩ := hu
  rw [Matrix.mulVecLin_apply] at hf'
  refine ⟨f', ?_, ?_⟩
  · show B.vE (Lvl.full X) *ᵥ f' ∈ B.S.nabLat
    rw [hf']
    exact hfN
  · rw [toF_eq, toF_eq]
    refine congrArg B.S.basis.equivFun.symm ?_
    have h0 := isPr_Phi B hv0 hOk (Lvl.full X) hX Z f'
    rw [hf'] at h0
    have hP := isPr_Phi B hv0 hOk ⟨X, P, ψ⟩ hX Z f
    exact hP.unique hH (isPr_down B hv0 hOk hX Z hZ P ψ h0 hmem.2)
end Formalism.IndefR.CxPass.Sand
