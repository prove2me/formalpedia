-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.h_LamStd_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:59.89229+00:00
-- url     : https://prove2.me/submissions/51e5a8de-111f-4545-a00e-d2bdae4de736

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_c0.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_h_sum_left
import Theorems.hex_3c.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_h_sub_left
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable (Fr : FrameD H r)
variable {Fr} {L : Submodule M.L.O (H.Wb Fr.f)}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hL : Fr.IsInner L) {v : V} (hv : v ∈ Fr.LamStd L) (b : Fin (r + 1)) :
    H.h v (Fr.f b) ∈ M.L.O := by
  unfold FrameD.LamStd at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨_, h2, w, hw, hwL⟩ := hv
    rcases Fin.eq_castSucc_or_eq_last b with ⟨a, rfl⟩ | rfl
    · exact h2 a
    · obtain ⟨xz, hxz, hxL, _⟩ := hL.2.2
      have h3 := (hL.2.1 w).1 hwL xz hxL
      rw [hw, hxz] at h3
      have e : H.h (Fr.prF v) Fr.z = H.h v Fr.z := by
        unfold FrameD.prF
        rw [h_sub_left, h_sub_left, h_sum_left, h_sum_left]
        have z1 : ∑ i, H.h v (Fr.es i) * H.h (Fr.e i) Fr.z = 0 :=
          Finset.sum_eq_zero (fun i _ => by
            rw [show H.h (Fr.e i) Fr.z = 0 from Fr.h_iso _ _ (Or.inl (Fin.castSucc_lt_last i).ne), mul_zero])
        have z2 : ∑ i, H.h v (Fr.e i) * H.h (Fr.es i) Fr.z = 0 :=
          Finset.sum_eq_zero (fun i _ => by rw [show H.h (Fr.es i) Fr.z = 0 from Fr.h_sz i, mul_zero])
        rw [z1, z2]; ring
      rw [e] at h3
      exact h3
  | zero => rw [H.h_zero_left]; exact M.L.O.zero_mem
  | add x y _ _ hx hy => rw [H.h_add_left]; exact M.L.O.add_mem hx hy
  | smul c x _ hx =>
    have : H.h (c • x) (Fr.f b) = (c : E) * H.h x (Fr.f b) := H.h_smul_left (c : E) x _
    rw [this]; exact M.L.O.mul_mem c.2 hx
end Formalism.MainNotions.BridgeLemma
