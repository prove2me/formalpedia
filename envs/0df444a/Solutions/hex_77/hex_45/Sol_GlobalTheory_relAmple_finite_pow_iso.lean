-- Prove2me | solution 1 for GlobalTheory.relAmple_finite_pow_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:42:40.634476+00:00
-- url     : https://prove2.me/submissions/93db72a8-05e8-454e-bdb3-055685d2d3e7

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Theorems.hex_aa.hex_6b.Thm_GlobalTheory_FiniteAmple_isAmpleLB_of_pull
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_FiniteAmple_lbIso_pull_pull
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_IsAmpleLB_of_lbIso
import Theorems.hex_15.hex_04.Thm_GlobalTheory_IsAmpleLB_pull_of_isFinite
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_IsGenerated_of_lbIso
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_isAmpleLB_congr
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_lbIso_lbPow_pull
import Theorems.hex_d1.hex_6a.Thm_GlobalTheory_relAmple_iff_isAmpleLB
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_relAmple_of_isAmpleLB
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory
theorem _root_.solution : ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (A B : Over S) [GrpObj A] [GrpObj B]
    (ψ : A ⟶ B) (M : LB B.left) (n : ℕ), 0 < n → IsAbelianScheme A → IsAbelianScheme B → M.IsLB →
    IsFinite ψ.left → (Out.RelAmple B M → Out.RelAmple A (M.pull ψ.left)) ∧
      (Out.RelAmple B (lbPow M n) ↔ Out.RelAmple B M) ∧
      (Flat ψ.left → Surjective ψ.left → Out.RelAmple A (M.pull ψ.left) → Out.RelAmple B M) ∧
      ∀ M' : LB B.left, M'.IsLB → LBIso M M' → Out.RelAmple B M → Out.RelAmple B M' := by
  intro S _ A B _ _ ψ M n hn hA hB hM hψ
  have := hA.proper
  have := hB.proper
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have pre : ∀ U : S.Opens, A.hom ⁻¹ᵁ U = ψ.left ⁻¹ᵁ (B.hom ⁻¹ᵁ U) := fun U => by
    rw [← Over.w ψ, Scheme.Hom.comp_preimage]
  have cmp : ∀ V : B.left.Opens, IsAmpleLB ((M.pull ψ.left).pull (ψ.left ⁻¹ᵁ V).ι) ↔
      IsAmpleLB ((M.pull V.ι).pull (ψ.left ∣_ V)) := fun V =>
    isAmpleLB_congr (LB.isLB_pull (LB.isLB_pull hM _) _) (LB.isLB_pull (LB.isLB_pull hM _) _)
      (FiniteAmple.lbIso_pull_pull _ hM (morphismRestrict_ι ψ.left V).symm)
  rw [relAmple_iff_isAmpleLB B hM, relAmple_iff_isAmpleLB B (isLB_lbPow hM n),
    relAmple_iff_isAmpleLB A (LB.isLB_pull hM _)]
  refine ⟨fun h U hU => ?_, forall₂_congr fun U hU => ?_, fun _ _ h U hU => ?_, fun M' hM' H h => ?_⟩
  · rw [pre, cmp]
    exact (h U hU).pull_of_isFinite _
  · exact (isAmpleLB_congr (isLB_lbPow (LB.isLB_pull hM _) n) (LB.isLB_pull (isLB_lbPow hM n) _)
      (lbIso_lbPow_pull hM _ n)).symm.trans (isAmpleLB_pow_iff (LB.isLB_pull hM _) hn)
  · have h' := h U hU
    rw [pre, cmp] at h'
    have : Surjective (ψ.left ∣_ B.hom ⁻¹ᵁ U) := IsZariskiLocalAtTarget.restrict (P := @Surjective) ‹_› _
    exact FiniteAmple.isAmpleLB_of_pull _ (LB.isLB_pull hM _) h'
  · exact relAmple_of_isAmpleLB B hM' fun U hU => (h U hU).of_lbIso (LB.isLB_pull hM' _)
      (LBIso.chartPull (GlobalTheory.chartPullPull M' _) (GlobalTheory.chartPullPull M _) H.symm)
end GlobalTheory
