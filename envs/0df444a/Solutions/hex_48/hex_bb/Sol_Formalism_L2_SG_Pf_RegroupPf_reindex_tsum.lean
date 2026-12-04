-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.reindex_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:06:16.833159+00:00
-- url     : https://prove2.me/submissions/90e28922-b511-44c4-acba-5e342222e45b

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
variable {G : Type*} [Group G] {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (Γ S : Subgroup G) (D : Set G) (hD : Formalism.L2.SG.FoldBound.IsRightTransversal Γ S D)
    {I : Type*} (p : I → G) (hp : ∀ i, p i ∈ Γ) (hinj : ∀ i j, (p i)⁻¹ * p j ∈ S → i = j)
    (F : G → M) (hF : ∀ s ∈ S, ∀ γ, F (s * γ) = F γ) (hcov : ∀ γ ∈ Γ, F γ ≠ 0 → ∃ i, γ * p i ∈ S) :
    ∑' δ : D, F δ = ∑' i, F (p i)⁻¹ := by
  obtain ⟨hDΓ, hU⟩ := hD
  have hex : ∀ i, ∃ q : S × D, ((q.1 : G) * (q.2 : G)) = (p i)⁻¹ :=
    fun i => (hU _ (Γ.inv_mem (hp i))).exists
  choose q hq using hex
  have hFq : ∀ i, F ((q i).2 : G) = F (p i)⁻¹ := by
    intro i
    rw [← hq i, hF _ (q i).1.2]
  have hinjq : Function.Injective (fun i => (q i).2) := by
    intro i j hij
    apply hinj
    have hd : ((q i).2 : G) = ((q j).2 : G) := congrArg Subtype.val hij
    have ej' : p j = (((q j).1 : G) * ((q j).2 : G))⁻¹ := by rw [hq j, inv_inv]
    have e3 : (p i)⁻¹ * p j = ((q i).1 : G) * ((q j).1 : G)⁻¹ := by
      rw [← hq i, ej', hd]
      group
    rw [e3]
    exact S.mul_mem (q i).1.2 (S.inv_mem (q j).1.2)
  have hsupp : Function.support (fun δ : D => F δ) ⊆ Set.range (fun i => (q i).2) := by
    intro δ hδ
    obtain ⟨i, hi⟩ := hcov δ (hDΓ δ.2) hδ
    refine ⟨i, ?_⟩
    have huq := (hU _ (Γ.inv_mem (hp i))).unique (y₁ := q i)
      (y₂ := ((⟨(δ * p i)⁻¹, S.inv_mem hi⟩ : S), δ)) (hq i) (by
        show (δ * p i)⁻¹ * (δ : G) = (p i)⁻¹
        group)
    exact congrArg Prod.snd huq
  calc ∑' δ : D, F δ = ∑' i, F ((q i).2 : G) := (Function.Injective.tsum_eq hinjq hsupp).symm
    _ = ∑' i, F (p i)⁻¹ := tsum_congr hFq
end Formalism.L2.SG.Pf.RegroupPf
