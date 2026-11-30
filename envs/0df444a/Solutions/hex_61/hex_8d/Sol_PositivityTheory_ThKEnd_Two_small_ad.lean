-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.small_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:32:31.435137+00:00
-- url     : https://prove2.me/submissions/ce27ceca-9a4a-4f5f-8233-cc37607b9378

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Theorems.hex_1d.hex_3d.Thm_PositivityTheory_ThKEnd_Two_nonarch_finiteAdeleRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_35.hex_d9.Thm_GroundTheory_Global_exists_isCompact_forall_exists_sub_mem
import Theorems.hex_98.hex_b7.Thm_GroundTheory_Global_isOpen_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (U : Set (FiniteAdeleRing (𝓞 K) K)) (hU : U ∈ 𝓝 0) : ∃ L : AddSubgroup (FiniteAdeleRing (𝓞 K) K),
    IsOpen (L : Set (FiniteAdeleRing (𝓞 K) K)) ∧ IsCompact (L : Set (FiniteAdeleRing (𝓞 K) K)) ∧
      (L : Set (FiniteAdeleRing (𝓞 K) K)) ⊆ U ∧ ∃ D : ℝ, ∀ x : AdeleRing (𝓞 K) K, ∃ ξ : K,
        ‖pI K (algebraMap K _ ξ + x)‖ ≤ D ∧ pF K (algebraMap K _ ξ + x) ∈ L := by
  obtain ⟨V, hV⟩ := (nonarch_finiteAdeleRing K).is_nonarchimedean U hU
  let O := (integralFiniteAdeles (𝓞 K) K).toAddSubgroup
  have hO : IsCompact (O : Set (FiniteAdeleRing (𝓞 K) K)) := isCompact_integralFiniteAdeles K
  have : CompactSpace O := isCompact_iff_compactSpace.1 hO
  have ho : IsOpen ((V.toAddSubgroup ⊓ O : AddSubgroup _) : Set (FiniteAdeleRing (𝓞 K) K)) :=
    V.isOpen.inter isOpen_integralFiniteAdeles
  have := (V.toAddSubgroup.addSubgroupOf O).quotient_finite_of_isOpen (V.isOpen.preimage continuous_subtype_val)
  have hi : (V.toAddSubgroup.addSubgroupOf O).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  obtain ⟨C, hC, hx⟩ := exists_isCompact_forall_exists_sub_mem K
  obtain ⟨D, hD⟩ := IsCompact.exists_bound_of_continuousOn (f := fun z : (w : InfinitePlace K) → w.Completion => z) hC continuousOn_id
  set M := (V.toAddSubgroup.addSubgroupOf O).index
  refine ⟨V.toAddSubgroup ⊓ O, ho, hO.of_isClosed_subset (AddSubgroup.isClosed_of_isOpen _ ho) inf_le_right,
    fun x hx => hV hx.1, M * D, fun x => ?_⟩
  obtain ⟨k, h1, h2⟩ := hx (algebraMap K _ (M : K)⁻¹ * x)
  have e : algebraMap K _ (-(M * k)) + x = M • (algebraMap K (AdeleRing (𝓞 K) K) (M : K)⁻¹ * x - algebraMap K _ k) := by
    rw [nsmul_eq_mul, ← map_natCast (algebraMap K (AdeleRing (𝓞 K) K)), mul_sub, ← mul_assoc, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hi), map_one, one_mul, map_neg, neg_add_eq_sub]
  refine ⟨-(M * k), ?_, ?_⟩
  · rw [e, map_nsmul]
    exact (norm_nsmul_le).trans (mul_le_mul_of_nonneg_left (hD _ h1) M.cast_nonneg)
  · rw [e, map_nsmul]
    exact ⟨AddSubgroup.nsmul_index_mem (V.toAddSubgroup.addSubgroupOf O) ⟨_, h2⟩, O.nsmul_mem h2 _⟩
end PositivityTheory.ThKEnd.Two
