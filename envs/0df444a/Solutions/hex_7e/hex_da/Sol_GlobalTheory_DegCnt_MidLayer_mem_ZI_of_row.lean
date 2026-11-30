-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.mem_ZI_of_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:31.688145+00:00
-- url     : https://prove2.me/submissions/ccbbac85-121b-4b78-870e-7d987a5aef23

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_98.hex_b5.Thm_GlobalTheory_DegCnt_MidLayer_isotropicMeet_le_jointSpan
import Theorems.hex_82.hex_b4.Thm_GlobalTheory_DegCnt_MidLayer_sub_mem_wSp
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_d4.Thm_Formalism_HermitianLatticeCounting_P_isotropicMeet_le_jointSpan
import Theorems.hex_46.hex_8f.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_left
import Theorems.hex_67.hex_0e.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_right
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_4c.hex_94.Thm_GlobalTheory_UnipStab_mem_R
import Theorems.hex_d3.hex_9b.Thm_GlobalTheory_UnipStab_mem_fixing
import Theorems.hex_8b.hex_7b.Thm_GlobalTheory_UnipStab_sub_mem_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution (hl : IsLift N.F N.F' N.Wt) (hw : wSp N.F N.F' = N.Wt ⊔ II N.F N.F')
    {s : V ≃ₗ[K] V} (hs : s ∈ N.R1) (h : ∀ a : Fin r, N.j ≤ a.val → row N a s = 0) : s ∈ N.ZI := by
  obtain ⟨hR, hfix⟩ := Subgroup.mem_inf.1 hs
  have hiso : ∀ x y : V, H.B (s x) (s y) = H.B x y := by
    have h1 := ((GlobalTheory.UnipStab.mem_R N s).1 hR).1
    unfold FlagD.InN at h1
    simpa using h1.1
  obtain ⟨hF, hF'⟩ := (GlobalTheory.UnipStab.mem_R N s).1 hR
  refine Subgroup.mem_inf.2 ⟨hs, (GlobalTheory.UnipStab.mem_fixing N _ s).2 fun u hu => ?_⟩
  have hu2 : u ∈ GlobalTheory.HermLat.perp H (V0 N.F N.F' ⊔ N.Ist) := hu
  have hu3 := (GlobalTheory.HermLat.mem_perp_iff H _ u).1 hu2
  have hX : s u - u ∈ N.F.X :=
    GlobalTheory.UnipStab.sub_mem_X hF (le_sup_of_le_left (Formalism.HermitianLatticeCounting.P.isotropicSpan_le_jointSpan_left N.F N.F')) hu2
  have hX' : s u - u ∈ N.F'.X :=
    GlobalTheory.UnipStab.sub_mem_X hF' (le_sup_of_le_left (Formalism.HermitianLatticeCounting.P.isotropicSpan_le_jointSpan_right N.F N.F')) hu2
  have hI : s u - u ∈ II N.F N.F' := Submodule.mem_inf.2 ⟨hX, hX'⟩
  have hW0 : s u - u ∈ GlobalTheory.HermLat.perp H (V0 N.F N.F') := sub_mem_wSp N hs u
  have hdW : s u - u ∈ N.Wt := by
    show s u - u ∈ GlobalTheory.HermLat.perp H (V0 N.F N.F' ⊔ N.Ist)
    rw [GlobalTheory.HermLat.mem_perp_iff]
    have hle : V0 N.F N.F' ⊔ N.Ist ≤ LinearMap.ker (H.B (s u - u)) := by
      refine sup_le (fun x hx => ?_) ?_
      · rw [LinearMap.mem_ker]
        exact (GlobalTheory.HermLat.mem_perp_iff H _ _).1 hW0 x hx
      · rw [NF.Ist, Submodule.span_le]
        rintro _ ⟨b, hb, rfl⟩
        have hi : s (N.ist b) - N.ist b ∈ II N.F N.F' := by
          have := h b hb
          unfold row at this
          rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
        have hsi : s (s (N.ist b) - N.ist b) = s (N.ist b) - N.ist b :=
          (GlobalTheory.UnipStab.mem_fixing N _ s).1 hfix _ (isotropicMeet_le_jointSpan N.F N.F' hi)
        have hui : H.B u (s (N.ist b) - N.ist b) = 0 :=
          hu3 _ (Submodule.mem_sup_left (isotropicMeet_le_jointSpan N.F N.F' hi))
        have e2 : H.B (s u) (N.ist b) = H.B u (N.ist b) := by
          have e1 : N.ist b = s (N.ist b) - (s (N.ist b) - N.ist b) := by abel
          have e3 : H.B (s u) (s (N.ist b) - N.ist b) = 0 := by
            rw [← hsi, hiso, hui]
          calc H.B (s u) (N.ist b) = H.B (s u) (s (N.ist b) - (s (N.ist b) - N.ist b)) := by rw [← e1]
            _ = H.B u (N.ist b) := by rw [map_sub, e3, sub_zero, hiso]
        show H.B (s u - u) (N.ist b) = 0
        rw [map_sub, LinearMap.sub_apply, e2, sub_self]
    exact fun x hx => hle hx
  have hl' := hl
  unfold IsLift at hl'
  have hmem : s u - u ∈ N.Wt ⊓ II N.F N.F' := Submodule.mem_inf.2 ⟨hdW, hI⟩
  rw [hl'.2.1] at hmem
  exact sub_eq_zero.1 ((Submodule.mem_bot K).1 hmem)
end GlobalTheory.DegCnt.MidLayer
