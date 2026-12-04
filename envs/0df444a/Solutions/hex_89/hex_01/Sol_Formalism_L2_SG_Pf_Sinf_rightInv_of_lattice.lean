-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Sinf.rightInv_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:17:58.2645+00:00
-- url     : https://prove2.me/submissions/d8053065-58ab-4574-8c83-736dc6706d41

import Mathlib
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_a0.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsMulRightInvariantOfLattice
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfSteps
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Theorems.hex_7f.hex_ba.Thm_Formalism_L2_SG_CovariantRepresentation_haar_map_mul_right_of_lattice
import Theorems.hex_2b.hex_9d.Thm_Formalism_L2_SG_Pf_haarOnSet_isHaar
import Theorems.hex_5e.hex_ed.Thm_Formalism_L2_SG_Pf_map_comap_subgroup
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped ENNReal Pointwise
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Sinf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
namespace Formalism.L2.SG.Pf.Sinf
theorem _root_.solution (N : Subgroup G) (hN : IsClosed (N : Set G)) (μ : Measure G) (hσ : SigmaFinite μ)
    (h0 : μ ≠ 0) (hc : μ (N : Set G)ᶜ = 0) (hinv : ∀ s ∈ N, μ.map (fun x => s * x) = μ)
    (Γ : Subgroup G) (hΓN : Γ ≤ N) (hΓc : (Γ : Set G).Countable) [DiscreteTopology Γ]
    (C : Set G) (hC : IsCompact C) (hcov : ∀ x ∈ N, ∃ s ∈ Γ, ∃ c ∈ C, x = s * c) :
    ∀ t ∈ N, μ.map (fun x => x * t) = μ := by
  obtain ⟨hHaar, -, -⟩ := haarOnSet_isHaar N hN μ hσ h0 hc hinv
  have hcl : IsClosedEmbedding ((↑) : N → G) := hN.isClosedEmbedding_subtypeVal
  haveI : LocallyCompactSpace N := hcl.locallyCompactSpace
  haveI : SecondCountableTopology N := inferInstanceAs (SecondCountableTopology (N : Set G))
  haveI := hHaar
  let Γ' : Subgroup N := Γ.comap N.subtype
  let ι : Γ' → Γ := fun g => ⟨((g : N) : G), g.2⟩
  have hιinj : Function.Injective ι := by
    intro a b h
    have h1 : ((a : N) : G) = ((b : N) : G) := congrArg (fun y : Γ => (y : G)) h
    exact Subtype.ext (Subtype.ext h1)
  have hιc : Continuous ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  haveI : Countable Γ := hΓc.to_subtype
  haveI : Countable Γ' := hιinj.countable
  haveI : DiscreteTopology Γ' := DiscreteTopology.of_continuous_injective hιc hιinj
  have hK' : IsCompact (((↑) : N → G) ⁻¹' C) := hcl.isCompact_preimage hC
  have hcov' : ∀ x : N, ∃ s ∈ Γ', s * x ∈ ((↑) : N → G) ⁻¹' C := by
    intro x
    obtain ⟨s, hs, c, hcC, hx⟩ := hcov x x.2
    refine ⟨⟨s⁻¹, N.inv_mem (hΓN hs)⟩, Γ.inv_mem hs, ?_⟩
    show s⁻¹ * (x : G) ∈ C
    rw [hx, inv_mul_cancel_left]; exact hcC
  intro t ht
  have hR := Formalism.L2.SG.CovariantRepresentation.haar_map_mul_right_of_lattice (μ.comap ((↑) : N → G)) Γ' hK' hcov' ⟨t, ht⟩
  have hmap : (μ.comap ((↑) : N → G)).map ((↑) : N → G) = μ := map_comap_subgroup N hN μ hc
  have hmeas : Measurable ((↑) : N → G) := measurable_subtype_coe
  calc μ.map (fun x => x * t) = ((μ.comap ((↑) : N → G)).map ((↑) : N → G)).map (fun x => x * t) := by rw [hmap]
    _ = (μ.comap ((↑) : N → G)).map ((fun x => x * t) ∘ ((↑) : N → G)) :=
        Measure.map_map (measurable_mul_const t) hmeas
    _ = (μ.comap ((↑) : N → G)).map (((↑) : N → G) ∘ (· * (⟨t, ht⟩ : N))) := rfl
    _ = ((μ.comap ((↑) : N → G)).map (· * (⟨t, ht⟩ : N))).map ((↑) : N → G) :=
        (Measure.map_map hmeas (measurable_mul_const _)).symm
    _ = μ := by rw [hR, hmap]
end Formalism.L2.SG.Pf.Sinf
