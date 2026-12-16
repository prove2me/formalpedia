-- Prove2me | solution 1 for GlobalTheory.PDForm.LiftRes.part2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:23:02.973489+00:00
-- url     : https://prove2.me/submissions/99878c13-ba6a-48b8-9c87-d8ce6faa21c1

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_88.hex_46.Thm_GlobalTheory_PDForm_LiftRes_liftOneFormsToCompatible_bijective
import Theorems.hex_17.hex_e6.Thm_GlobalTheory_PDForm_LiftRes_fm_bij
import Theorems.hex_30.hex_de.Thm_GlobalTheory_PDForm_LiftRes_map0
import Theorems.hex_8e.hex_15.Thm_GlobalTheory_PDForm_LiftRes_map1
import Theorems.hex_ab.hex_fb.Thm_GlobalTheory_PDForm_LiftRes_map2
import Theorems.hex_56.hex_7d.Thm_GlobalTheory_PDForm_LiftRes_d0e
import Theorems.hex_16.hex_8b.Thm_GlobalTheory_PDForm_LiftRes_d1e
import Theorems.hex_af.hex_75.Thm_GlobalTheory_PDForm_LiftRes_d2e
import Theorems.hex_81.hex_7f.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeTwoRes_oneForm_component_eq
import Theorems.hex_2f.hex_23.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeTwoRes_twoForm_component_eq
import Theorems.hex_6f.hex_70.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeOneRes_of_deRhamCochain
import Theorems.hex_4f.hex_a7.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_exists_degreeOneRes
import Theorems.hex_fd.hex_0c.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeTwoRes_of_deRhamCochain
import Theorems.hex_a2.hex_e2.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_exists_degreeTwoRes
import Theorems.hex_87.hex_07.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeTwoRes_left_unique
import Theorems.hex_e2.hex_49.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeTwoRes_right_unique
import Theorems.hex_37.hex_7e.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeTwoRes_totalDifferentialOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm.LiftRes
theorem _root_.solution : (∀ k, ∃! w, Λ.Res2 k w) ∧ (∀ w, ∃! k, Λ.Res2 k w) ∧ ∀ k w, Λ.Res2 k w →
    (k ∈ ((KK D.κ D.t).res Λ.L).Z2 ↔ w ∈ cechDeRhamTotalCocyclesTwo (OAff D.s)) ∧
      ((∃ g, ((KK D.κ D.t).res Λ.L).D1 g = k) ↔ ∃ g, dTot1 (OAff D.s) g = w) := by
  refine ⟨fun k ↦ ?_, fun w ↦ ⟨_, smoothLift_degreeTwoRes_of_deRhamCochain Λ w, fun k hk ↦ smoothLift_degreeTwoRes_left_unique Λ hk (smoothLift_degreeTwoRes_of_deRhamCochain Λ w)⟩, fun k w h ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := smoothLift_exists_degreeTwoRes Λ k
    exact ⟨w, hw, fun w' hw' ↦ smoothLift_degreeTwoRes_right_unique Λ hw' hw⟩
  · rw [mem_cechDeRhamTotalCocyclesTwo_iff]
    have c1 : ∀ (T T' T'' T''' : AffOp D.X) (φ : T ⟶ T') (ψ : T' ⟶ T'') (χ : T'' ⟶ T'''),
        ((KL Λ).M0.map χ (k.1 T T' T'' φ ψ) + k.1 T T'' T''' (φ ≫ ψ) χ =
          k.1 T T' T''' φ (ψ ≫ χ) + k.1 T' T'' T''' ψ χ) ↔
        (mp (OAff D.s) χ (w.1 T T' T'' φ ψ) + w.1 T T'' T''' (φ ≫ ψ) χ =
          w.1 T T' T''' φ (ψ ≫ χ) + w.1 T' T'' T''' ψ χ) := by
      intro T T' T'' T''' φ ψ χ
      rw [h.1, h.1, h.1, h.1, map0, ← map_add, ← map_add, (Λ.e T''').injective.eq_iff]
    have c2 : ∀ (T T' T'' : AffOp D.X) (φ : T ⟶ T') (ψ : T' ⟶ T''),
        (k.2.1 T T'' (φ ≫ ψ) = (KL Λ).M1.map ψ (k.2.1 T T' φ) + k.2.1 T' T'' ψ + (KL Λ).d0 T'' (k.1 T T' T'' φ ψ)) ↔
        (w.2.1 T T'' (φ ≫ ψ) = p1 (OAff D.s) ψ (w.2.1 T T' φ) + w.2.1 T' T'' ψ +
          KaehlerDifferential.D D.R _ (w.1 T T' T'' φ ψ)) := by
      intro T T' T'' φ ψ
      rw [smoothLift_degreeTwoRes_oneForm_component_eq Λ h, smoothLift_degreeTwoRes_oneForm_component_eq Λ h, smoothLift_degreeTwoRes_oneForm_component_eq Λ h, h.1, map1, d0e, ← map_add, ← map_add,
        (liftOneFormsToCompatible_bijective Λ T'').1.eq_iff]
    have c3 : ∀ (T T' : AffOp D.X) (φ : T ⟶ T'),
        (k.2.2 T' = (KL Λ).M2.map φ (k.2.2 T) + (KL Λ).d1 T' (k.2.1 T T' φ)) ↔
        (w.2.2 T' = pOm (OAff D.s) 2 φ (w.2.2 T) + dOne _ _ (w.2.1 T T' φ)) := by
      intro T T' φ
      rw [smoothLift_degreeTwoRes_twoForm_component_eq Λ h, smoothLift_degreeTwoRes_twoForm_component_eq Λ h, smoothLift_degreeTwoRes_oneForm_component_eq Λ h, map2, d1e, ← map_add, (fm_bij Λ T' 2).1.eq_iff]
    have c4 : ∀ T : AffOp D.X, (KL Λ).d2 T (k.2.2 T) = 0 ↔ dTwo _ _ (w.2.2 T) = 0 := by
      intro T
      rw [smoothLift_degreeTwoRes_twoForm_component_eq Λ h, d2e, ← map_zero (fm Λ T 3), (fm_bij Λ T 3).1.eq_iff]
    exact and_congr (forall_congr' fun T ↦ forall_congr' fun T' ↦ forall_congr' fun T'' ↦
        forall_congr' fun T''' ↦ forall_congr' fun φ ↦ forall_congr' fun ψ ↦ forall_congr' fun χ ↦
          c1 T T' T'' T''' φ ψ χ)
      (and_congr (forall_congr' fun T ↦ forall_congr' fun T' ↦ forall_congr' fun T'' ↦
        forall_congr' fun φ ↦ forall_congr' fun ψ ↦ c2 T T' T'' φ ψ)
      (and_congr (forall_congr' fun T ↦ forall_congr' fun T' ↦ forall_congr' fun φ ↦ c3 T T' φ)
        (forall_congr' c4)))
  · constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨v, hv⟩ := smoothLift_exists_degreeOneRes Λ g
      exact ⟨v, smoothLift_degreeTwoRes_right_unique Λ (smoothLift_degreeTwoRes_totalDifferentialOne Λ hv) h⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, smoothLift_degreeTwoRes_left_unique Λ (smoothLift_degreeTwoRes_totalDifferentialOne Λ (smoothLift_degreeOneRes_of_deRhamCochain Λ g)) h⟩
end GlobalTheory.PDForm.LiftRes
