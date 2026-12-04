-- Prove2me | solution 1 for GlobalTheory.AmpModel.lin_secOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:47:34.955173+00:00
-- url     : https://prove2.me/submissions/9028dd8c-8d29-42e8-b563-d8958d6951fb

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_0c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentOfDetMemNonZeroDivisors
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfValFGeneric
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_24.hex_f5.Thm_GlobalTheory_LN_Frames_snd_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpModel
variable {Z : Scheme.{0}} (G : Over Z) {L : LB G.left} (N : ℕ)
namespace GlobalTheory.AmpModel
theorem _root_.solution {W W₁ W₂ : Z.Opens} {n : ℕ} {σ : ∀ j, Γ(G.left, G.hom ⁻¹ᵁ W₁ ⊓ (powAlong L N (𝟙 _)).U j)}
    (hσ : σ ∈ secOn (powAlong L N (𝟙 _)) (G.hom ⁻¹ᵁ W₁))
    {τ : Fin n → ∀ j, Γ(G.left, G.hom ⁻¹ᵁ W₂ ⊓ (powAlong L N (𝟙 _)).U j)}
    (hτ : ∀ i, τ i ∈ secOn (powAlong L N (𝟙 _)) (G.hom ⁻¹ᵁ W₂)) (h₁ : W ≤ W₁) (h₂ : W ≤ W₂) (m : Fin n → Γ(Z, W))
    (H : ∀ (Y : Scheme.{0}) (r : Y ⟶ G.left) (y : Y) (j), G.hom (r y) ∈ W → r y ∈ (powAlong L N (𝟙 _)).U j →
      gs r y _ (σ j) = ∑ i, gs (r ≫ G.hom) y W (m i) * gs r y _ (τ i j))
    (h : Over.mk W.ι ⟶ Over.mk W₂.ι) (c : Fin n → Γ(W.toScheme, ⊤)) (hc : ∀ i, c i = W.topIso.inv.hom (m i)) :
    LN.Lin G L N h (fun i => secOver G N (hτ i) (Over.mk W₂.ι) (fun t => t.2)) c
      (secOver G N hσ (Over.mk W.ι) (fun t => h₁ t.2)) := by
  obtain rfl : c = fun i => W.topIso.inv.hom (m i) := funext hc
  intro z J hJ
  have hm : ∀ t : W.toScheme, W.ι t ∈ W := fun t => t.2
  have e : W.topIso.inv = W.ι.appLE W ⊤ (fun t _ => hm t) := (Scheme.Opens.ι_appLE W W ⊤ (fun t _ => hm t)).symm
  have mz := hJ.mem (fun _ : Fin 1 => (snd (Over.mk W.ι) G).left) (𝟙 _)
  refine (gs_appLE (snd_mem G (T := Over.mk W.ι) fun t => h₁ t.2) _ _ _ z mz).trans ((H _ _ z _ (snd_mem G (T := Over.mk W.ι) hm z)
    (Set.mem_iInter.2 fun a => Set.mem_iInter.1 mz a)).trans (Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) ?_ ?_))
  · show gs ((snd (Over.mk W.ι) G).left ≫ G.hom) z W (m i) = gs _ z ⊤ (W.topIso.inv.hom (m i))
    rw [LN.Frames.snd_hom, ← gs_pull _ (Over.mk W.ι).hom z _ (hm _), e]
    exact (gs_res (fst (Over.mk W.ι) G).left z (show ⊤ ≤ W.ι ⁻¹ᵁ W from fun t _ => hm t) trivial _).symm
  · refine Eq.trans ?_ (gs_appLE (snd_mem G (T := Over.mk W₂.ι) fun t => t.2) _ _ _ z
      (hJ.mem (fun _ : Fin 1 => (snd (Over.mk W₂.ι) G).left) (h ▷ G).left)).symm
    exact congrArg (fun F => gs F z _ (τ i fun _ => J F)) (LN.Frames.whisker_snd G h).symm
end GlobalTheory.AmpModel
