-- Prove2me | solution 1 for GlobalTheory.TorusInvariance.even_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:41:20.789902+00:00
-- url     : https://prove2.me/submissions/a9a65819-5759-4435-8b07-64e3b16cd06b

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_TorusInvariance_inv_pG
import Theorems.hex_fd.hex_cc.Thm_GlobalTheory_EvenPull_even_stalk
import Theorems.hex_7d.hex_d3.Thm_GlobalTheory_EvenPull_inv_fst
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorusInvariance
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open WCub EvenPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] {e : ℕ}
variable {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} (U : UnifPre I D A G)
namespace GlobalTheory.TorusInvariance
theorem _root_.solution {Z : Scheme.{0}} (r : Z ⟶ (thickObj R I e G).left)
    {z : Z} {J : (Z ⟶ D.toPre.P.A.left) → D.toPre.P.L.ι} {N : (Z ⟶ G.left) → U.LG.L.ι}
    (hJ : Good D.toPre.P.L z J) (hN : Good U.LG.L z N) :
    val D.toPre.sym (r ≫ (U.gt e).pG.left) z J * wVal U e z J N r =
      wVal U e z J N (r ≫ (ι[thickObj R I e G]).left) * val U.symG (r ≫ (fstG I e G).left) z N := by
  have iF : (ι[thickObj R I e G]).left ≫ (fstG I e G).left = (fstG I e G).left ≫ (ι[G]).left := inv_fst _ G
  have iP := inv_pG (e := e) U
  obtain ⟨jS, hS⟩ : ∃ jS : Fin 2 → U.LG.L.ι, ∀ k,
      N ((r ≫ (fstG I e G).left) ≫ (![(ι[G]).left, 𝟙 G.left] : Fin 2 → _) k) = jS k := ⟨_, fun _ => rfl⟩
  obtain ⟨jT, hT⟩ : ∃ jT : Fin 2 → D.toPre.P.L.ι, ∀ k, J ((r ≫ (U.gt e).pG.left) ≫
      (![(ι[D.toPre.P.A]).left, 𝟙 D.toPre.P.A.left] : Fin 2 → _) k) = jT k := ⟨_, fun _ => rfl⟩
  have S0 : N ((r ≫ (ι[thickObj R I e G]).left) ≫ (fstG I e G).left) = jS 0 := by
    rw [← hS, Category.assoc, iF, Category.assoc]; rfl
  have S1 : N (r ≫ (fstG I e G).left) = jS 1 := (congrArg N (Category.comp_id _)).symm.trans (hS 1)
  have T0 : J ((r ≫ (ι[thickObj R I e G]).left) ≫ (U.gt e).pG.left) = jT 0 := by
    rw [← hT, Category.assoc, iP, Category.assoc]; rfl
  have T1 : J (r ≫ (U.gt e).pG.left) = jT 1 := (congrArg J (Category.comp_id _)).symm.trans (hT 1)
  let W : (thickObj R I e G).left.Opens := (U.gt e).pG.left ⁻¹ᵁ (LB.LinComb D.toPre.P.L (K := Fin 2)
      ![(ι[D.toPre.P.A]).left, 𝟙 D.toPre.P.A.left] ![1, -1]).U jT ⊓
    ((D.toPre.P.L.pull (U.gt e).pG.left).U (fun _ => jT 1) ⊓ (U.LG.L.pull (fstG I e G).left).U (fun _ => jS 1)) ⊓
    (ι[thickObj R I e G]).left ⁻¹ᵁ ((D.toPre.P.L.pull (U.gt e).pG.left).U (fun _ => jT 0) ⊓
      (U.LG.L.pull (fstG I e G).left).U (fun _ => jS 0)) ⊓
    (fstG I e G).left ⁻¹ᵁ (LB.LinComb U.LG.L (K := Fin 2) ![(ι[G]).left, 𝟙 G.left] ![1, -1]).U jS
  have hW : r z ∈ W := ⟨⟨⟨Set.mem_iInter.2 fun k => hT k ▸ hJ _, mem_pull.2 (T1 ▸ hJ _), mem_pull.2 (S1 ▸ hN _)⟩,
    mem_pull.2 (T0 ▸ hJ _), mem_pull.2 (S0 ▸ hN _)⟩, Set.mem_iInter.2 fun k => hS k ▸ hN _⟩
  have l₁ : W ≤ _ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have l₂ : W ≤ _ := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have l₃ : W ≤ _ := inf_le_left.trans inf_le_right
  have l₄ : W ≤ _ := inf_le_right
  obtain ⟨n₁, n₂⟩ := even_stalk (U.w e) U.symG D.toPre.sym jS jT W l₁ l₂ l₃ l₄ r z hW
  have E := n₁.symm.trans ((congrArg (gm r z W) (U.w_even e jS jT
    (fun a b h => by rw [← hS, ← hS, Category.assoc, Category.assoc]; exact congrArg (fun q => N (r ≫ q)) h)
    (fun a b h => by rw [← hT, ← hT, Category.assoc, Category.assoc]; exact congrArg (fun q => J (r ≫ q)) h)
    W l₁ l₂ l₃ l₄)).trans n₂)
  rw [val_of _ _ z J jT hT, val_of _ _ z N jS hS, wVal, wVal, S0, S1, T0, T1]
  exact E
end GlobalTheory.TorusInvariance
