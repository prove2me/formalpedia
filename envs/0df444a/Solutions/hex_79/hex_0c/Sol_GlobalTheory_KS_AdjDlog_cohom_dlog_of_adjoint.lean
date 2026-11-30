-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.cohom_dlog_of_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:24.466845+00:00
-- url     : https://prove2.me/submissions/b0d4878a-461e-42cf-94b5-6d63078a2012

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Theorems.hex_30.hex_20.Thm_GlobalTheory_KS_AdjDlog_app_eq_pbT
import Theorems.hex_e4.hex_1e.Thm_GlobalTheory_KS_AdjDlog_pbT_g_self
import Theorems.hex_63.hex_89.Thm_GlobalTheory_KS_AdjDlog_transl_preimage
import Theorems.hex_f7.hex_83.Thm_GlobalTheory_KS_AdjDlog_exists_prim
import Theorems.hex_b1.hex_05.Thm_GlobalTheory_KS_AdjDlog_exists_units_thick
import Theorems.hex_cb.hex_c8.Thm_GlobalTheory_KS_AdjDlog_pbT_g_transl
import Theorems.hex_61.hex_54.Thm_GlobalTheory_KS_AdjDlog_pbT_id
import Theorems.hex_aa.hex_f2.Thm_GlobalTheory_KS_AdjDlog_mul_congr
import Theorems.hex_3a.hex_09.Thm_GlobalTheory_KS_AdjDlog_one_eq
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_KS_InvField_main
import Theorems.hex_82.hex_fc.Thm_GlobalTheory_KS_InvField_pbT_id
import Theorems.hex_ce.hex_10.Thm_GlobalTheory_KS_InvHom_invDer_along_hom
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_b7.hex_46.Thm_GlobalTheory_KS_rsT_neg
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_KS_rsT_self
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution : ∀ (K : Type) [Field K] (P₀ : Out.PolAV (Sp K)) (g : ℕ) (v : Fin g → (epsR K ⟶ P₀.A)) (dd : Fin g → ∀ O : P₀.A.left.Opens, Γ(P₀.A.left, O) → Γ(P₀.A.left, O)), IsLieBasis v → (∀ a, IsInvDer (v a) (dd a)) → ∀ (X : Scheme.{0}) (m : P₀.A.left ⟶ X) (L : LB X) φ (f₀ f₀' : P₀.A ⟶ P₀.A) (F' : Matrix (Fin g) (Fin g) K), L.IsLB → LBIso P₀.L (L.pull m) → IsDlog m L dd φ → IsMonHom f₀ → IsMonHom f₀' → LBIso (cubeLB P₀.A ![fst P₀.A P₀.A ≫ f₀, snd P₀.A P₀.A] P₀.L) (cubeLB P₀.A ![fst P₀.A P₀.A, snd P₀.A P₀.A ≫ f₀'] P₀.L) → (∀ j, IsLieComb (fun i => F' i j) v (v j ≫ f₀')) → ∀ x, Cohom f₀.left _ (lc P₀.A.hom (fun y => F' y x) φ) (φ x) := by
  intro K _ P₀ g v dd hv hdd X m L φ f₀ f₀' F' hL hML hφ hf hf' H hF x
  have hw : IsTangent (v x ≫ f₀') := by
    have h₁ : zpt K ≫ v x = η[P₀.A] := Over.OverMorphism.ext (hv.1 x)
    have h₂ : zpt K ≫ v x ≫ f₀' = η[P₀.A] := by rw [← Category.assoc, h₁, IsMonHom.one_hom]
    exact congrArg (fun z => z.left) h₂
  obtain ⟨dw, hdw⟩ := (GlobalTheory.KS.InvField.main K P₀.A _ hw).1
  have hsum : ∀ (O : P₀.A.left.Opens) (s : Γ(P₀.A.left, O)),
      dw O s = ∑ a, constFn P₀.A.hom O (F' a x) * dd a O s := by
    intro O s
    have e := GlobalTheory.KS.InvHom.invDer_along_hom K P₀.A P₀.A (𝟙 _) g v dd _ dw (fun a => F' a x) inferInstance hv.1 hw hdd hdw
      (by rw [Category.comp_id]; exact hF x) O s
    have id : ∀ t : Γ(P₀.A.left, O), ((𝟙 P₀.A : P₀.A ⟶ P₀.A).left.app O).hom t = t := fun t => by
      exact (app_eq_pbT _ _ _).trans ((pbT_id t O le_rfl).trans (rsT_self t))
    simp only [id] at e
    exact e
  have hc : ∀ i i', pbT m (L.g i i').val (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i') * lc P₀.A.hom (fun y => F' y x) φ i i' =
      dw _ (pbT m (L.g i i').val (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i')) := by
    intro i i'
    rw [hsum, lc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hφ a i i', mul_left_comm]
  obtain ⟨W, hW⟩ := exists_units_thick P₀.A m hL P₀.L P₀.isLB hML f₀ f₀' (hv.1 x) H
  obtain ⟨β, hβ⟩ := exists_prim P₀.A (fun i => m ⁻¹ᵁ L.U i) (fun k => f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k) W
  have le : ∀ i k (O : P₀.A.left.Opens), O ≤ m ⁻¹ᵁ L.U i ⊓ f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k →
      (snd (epsR K) P₀.A).left ⁻¹ᵁ O ≤ (snd (epsR K) P₀.A).left ⁻¹ᵁ (m ⁻¹ᵁ L.U i) ⊓
        (snd (epsR K) P₀.A).left ⁻¹ᵁ (f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k) := fun i k O h =>
    le_inf ((snd (epsR K) P₀.A).left.preimage_mono (h.trans inf_le_left))
      ((snd (epsR K) P₀.A).left.preimage_mono (h.trans inf_le_right))
  refine ⟨fun i k => -β i k, fun i i' k => ?_, fun i k k' => ?_⟩
  · beta_reduce
    obtain ⟨O, hO⟩ : ∃ O, O = m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i' ⊓ f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k := ⟨_, rfl⟩
    rw [← hO]
    have h₁ : O ≤ m ⁻¹ᵁ L.U i ⊓ f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k := hO.le.trans (inf_le_inf inf_le_left le_rfl)
    have h₂ : O ≤ m ⁻¹ᵁ L.U i' ⊓ f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k := hO.le.trans (inf_le_inf inf_le_right le_rfl)
    obtain ⟨G, hG, e₁, e₂⟩ := pbT_g_transl P₀.A m L hw hdw (𝟙 _) i i' _ (hc i i') O (hO.le.trans inf_le_left)
    have r := hW i k i' k _ (le i k O h₁) (le i' k O h₂)
    have u₁ := pbT_g_self hL (((fst (epsR K) P₀.A ≫ v x) * (snd (epsR K) P₀.A ≫ f₀)).left ≫ m) k
      ((le i k O h₁).trans (inf_le_right.trans (transl_preimage P₀.A (hv.1 x) f₀ (m ⁻¹ᵁ L.U k)).ge))
    have u₂ := pbT_g_self hL ((snd (epsR K) P₀.A ≫ f₀).left ≫ m) k ((le i k O h₁).trans inf_le_right)
    have s := hβ i k i' k O h₁ h₂ G _ 1 0 hG isUnit_one
      (mul_congr r e₁ (u₁.trans (one_eq _ _)) e₂ (u₂.trans (map_one _).symm))
    rw [show pbT (𝟙 P₀.A : P₀.A ⟶ P₀.A).left (lc P₀.A.hom (fun y => F' y x) φ i i') O = _ from
      pbT_id _ O (hO.le.trans inf_le_left)] at s
    rw [rsT_neg, rsT_neg]
    linear_combination s
  · beta_reduce
    obtain ⟨O, hO⟩ : ∃ O, O = m ⁻¹ᵁ L.U i ⊓ f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k ⊓ f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k' := ⟨_, rfl⟩
    rw [← hO]
    have h₁ : O ≤ m ⁻¹ᵁ L.U i ⊓ f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k := hO.le.trans inf_le_left
    have h₂ : O ≤ m ⁻¹ᵁ L.U i ⊓ f₀.left ⁻¹ᵁ m ⁻¹ᵁ L.U k' := hO.le.trans (inf_le_inf inf_le_left le_rfl)
    obtain ⟨G, hG, e₁, e₂⟩ := pbT_g_transl P₀.A m L (hv.1 x) (hdd x) f₀ k k' _ (hφ x k k') O
      (hO.le.trans fun _ hy => ⟨hy.1.2, hy.2⟩)
    have r := hW i k i k' _ (le i k O h₁) (le i k' O h₂)
    have u₁ := pbT_g_self hL (((fst (epsR K) P₀.A ≫ v x ≫ f₀') * (snd (epsR K) P₀.A ≫ 𝟙 P₀.A)).left ≫ m) i
      ((le i k O h₁).trans (inf_le_left.trans (transl_preimage P₀.A hw (𝟙 _) (m ⁻¹ᵁ L.U i)).ge))
    have u₂ := pbT_g_self hL ((snd (epsR K) P₀.A ≫ 𝟙 P₀.A).left ≫ m) i
      ((le i k O h₁).trans (inf_le_left.trans (by rw [Category.comp_id]; exact le_rfl)))
    have s := hβ i k i k' O h₁ h₂ 1 0 G _ isUnit_one hG
      (mul_congr r (u₂.trans (map_one _).symm) e₂ (u₁.trans (one_eq _ _)) e₁)
    rw [rsT_neg, rsT_neg]
    linear_combination -s
end GlobalTheory.KS.AdjDlog
