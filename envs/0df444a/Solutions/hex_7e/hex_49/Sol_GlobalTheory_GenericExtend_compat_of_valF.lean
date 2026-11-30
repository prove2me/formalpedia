-- Prove2me | solution 1 for GlobalTheory.GenericExtend.compat_of_valF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:23:54.954233+00:00
-- url     : https://prove2.me/submissions/98f9598e-40b8-44a8-aaaa-58633e350462

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_GenericExtend_eq_of_valR_eq
import Theorems.hex_84.hex_68.Thm_GlobalTheory_Points_valF_eq_valR
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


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
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.GenericExtend
namespace GlobalTheory.GenericExtend
theorem _root_.solution {Q Y : Scheme.{0}} [IsReduced Q] {N : LB Y} {J : Q ⟶ Y}
    {τ : ∀ a, Γ(Q, J ⁻¹ᵁ N.U a)ˣ}
    (H : ∀ (a b : N.ι) (K : Type) [Field K] (h : Sp K ⟶ Q), Set.range (h ≫ J) ⊆ N.U a →
      Set.range (h ≫ J) ⊆ N.U b →
      valF h _ (τ a).val = valF (h ≫ J) _ (N.g a b).val * valF h _ (τ b).val) :
    Compat N J τ := by
  intro Z r z a b ha hb
  have l₁ : J ⁻¹ᵁ (N.U a ⊓ N.U b) ≤ J ⁻¹ᵁ N.U a := J.preimage_mono inf_le_left
  have l₂ : J ⁻¹ᵁ (N.U a ⊓ N.U b) ≤ J ⁻¹ᵁ N.U b := J.preimage_mono inf_le_right
  have key : res l₁ (τ a) = pullU J _ (N.g a b) * res l₂ (τ b) := by
    refine Units.ext (eq_of_valR_eq fun x hx ↦ ⟨Q.residueField x, inferInstance,
      Q.fromSpecResidueField x, fun o ↦ Scheme.fromSpecResidueField_apply x o, ?_⟩)
    have ho : ∀ o, (Q.fromSpecResidueField x : Sp (Q.residueField x) ⟶ Q) o = x :=
      fun o ↦ Scheme.fromSpecResidueField_apply x o
    generalize (Q.fromSpecResidueField x : Sp (Q.residueField x) ⟶ Q) = h at ho
    have h₁ : ⊤ ≤ h ⁻¹ᵁ J ⁻¹ᵁ (N.U a ⊓ N.U b) := fun o _ ↦
      show h o ∈ J ⁻¹ᵁ (N.U a ⊓ N.U b) from (ho o).symm ▸ hx
    have := H a b _ h (by rintro _ ⟨o, rfl⟩; exact (h₁ (x := o) trivial).1)
      (by rintro _ ⟨o, rfl⟩; exact (h₁ (x := o) trivial).2)
    rw [Points.valF_eq_valR, Points.valF_eq_valR, Points.valF_eq_valR, Points.valR_comp,
      ← Points.valR_res h l₁ h₁, ← Points.valR_res h l₂ h₁, ← Points.valR_mul _ _ h₁] at this
    exact this
  have hz : r z ∈ J ⁻¹ᵁ (N.U a ⊓ N.U b) := ⟨ha, hb⟩
  have := congrArg (gm r z _) key
  rwa [map_mul, gm_res r z l₁ hz, gm_res r z l₂ hz, gm_pull r J z _ hz] at this
end GlobalTheory.GenericExtend
