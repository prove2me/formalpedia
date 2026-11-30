-- Prove2me | solution 1 for GlobalTheory.ExpUnique.eq_self_of_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:44:24.936564+00:00
-- url     : https://prove2.me/submissions/4af9220f-0840-49e7-a29f-c05601bc8ef6

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueRealLinearOfEventuallyAddModDiscrete
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExpEqOfPeriodsOfMarking
import Theorems.hex_33.hex_f2.Thm_GlobalTheory_ExpUnique_isBounded_sublevel
import Theorems.hex_7d.hex_ed.Thm_GlobalTheory_ExpUnique_end_eq_one_of_invariant
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_ObjRigid_exists_eq_nsmul
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.ExpUnique
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ExpUnique
theorem _root_.solution (D : Datum H) (l : Level H) {g : ℕ} {ty : Fin g → (E →+* ℂ)}
    {P : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty P) (h : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ))
    (hI : ∀ z, h (Complex.I • z) = Complex.I • h z) (φ : D.La → D.La) (hφ : ∀ a, P (φ a) = h (P a))
    (hEF : ∀ a b, D.EF (φ a) (φ b) = D.EF a b) (hO : ∀ (c : 𝓞 E) a, φ (c • a) = c • φ a)
    (hM : ∀ b ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∃ z, φ b = b + l.M • z)
    (z : Fin g → ℂ) : h z = z := by
  obtain ⟨-, hinj, hd, hspan, Hm, -, hpos, hIm⟩ := hP
  let σ : Module.End ℤ D.La := (AddMonoidHom.mk' φ fun a b => hinj (by simp only [hφ, map_add])).toIntLinearMap
  have hσ : ∀ a, σ a = φ a := fun _ => rfl
  have := D.fin
  have : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
  have : Module.IsTorsionFree ℤ D.La :=
    Function.Injective.moduleIsTorsionFree P hinj fun r m => map_zsmul P r m
  have : Module.Free ℤ D.La := Module.free_of_finite_type_torsion_free'
  let B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => (hermForm Hm u v).im)
    (fun a b c => by simp [hermForm]) (fun r a b => by simp [hermForm])
    (fun a b c => by simp [hermForm, Matrix.mulVec_add]) (fun r a b => by simp [hermForm, Matrix.mulVec_smul])
  have hB : B.compl₁₂ h.toLinearMap h.toLinearMap = B := by
    refine LinearMap.ext_on_range hspan fun a => LinearMap.ext_on_range hspan fun b => ?_
    show (hermForm Hm (h (P a)) (h (P b))).im = (hermForm Hm (P a) (P b)).im
    rw [← hφ, ← hφ, hIm, hIm, hEF]
  have hq : ∀ u, (hermForm Hm u u).re = B (Complex.I • u) u := fun u => by
    show _ = (hermForm Hm (Complex.I • u) u).im
    simp [hermForm]
  have hbd := isBounded_sublevel (q := fun u => (hermForm Hm u u).re)
    (by unfold hermForm; fun_prop) (fun r u => by
      simp only [hq]
      rw [smul_comm, map_smul, map_smul, LinearMap.smul_apply, smul_smul, sq, smul_eq_mul]) hpos
  have key : σ = 1 := by
    refine end_eq_one_of_invariant D.La σ ((injective_iff_map_eq_zero σ).2 fun a ha => D.unimod.1 ?_)
      (fun a => (hermForm Hm (P a) (P a)).re) (fun c => ?_) (fun a => ?_) l.M l.three_le fun a => ?_
    · ext b
      rw [← hEF, ← hσ, ha, map_zero]
      rfl
    · refine Set.Finite.of_finite_image (f := P) ((Metric.finite_isBounded_inter_isClosed
        (s := P.range) DiscreteTopology.isDiscrete (hbd c) AddSubgroup.isClosed_of_discrete).subset ?_) hinj.injOn
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨ha, a, rfl⟩
    · simp only [hq, hσ, hφ, ← hI]
      exact LinearMap.congr_fun₂ hB _ _
    · obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp l.coprime)
      obtain ⟨z₁, hz₁⟩ := hM (j • a) (Submodule.smul_mem_smul hj trivial)
      obtain ⟨z₂, hz₂⟩ := ObjRigid.exists_eq_nsmul D l.M (i • (φ a - a)) fun b => by
        obtain ⟨w, hw⟩ := hM (H.bar i • b) (Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hi) trivial)
        have h1 := hEF a (H.bar i • b)
        rw [hw, map_add, map_nsmul, nsmul_eq_mul] at h1
        rw [D.adj, map_sub, LinearMap.sub_apply]
        exact ⟨-D.EF (φ a) w, by linarith⟩
      refine ⟨z₂ + z₁, ?_⟩
      rw [hO] at hz₁
      rw [hσ, smul_add, ← hz₂, ← sub_eq_iff_eq_add'.2 hz₁, ← smul_sub, ← add_smul, hij, one_smul, add_sub_cancel]
  have : h.toLinearMap = LinearMap.id := LinearMap.ext_on_range hspan fun a => by
    show h (P a) = P a
    rw [← hφ, ← hσ, key]
    rfl
  exact LinearMap.congr_fun this z
end GlobalTheory.ExpUnique
