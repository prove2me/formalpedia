-- Prove2me | solution 1 for GlobalTheory.AutFin.exists_pow_eq_one_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:45:46.610215+00:00
-- url     : https://prove2.me/submissions/ef6e45db-4459-41a3-9744-6a89886deca3

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_2a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaGeneratorEqRootOfUnityMul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_17.hex_93.Thm_GlobalTheory_fix_torsion_of_fix_geometric_of_isDominant
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFin
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AutFin
theorem _root_.solution (hmul : Out.MulNSt) (hS : Out.SerreSt) {F : Type} [Field F] [IsAlgClosed F] [CharZero F]
    (P : Out.PolAV (Sp F)) (θ : Aut P.A) [IsMonHom θ.hom] (w : LB.Iso P.L (P.L.pull θ.hom.left)) (hw : PGen w) :
    ∃ N : ℕ, 0 < N ∧ θ ^ N = 1 := by
  have hsucc : ∀ n : ℕ, (θ ^ (n + 1)).hom = θ.hom ≫ (θ ^ n).hom := fun n => by rw [pow_succ]; rfl
  have hQ : ∀ n : ℕ, IsMonHom (θ ^ (n + 1)).hom ∧ ∃ v : LB.Iso P.L (P.L.pull (θ ^ (n + 1)).hom.left), PGen v := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]; exact ⟨inferInstance, w, hw⟩
    | succ n ih =>
      obtain ⟨h1, v, hv⟩ := ih
      rw [hsucc (n + 1)]
      obtain ⟨u, T⟩ := exists_comp P.isLB v w hv hw P.isLB P.isLB
      exact ⟨inferInstance, u, T.pgen_comp P.isLB hv hw⟩
  obtain ⟨-, -, -, -, hcard⟩ := hmul (Sp F) P 3 (by norm_num)
  have hc := hcard F (𝟙 _) (by norm_num)
  have hfin : Finite {x : Over.mk (𝟙 (Sp F)) ⟶ P.A // x ^ 3 = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  let f : {x : Over.mk (𝟙 (Sp F)) ⟶ P.A // x ^ 3 = 1} → {x : Over.mk (𝟙 (Sp F)) ⟶ P.A // x ^ 3 = 1} :=
    fun x => ⟨x.1 ≫ θ.hom, by rw [← MonObj.pow_comp, x.2, MonObj.one_comp]⟩
  have finj : Function.Injective f := fun a b h => Subtype.ext ((Iso.cancel_iso_hom_right _ _ θ).1 (congrArg Subtype.val h))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj)
  have he : ∀ (n : ℕ) x, ((e ^ n) x).1 = x.1 ≫ (θ ^ n).hom := by
    intro n
    induction n with
    | zero => intro x; exact (Category.comp_id _).symm
    | succ n ih => intro x; rw [pow_succ e, Equiv.Perm.mul_apply, ih, hsucc, ← Category.assoc]; rfl
  have hN : 0 < orderOf e := orderOf_pos e
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨h1, v, hv⟩ := hQ n
  refine ⟨n + 1, n.succ_pos, Iso.ext ?_⟩
  have hMu : IsUnit ((3 : ℕ) : Γ(Sp F, ⊤)) := by
    have : IsUnit ((3 : ℕ) : F) := IsUnit.mk0 _ (by norm_num)
    exact map_natCast (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom 3 ▸ this.map _
  refine hS (Sp F) P 3 le_rfl (θ ^ (n + 1)) h1 (fun _ => ⟨⊤, trivial, ?_⟩)
    (fix_torsion_of_fix_geometric_of_isDominant hmul P 3 (by norm_num) hMu (𝟙 _) _ h1 fun y hy => ?_)
  · obtain ⟨t, ht⟩ := gen_of_iso hv (P.A.hom ⁻¹ᵁ ⊤).ι
    refine gen_chartPull (chartPullOut P.L _ _ _ _ fun n => ?_) t ht
    fin_cases n
    exacts [rfl, (Category.comp_id _).symm]
  · have := he (n + 1) ⟨y, hy⟩
    rw [← Nat.succ_eq_add_one, ← hn, pow_orderOf_eq_one, hn] at this
    exact this.symm
end GlobalTheory.AutFin
