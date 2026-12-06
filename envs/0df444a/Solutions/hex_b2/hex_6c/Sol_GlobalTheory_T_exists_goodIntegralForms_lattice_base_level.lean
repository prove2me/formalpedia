-- Prove2me | solution 1 for GlobalTheory.T.exists_goodIntegralForms_lattice_base_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:10:06.134136+00:00
-- url     : https://prove2.me/submissions/37207050-5943-4237-a942-5d87fe21b6c3

import Mathlib
import Definitions.hex_ad.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodIntegralFormsLatticeBaseLevel
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_25.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodIntegralFormsLatticeBaseLevelStatement
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_GoodLat_mj_full
import Theorems.hex_e0.hex_f8.Thm_GlobalTheory_GoodLatDescent_fg_MK_good
import Theorems.hex_2b.hex_60.Thm_GlobalTheory_GoodLatDescent_span_MK_good
import Theorems.hex_5c.hex_77.Thm_GlobalTheory_Mem_GoodLatFree_chiKs_of_pins
import Theorems.hex_01.hex_c6.Thm_GlobalTheory_Mem_GoodLatFree_field_span
import Theorems.hex_70.hex_4f.Thm_GlobalTheory_Mem_GoodLatFree_int_span
import Theorems.hex_f4.hex_b1.Thm_GlobalTheory_Mem_GoodLatFree_ring_span
import Theorems.hex_56.hex_53.Thm_GlobalTheory_Mem_LiftTheta_goodForm_single
import Theorems.hex_8b.hex_86.Thm_GlobalTheory_Mem_LiftTheta_goodForm_span
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
section Twist
variable {K : Type} [Field K]
end Twist
end Formalism.IndefR.Links
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
namespace GlobalTheory.Mem.GoodLatFree
set_option maxHeartbeats 2000000
theorem exists_oLat_good : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd), (∀ o : D.what₂.O, ∃ k : Ks, algebraMap Ks D.what₂.LL k = D.what₂.OtoLL o) → Inputs D → Pins R F cG → Holds R F → ∀ (i : Fin D.R.m) (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (E : M →ₗ[ℂ] (R.toRealDat.HW i (sg0 D A3.A)).H), Function.Injective E → LinearMap.range E = (R.toRealDat.Wat i (sg0 D A3.A) (R.toRealDat.levL F.lv2 false (sg0 D A3.A))).comap (R.toRealDat.HW i (sg0 D A3.A)).e → ∃ L : Rows.OLat D.what₂.O (D.what₂.embLL.comp D.what₂.OtoLL) M, ∀ x, x ∈ L.carrier ↔ ∃ v ∈ (R.toRealDat.FW i).MK, v ∈ (R.toRealDat.FW i).Wgood F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g) ∧ E x = (R.toRealDat.FW i).j (sg0 D A3.A) v := by
  intro D G _ _ Pl0 I0 T A3 Ks _ _ _ R F cG hO _ hP hH i M _ _ _ E hinj hrange
  classical
  have hI := hH.aux.integral i
  have hχ := chiKs_of_pins D G Pl0 I0 T A3 Ks R F cG hP hH i
  have hspan := GlobalTheory.GoodLatDescent.span_MK_good (R.FW i) hI.1 (fun g f => (hI.2.2 g f).1) hχ F.lv2.P0 F.lv2.ψ0⁻¹
    (fun g => (idemOf A3.A.X).coeff g) (fun p => ?_) hP.keep.levKs.2
  swap
  · obtain ⟨y, hy⟩ := hP.keep.levKs.1 p
    exact ⟨y⁻¹, by rw [map_inv₀, hy, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]⟩
  have hsa : ∀ a, sg0 D A3.A a = D.what₂.embLL a := fun a => by rw [sg0, sgAt_mk _ R.hv0]

  obtain ⟨S0, hS0⟩ := GlobalTheory.GoodLatDescent.fg_MK_good (R.FW i) hI.2.1 F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g)
  have hfg : ((Submodule.span (𝓞 Ks) (S0 : Set (Fin (R.nW i) → D.what₂.LL))).restrictScalars ℤ).FG :=
    Submodule.FG.restrictScalars ⟨S0, rfl⟩
  obtain ⟨T0, hT0⟩ := hfg
  have hT : ∀ y, y ∈ Submodule.span ℤ (T0 : Set (Fin (R.nW i) → D.what₂.LL)) ↔
      y ∈ (R.FW i).MK ∧ y ∈ (R.FW i).Wgood F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g) := by
    intro y
    rw [hT0]
    show y ∈ ((Submodule.span (𝓞 Ks) (S0 : Set (Fin (R.nW i) → D.what₂.LL))) : Set _) ↔ _
    rw [hS0]; rfl

  have hWS : LinearMap.range E = R.toRealDat.WS F.lv2 false i (sg0 D A3.A) := by
    rw [hrange]; exact (hH.aux.levelW false i _).symm
  have hjW : ∀ y ∈ (R.FW i).Wgood F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g),
      (R.FW i).j (sg0 D A3.A) y ∈ LinearMap.range E := by
    intro y hy
    rw [hWS, ← GlobalTheory.Mem.LiftTheta.goodForm_span R.toRealDat F.lv2 false i]
    have hyW : y ∈ R.toRealDat.WL F.lv2 false i := hy
    have hs : ∑ k, (Module.finBasis D.what₂.LL (R.toRealDat.WL F.lv2 false i)).repr ⟨y, hyW⟩ k •
        R.toRealDat.bL F.lv2 false i k = y := by
      have h := congrArg (R.toRealDat.WL F.lv2 false i).subtype
        ((Module.finBasis D.what₂.LL (R.toRealDat.WL F.lv2 false i)).sum_repr ⟨y, hyW⟩)
      rw [map_sum] at h
      exact h
    rw [← hs, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smulₛₗ, ← GlobalTheory.Mem.LiftTheta.goodForm_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

  have hex : ∀ t, ∃ x : M, t ∈ T0 → E x = (R.FW i).j (sg0 D A3.A) t := by
    intro t
    by_cases ht : t ∈ T0
    · obtain ⟨x, hx⟩ := hjW t ((hT t).1 (Submodule.subset_span (Finset.mem_coe.2 ht))).2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose g hg using hex

  have hA : ∀ y, y ∈ (R.FW i).MK ∧ y ∈ (R.FW i).Wgood F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g) →
      (R.FW i).j (sg0 D A3.A) y ∈ Submodule.span ℂ ((R.FW i).j (sg0 D A3.A) '' (T0 : Set _)) := by
    intro y hy
    have h1 : y ∈ Submodule.span ℤ (T0 : Set (Fin (R.nW i) → D.what₂.LL)) := (hT y).2 hy
    have h2 : ∀ x ∈ (T0 : Set (Fin (R.nW i) → D.what₂.LL)), (R.FW i).j (sg0 D A3.A) x ∈
        Submodule.span ℂ ((R.FW i).j (sg0 D A3.A) '' (T0 : Set _)) :=
      fun x hx => Submodule.subset_span (Set.mem_image_of_mem _ hx)
    have h1' : y ∈ @Submodule.span ℤ (Fin (R.nW i) → D.what₂.LL) _ _ (AddCommGroup.toIntModule _) (T0 : Set (Fin (R.nW i) → D.what₂.LL)) := by
      convert h1
    have h3 := int_span (L := D.what₂.LL) (V := Fin (R.nW i) → D.what₂.LL) (iZ := AddCommGroup.toIntModule _) ((R.FW i).j (sg0 D A3.A)) (T0 : Set _) _ h2
    exact h3 y h1'
  have hB : ∀ y ∈ (R.FW i).Mj F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g),
      (R.FW i).j (sg0 D A3.A) y ∈ Submodule.span ℂ ((R.FW i).j (sg0 D A3.A) '' (T0 : Set _)) := by
    intro y hy
    rw [← hspan] at hy
    exact ring_span ((R.FW i).j (sg0 D A3.A)) _ _ (fun x hx => hA x hx) y hy
  have hC : ∀ y ∈ (R.FW i).Wgood F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g),
      (R.FW i).j (sg0 D A3.A) y ∈ Submodule.span ℂ ((R.FW i).j (sg0 D A3.A) '' (T0 : Set _)) := by
    intro y hy
    rw [← (GlobalTheory.GoodLat.mj_full (R.FW i) hI.1 hI.2.1 F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g)).2] at hy
    exact field_span ((R.FW i).j (sg0 D A3.A)) _ _ (fun x hx => hB x hx) y hy
  have hgen : Submodule.span ℂ ((T0.image g : Finset M) : Set M) = ⊤ := by
    apply Submodule.map_injective_of_injective hinj
    rw [Submodule.map_top, Submodule.map_span, Finset.coe_image, Set.image_image]
    have him : (fun t => E (g t)) '' (T0 : Set _) = (R.FW i).j (sg0 D A3.A) '' (T0 : Set _) :=
      Set.image_congr fun t ht => hg t ht
    rw [him]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      exact hjW t ((hT t).1 (Submodule.subset_span ht)).2
    · rw [hWS, ← GlobalTheory.Mem.LiftTheta.goodForm_span R.toRealDat F.lv2 false i, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe]
      beta_reduce
      rw [GlobalTheory.Mem.LiftTheta.goodForm_single]
      exact hC _ (Module.finBasis D.what₂.LL (R.toRealDat.WL F.lv2 false i) k).2
  refine ⟨⟨T0.image g, hgen⟩, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    rw [map_sum]
    refine Finset.sum_induction _
      (fun w => ∃ v ∈ (R.FW i).MK, v ∈ (R.FW i).Wgood F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g) ∧
        w = (R.FW i).j (sg0 D A3.A) v) ?_ ?_ ?_
    · rintro _ _ ⟨v1, h1, h1', rfl⟩ ⟨v2, h2, h2', rfl⟩
      exact ⟨v1 + v2, Submodule.add_mem _ h1 h2, Submodule.add_mem _ h1' h2', (map_add _ _ _).symm⟩
    · exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, (map_zero _).symm⟩
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
      have htg := (hT t).1 (Submodule.subset_span (Finset.mem_coe.2 ht))
      obtain ⟨k, hk⟩ := hO (c (g t))
      have hint : IsIntegral ℤ k := by
        have h1 : IsIntegral ℤ (D.what₂.OtoLL (c (g t))) := D.O_int (c (g t))
        rw [← hk] at h1
        exact (isIntegral_algHom_iff (algebraMap Ks D.what₂.LL).toIntAlgHom (algebraMap Ks D.what₂.LL).injective).1 h1
      let kk : 𝓞 Ks := ⟨k, hint⟩
      have hkk : D.what₂.OtoLL (c (g t)) • t = kk • t := by
        rw [← hk, algebraMap_smul, ← algebraMap_smul Ks kk t]
        rfl
      refine ⟨D.what₂.OtoLL (c (g t)) • t, ?_, Submodule.smul_mem _ _ htg.2, ?_⟩
      · rw [hkk]; exact Submodule.smul_mem _ _ htg.1
      · rw [map_smul, hg t ht, map_smulₛₗ, hsa]
        rfl
  · rintro ⟨v, hv1, hv2, hxv⟩
    obtain ⟨n, -, hn⟩ := Submodule.mem_span_finset.1 ((hT v).2 ⟨hv1, hv2⟩)
    have hx : x = ∑ t ∈ T0, ((n t : ℤ) : ℂ) • g t := by
      apply hinj
      rw [hxv, ← hn, map_sum, map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [map_zsmul, map_smul, hg t ht, Int.cast_smul_eq_zsmul]
    refine ⟨fun y => ∑ t ∈ T0 with g t = y, (n t : D.what₂.O), ?_⟩
    rw [hx]
    symm
    refine Finset.sum_image' _ fun t _ => ?_
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    rw [(Finset.mem_filter.1 ht').2, map_intCast]
end GlobalTheory.Mem.GoodLatFree
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd), (∀ o : D.what₂.O, ∃ k : Ks, algebraMap Ks D.what₂.LL k = D.what₂.OtoLL o) → Inputs D → Pins R F cG → Holds R F → ∀ (i : Fin D.R.m) (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (E : M →ₗ[ℂ] (R.toRealDat.HW i (sg0 D A3.A)).H), Function.Injective E → LinearMap.range E = (R.toRealDat.Wat i (sg0 D A3.A) (R.toRealDat.levL F.lv2 false (sg0 D A3.A))).comap (R.toRealDat.HW i (sg0 D A3.A)).e → ∃ L : Rows.OLat D.what₂.O (D.what₂.embLL.comp D.what₂.OtoLL) M, ∀ x, x ∈ L.carrier ↔ ∃ v ∈ (R.toRealDat.FW i).MK, v ∈ (R.toRealDat.FW i).Wgood F.lv2.P0 F.lv2.ψ0⁻¹ (fun g => (idemOf A3.A.X).coeff g) ∧ E x = (R.toRealDat.FW i).j (sg0 D A3.A) v := by
  first | exact @GlobalTheory.Mem.GoodLatFree.exists_oLat_good | exact GlobalTheory.Mem.GoodLatFree.exists_oLat_good | (intros; apply GlobalTheory.Mem.GoodLatFree.exists_oLat_good <;> assumption)
