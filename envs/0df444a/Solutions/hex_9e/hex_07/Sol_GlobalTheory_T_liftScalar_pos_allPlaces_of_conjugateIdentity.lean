-- Prove2me | solution 1 for GlobalTheory.T.liftScalar_pos_allPlaces_of_conjugateIdentity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:20:45.462939+00:00
-- url     : https://prove2.me/submissions/27466d1c-2223-4b12-9bb4-0b386ab127d5

import Mathlib
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftScalarPosAllPlacesOfConjugateIdentity
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_d3.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftScalarPosAllPlacesOfConjugateIdentityStatement
import Theorems.hex_02.hex_c3.Thm_Formalism_IndefR_Cx_CxData_jL_toL
import Theorems.hex_b2.hex_38.Thm_Formalism_IndefR_Cx_CxData_tC_eq
import Theorems.hex_d8.hex_7b.Thm_Formalism_IndefR_Cx_lift_coordinates_in_subspaces
import Theorems.hex_c0.hex_66.Thm_Formalism_IndefR_CxPass_LevelOperators_goodR_eq
import Theorems.hex_ef.hex_11.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_goodAt_type
import Theorems.hex_dc.hex_aa.Thm_Formalism_IndefR_CxPass_LevelOperators_range_toF
import Theorems.hex_2c.hex_d3.Thm_Formalism_IndefR_Links_RealDat3_characterisation_of_weak
import Theorems.hex_cc.hex_c1.Thm_Formalism_IndefR_Links_RealDat3_ewNorm
import Theorems.hex_7f.hex_c6.Thm_Formalism_IndefR_Links_RealDat3_kFormL_of
import Theorems.hex_aa.hex_1d.Thm_Formalism_IndefR_Links_RealDat3_kForm_of
import Theorems.hex_de.hex_43.Thm_Formalism_IndefR_Links_Tw_span_top
import Theorems.hex_32.hex_c4.Thm_Formalism_IndefR_Rat_lin_injective
import Theorems.hex_32.hex_89.Thm_Formalism_L2_DIV_BlockDat_toF_injective
import Theorems.hex_42.hex_6f.Thm_GlobalTheory_CoreOfWeak_core_of_weak
import Theorems.hex_2c.hex_f2.Thm_GlobalTheory_LevelForms_levelW_of_irr
import Theorems.hex_aa.hex_a5.Thm_GlobalTheory_PosScalRed_liftMat_inj
import Theorems.hex_e6.hex_76.Thm_GlobalTheory_PosScalRed_pos_of_inner
import Theorems.hex_28.hex_fd.Thm_GlobalTheory_T_goodProjector_unitaryFormsModel_laws
import Theorems.hex_4a.hex_06.Thm_GlobalTheory_WatType_wat_iff_type
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField
noncomputable section
namespace Formalism.HermitianLatticesTheory
section Maj
variable {K V ι : Type*} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι]
end Maj
end Formalism.HermitianLatticesTheory
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Links
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace RealDat
variable {R : RealDat D A Ks} {F : Face D A}
end RealDat
end Links
end Formalism.IndefR.Links
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
section Twist
end Twist
end Formalism.IndefR.Links
end
end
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
noncomputable section
namespace GlobalTheory.LevelRange
theorem range_w0C_eq : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) {s : ℕ}, A3.fam3.Ok3 s → R.WeakCharacterisation F → R.toRealDat.LUnif → ∀ b i, LinearMap.range ((R.toCx3 F).w0C b i) = Tw.sub (twAt D.what₂.embLL A3.A.v0) ((R.toRealDat.Wat i (sg0 D A3.A) (R.toRealDat.levL F.lv2 b (sg0 D A3.A))).comap (R.HW i (sg0 D A3.A)).e) := by
  intro D G _ _ Pl0 I0 T A3 Ks _ _ _ R F s hOk hC hU b i
  have hL := GlobalTheory.LevelForms.levelW_of_irr R.toRealDat F.lv2 hOk.ok2.irr hU hC.base.models.HW
  rw [← hL b i (sg0 D A3.A)]
  have h3 : Submodule.span ℂ (Set.range fun k => (⟨R.toRealDat.bC F.lv2 b i (sg0 D A3.A) k, Submodule.subset_span ⟨k, rfl⟩⟩ :
      R.toRealDat.WS F.lv2 b i (sg0 D A3.A))) = ⊤ := Submodule.span_range_subtype_eq_top_iff _ _ |>.2 rfl
  have h4 : LinearMap.range ((R.toCx3 F).wC b i A3.A.v0) = ⊤ :=
    (Fintype.range_linearCombination _ _).trans (Tw.span_top (E := R.toRealDat.WS F.lv2 b i (sg0 D A3.A)) _ h3)
  have hc : ((Real.sqrt (RealDat.nP F.lv2 b) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (RealDat.nP_pos (F := F.lv2) b)).ne'
  refine (LinearMap.range_comp_of_range_eq_top _ h4).trans (le_antisymm ?_ fun x hx => ?_)
  · rintro _ ⟨y, rfl⟩
    exact (R.toRealDat.WS F.lv2 b i (sg0 D A3.A)).smul_mem _ (Tw.out y : R.toRealDat.WS F.lv2 b i (sg0 D A3.A)).2
  · let y : (R.HW i (sg0 D A3.A)).H := x
    exact ⟨(⟨((Real.sqrt (RealDat.nP F.lv2 b) : ℝ) : ℂ)⁻¹ • y, (R.toRealDat.WS F.lv2 b i (sg0 D A3.A)).smul_mem _ hx⟩ :
      R.toRealDat.WS F.lv2 b i (sg0 D A3.A)), smul_inv_smul₀ hc y⟩
end GlobalTheory.LevelRange
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.range_complex_points_level_forms_eq_good_forms : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) {s : ℕ}, A3.fam3.Ok3 s → R.WeakCharacterisation F → R.toRealDat.LUnif → ∀ b i, LinearMap.range ((R.toCx3 F).w0C b i) = Tw.sub (twAt D.what₂.embLL A3.A.v0) ((R.toRealDat.Wat i (sg0 D A3.A) (R.toRealDat.levL F.lv2 b (sg0 D A3.A))).comap (R.HW i (sg0 D A3.A)).e) := by
  first | exact @GlobalTheory.LevelRange.range_w0C_eq | exact GlobalTheory.LevelRange.range_w0C_eq | (intros; apply GlobalTheory.LevelRange.range_w0C_eq <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
namespace GlobalTheory.WType
theorem range_w0C_type : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) {s : ℕ}, A3.fam3.Ok3 s → R.WeakCharacterisation F → R.toRealDat.ExAt → R.toRealDat.LUnif → ∀ i, LinearMap.range ((R.toCx3 F).w0C false i) = Tw.sub (twAt D.what₂.embLL A3.A.v0) (LinearMap.range (eH R.toRealDat i)) ⊓ typeSubspace A3 (R.toCx3 F) i (R.gWx F i) F.P0 F.ψ0⁻¹ := by
  intro D G _ _ Pl0 I0 T A3 Ks _ _ _ R F s hOk hW hEx hU i
  obtain ⟨hC, -⟩ := GlobalTheory.CoreOfWeak.core_of_weak R F hW hEx
  have hX : ∀ χ ∈ A3.A.X, IsAbsIrrChar χ := hOk.ok2.irr
  have hI := (GlobalTheory.T.goodProjector_unitaryFormsModel_laws R.toRealDat F.lv2 hC hX i).1
  have hs : ∀ a, cj (twAt D.what₂.embLL A3.A.v0) (A3.A.fam.v0.embedding a) = sg0 D A3.A a := fun a => by
    show cj _ (A3.A.v0.embedding a) = _
    rw [emb_eq D.what₂.embLL A3.A.v0 a, cj_cj]
  rw [GlobalTheory.T.range_complex_points_level_forms_eq_good_forms R F hOk hW hU false i]
  ext x
  have hw := GlobalTheory.WatType.wat_iff_type R.toRealDat F.lv2 hOk.ok2 hC false i (Tw.out x)
  have hL : x ∈ Tw.sub (twAt D.what₂.embLL A3.A.v0) ((R.toRealDat.Wat i (sg0 D A3.A) (R.toRealDat.levL F.lv2 false (sg0 D A3.A))).comap (R.HW i (sg0 D A3.A)).e) ↔ (R.HW i (sg0 D A3.A)).e (Tw.out x) ∈ R.toRealDat.Wat i (sg0 D A3.A) (R.toRealDat.levL F.lv2 false (sg0 D A3.A)) := Iff.rfl
  have hR : Tw.out x ∈ LinearMap.range (eH R.toRealDat i) ↔ eH R.toRealDat i (Tw.out x) = Tw.out x := by
    refine ⟨?_, fun h => ⟨_, h⟩⟩
    rintro ⟨y, hy⟩
    rw [← hy, ← Module.End.mul_apply, hI]
  have hT : x ∈ typeSubspace A3 (R.toCx3 F) i (R.gWx F i) F.P0 F.ψ0⁻¹ ↔ ∀ p : (F.lv2.lvl false).P, R.gW i (sg0 D A3.A) (p : G) (Tw.out x) = sg0 D A3.A ((((F.lv2.lvl false).ψ⁻¹ p : D.what₂.LLˣ)) : D.what₂.LL) • Tw.out x := by
    unfold typeSubspace
    refine (Submodule.mem_iInf (R := ℂ) (M := (R.toCx3 F).W i) _).trans (forall_congr' fun p => ?_)
    show R.gW i (sg0 D A3.A) (p : G) (Tw.out x) - cj (twAt D.what₂.embLL A3.A.v0) (A3.A.fam.v0.embedding ((F.ψ0⁻¹ p : D.what₂.LLˣ) : D.what₂.LL)) • Tw.out x = 0 ↔ _
    rw [sub_eq_zero, hs]
    rfl
  constructor
  · intro h
    rw [hL, hw] at h
    exact ⟨hR.2 h.1, hT.2 h.2⟩
  · intro h
    rw [hL, hw]
    exact ⟨hR.1 h.1, hT.1 h.2⟩
end GlobalTheory.WType
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
namespace GlobalTheory.PosScalRed
section General
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
  {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
private theorem mem_iInf_ker_of_eigen {K W G : Type*} [Field K] [AddCommGroup W] [Module ℂ W] [Group G]
    (gW : Representation ℂ G W) (P : Subgroup G) (ψ : P →* Kˣ) (σ : K →+* ℂ) (w : W)
    (hw : ∀ h : P, gW (h : G) w = σ ((ψ h : Kˣ) : K) • w) :
    w ∈ ⨅ h : P, LinearMap.ker (gW (h : G) - σ ((ψ h : Kˣ) : K) • LinearMap.id) := by
  rw [Submodule.mem_iInf]
  intro h
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  exact hw h
end General
end GlobalTheory.PosScalRed
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
namespace GlobalTheory.PosScalRed
set_option maxHeartbeats 1000000
theorem posScal_of_galD : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) {s : ℕ}, A3.fam3.Ok3 s → R.WeakCharacterisation F → R.toRealDat.ExAt → (0 < R.kap ∧ ∀ i t p, 0 < R.lam3 i t p A3.A.v0) → (R.toCx3 F).GalD F.cr false → R.toRealDat.LUnif → Formalism.IndefR.Rat.LiftTestB (R.toCx3 F) false → R.PGEquiv F → R.PPos := by
  intro D G _ _ Pl0 I0 T A3 Ks _ _ _ R F s hOk hC hE hpos0 hGal hU hT hGE
  obtain ⟨hkap, hlam0⟩ := hpos0
  refine ⟨hkap, fun i t p v => ?_⟩
  by_cases hv : v = A3.A.v0
  · subst hv
    exact hlam0 i t p
  rw [hC.scal.tup i t p v hv]
  by_cases hP : R.PartAt F i p v
  swap
  · rw [hC.scal.abs i p v hv hP]
    exact Real.exp_pos _
  obtain ⟨x, hxW, hxm⟩ := hP
  have key := hGal i v hv p x hxW x
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hxm
    simp [Formalism.HermitianLatticesTheory.majAt, Formalism.HermitianLatticesTheory.fcoord_zero]
  have hirr := hOk.ok2.irr
  have hcore := (GlobalTheory.CoreOfWeak.core_of_weak R F hC hE).1
  have hcol : ∀ k, (R.toCx3 F).tC F.cr false i A3.A.μ0 (Pi.single k 1) ∈
      LinearMap.range ((R.toCx3 F).w0C false i) := by
    intro k
    rw [GlobalTheory.WType.range_w0C_type R F hOk hC hE hU i]
    have e1 : (R.toCx3 F).tC F.cr false i A3.A.μ0 (Pi.single k 1) = (R.toCx3 F).θ' i A3.A.μ0
        ((R.toCx3 F).jL i A3.A.μ0 (F.cr.toL (R.toCx3 F).zs false i A3.A.μ0 (Pi.single k 1))) := by
      have hs : (Pi.single k (1 : ℂ) : Fin ((lv (F.fc (R.toCx3 F).zs) false).dZ i A3.A.μ0) → ℂ) =
          cpt A3.A.v0.embedding (Pi.single k (1 : D.what₂.LL)) := by
        ext m; simp [cpt, Pi.single_apply]
      rw [hs, CxData.tC_eq, CxData.jL_toL]
      rfl
    rw [e1]
    refine ⟨?_, ?_⟩
    · have h1 := (GlobalTheory.T.goodProjector_unitaryFormsModel_laws R.toRealDat F.lv2 hcore hirr i).2.2.2 A3.A.μ0
        (Tw.out (s := twAt D.what₂.embLL A3.A.v0) ((R.toCx3 F).jL i A3.A.μ0 (F.cr.toL (R.toCx3 F).zs false i A3.A.μ0 (Pi.single k 1))))
      have h2 : cj (twAt D.what₂.embLL A3.A.v0) (R.phs i) • R.thG i A3.A.μ0
          (Tw.out (s := twAt D.what₂.embLL A3.A.v0) ((R.toCx3 F).jL i A3.A.μ0 (F.cr.toL (R.toCx3 F).zs false i A3.A.μ0 (Pi.single k 1)))) ∈
            LinearMap.range (GlobalTheory.Hk3.eH R.toRealDat i) :=
        Submodule.smul_mem _ _ ⟨_, h1⟩
      exact h2
    · rw [typeSubspace]
      refine mem_iInf_ker_of_eigen _ _ _ _ _ fun h => ?_
      have hop : A3.fam3.amb3.opL i A3.A.μ0 (Sum.inr (h : G)) (F.cr.toL (R.toCx3 F).zs false i A3.A.μ0 (Pi.single k 1)) =
          ((F.ψ0⁻¹ h : D.what₂.LLˣ) : D.what₂.LL) • F.cr.toL (R.toCx3 F).zs false i A3.A.μ0 (Pi.single k 1) := by
        have e := Formalism.IndefR.CxPass.LevelOperators.range_toF (A3.A.fam.L i A3.A.μ0) (A3.A.fam.lvlA F.P0 F.ψ0)
          ((R.toCx3 F).zs.Zl i A3.A.μ0)
        have m : (A3.A.fam.L i A3.A.μ0).toF (A3.A.fam.lvlA F.P0 F.ψ0) ((R.toCx3 F).zs.Zl i A3.A.μ0) (Pi.single k 1) ∈
            LinearMap.range ((A3.A.fam.L i A3.A.μ0).toF (A3.A.fam.lvlA F.P0 F.ψ0) ((R.toCx3 F).zs.Zl i A3.A.μ0)) :=
          ⟨_, rfl⟩
        rw [e] at m
        have m2 := m.2
        rw [Formalism.IndefR.CxPass.LevelOperators.goodR_eq] at m2
        exact Formalism.IndefR.CxPass.LevelOperators.opF_goodAt_type _ _ hirr F.P0 F.ψ0⁻¹ h _ m2
      refine (hGE.2 i A3.A.μ0 (h : G) (F.cr.toL (R.toCx3 F).zs false i A3.A.μ0 (Pi.single k 1))).symm.trans ?_
      rw [hop, map_smulₛₗ, map_smul]
      rfl
  have hinjL : Function.Injective (F.cr.toL (R.toCx3 F).zs false i A3.A.μ0) :=
    Formalism.L2.DIV.BlockDat.toF_injective _ _ _
  have hM : (R.toCx3 F).liftMat F.cr false i A3.A.μ0 *ᵥ x ≠ 0 := fun h0 =>
    hx0 (liftMat_inj (R.toCx3 F) F.cr false (RealDat3.kFormL_of (RealDat3.characterisation_of_weak hC hE).models)
      (lift_coordinates_in_subspaces _ false) hT (RealDat3.kForm_of hU false) (RealDat3.ewNorm false)
      (Formalism.IndefR.Links.RealDat.nP_pos false) i A3.A.μ0 hinjL hcol x h0)
  have hw : (R.toCx3 F).wC false i v (cpt v.embedding ((R.toCx3 F).liftMat F.cr false i A3.A.μ0 *ᵥ x)) ≠ 0 := by
    intro h0
    have h1 := Formalism.IndefR.Rat.lin_injective _ ((RealDat3.kForm_of hU false) i v).1 (h0.trans (map_zero _).symm)
    apply hM
    funext l
    have := congrFun h1 l
    simpa [cpt] using this
  exact pos_of_inner _ v x _ hw _ key
end GlobalTheory.PosScalRed
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) {s : ℕ}, A3.fam3.Ok3 s → R.WeakCharacterisation F → R.toRealDat.ExAt → (0 < R.kap ∧ ∀ i t p, 0 < R.lam3 i t p A3.A.v0) → (R.toCx3 F).GalD F.cr false → R.toRealDat.LUnif → Formalism.IndefR.Rat.LiftTestB (R.toCx3 F) false → R.PGEquiv F → R.PPos := by
  first | exact @GlobalTheory.PosScalRed.posScal_of_galD | exact GlobalTheory.PosScalRed.posScal_of_galD | (intros; apply GlobalTheory.PosScalRed.posScal_of_galD <;> assumption)
