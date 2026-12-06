-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.liftCusp_mem_of_le_translateSpanCusp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:23:52.552124+00:00
-- url     : https://prove2.me/submissions/36dd9a0d-2465-4921-8413-ba92d9847a88

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_5b.hex_4c.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_IsInvariantIffCommuteStarProjection
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ad.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coeFn_cuspToL2
import Theorems.hex_b9.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_centralSection_mul_mem_normOneGL
import Theorems.hex_1a.hex_cc.Thm_GroundTheory_Automorphic_GL2Classical_centralSection_of_mem_translateSpanCusp
import Theorems.hex_27.hex_cd.Thm_GroundTheory_Automorphic_GL2Classical_coe_finRepCusp_apply
import Theorems.hex_74.hex_d5.Thm_GroundTheory_Automorphic_GL2Classical_coe_mem_translateSpan
import Theorems.hex_82.hex_11.Thm_GroundTheory_Automorphic_GL2Classical_coe_rightTranslate_apply
import Theorems.hex_94.hex_33.Thm_GroundTheory_Automorphic_GL2Classical_coe_sum_heckeFin
import Theorems.hex_49.hex_d2.Thm_GroundTheory_Automorphic_GL2Classical_eq_smul_of_eigen
import Theorems.hex_7b.hex_94.Thm_GroundTheory_Automorphic_GL2Classical_exists_cuspForm_of_mem_translateSpan
import Theorems.hex_08.hex_8c.Thm_GroundTheory_Automorphic_GL2Classical_finiteDimensional_translateSpanCusp_fixed
import Theorems.hex_4d.hex_1a.Thm_GroundTheory_Automorphic_GL2Classical_finite_range_of_isOpen_stabilizer
import Theorems.hex_dc.hex_5c.Thm_GroundTheory_Automorphic_GL2Classical_heckeCusp_toSlashInvariantForm
import Theorems.hex_60.hex_00.Thm_GroundTheory_Automorphic_GL2Classical_heckeSum_liftEquiv
import Theorems.hex_44.hex_f9.Thm_GroundTheory_Automorphic_GL2Classical_isCompact_Gamma0Level
import Theorems.hex_f3.hex_c5.Thm_GroundTheory_Automorphic_GL2Classical_mem_of_stable_of_eigen
import Theorems.hex_cb.hex_bf.Thm_GroundTheory_Automorphic_GL2Classical_translateSpanCusp_le_smoothVectors
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_f7.hex_35.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_rightTranslate
import Theorems.hex_ba.hex_95.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_eq_lintegral_automorphize
import Theorems.hex_b6.hex_62.Thm_GroundTheory_Automorphic_RightCosetSpace_measurePreserving_rightMul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
theorem coe_cuspRep_apply (g : Reduction.normOneGL K n) (v : cuspidalL2 μ) :
    ((cuspRep μ g v : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ)) =
      RightCosetSpace.rightTranslate Γ₁ μ g (v : Lp ℂ 2 (quotientMeasure Γ₁ μ)) := rfl
end CuspidalSpectrum
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
end CuspidalSpectrum
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
theorem cuspToL2_rightTranslate (g : Reduction.normOneGL K n) (φ ψ : cuspForms K n)
    (hψ : (ψ : AdelicGLn.AdelicGL K n → ℂ) =
      Automorphic.rightTranslate (g : AdelicGLn.AdelicGL K n) (φ : AdelicGLn.AdelicGL K n → ℂ)) :
    cuspToL2 μ ψ = cuspRep μ g (cuspToL2 μ φ) := by
  refine Subtype.ext ?_
  rw [coe_cuspRep_apply]
  have h1 := (measurePreserving_rightMul μ g).quasiMeasurePreserving.ae_eq (coeFn_cuspToL2 μ φ)
  have h2 : cuspQuot ψ.2.1.isLeftInvariant =
      fun q => cuspQuot φ.2.1.isLeftInvariant (rightMul Γ₁ g q) := by
    funext q
    obtain ⟨y, rfl⟩ := mk_surjective Γ₁ q
    rw [rightMul_mk, cuspQuot_mk, cuspQuot_mk, hψ]
    rfl
  refine Lp.ext ((coeFn_cuspToL2 μ ψ).trans ?_)
  rw [h2]
  exact h1.symm.trans (coeFn_rightTranslate Γ₁ μ g _).symm
end CuspidalSpectrum
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set Matrix MeasureTheory
open scoped NumberField.AdeleRing RestrictedProduct ENNReal
open GroundTheory.Global GroundTheory.Global.IdeleGroup
namespace GroundTheory.Automorphic
noncomputable section
namespace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Reduction
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set Matrix MeasureTheory
open scoped NumberField.AdeleRing RestrictedProduct ENNReal
open GroundTheory.Global GroundTheory.Global.IdeleGroup
namespace GroundTheory.Automorphic
noncomputable section
namespace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Reduction
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set Matrix MeasureTheory
open scoped NumberField.AdeleRing RestrictedProduct ENNReal
open GroundTheory.Global GroundTheory.Global.IdeleGroup
namespace GroundTheory.Automorphic
noncomputable section
namespace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Reduction
end
end GroundTheory.Automorphic
end
section
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
theorem cuspToL2_finRepCusp (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (g : FiniteAdelicGL ℚ 2) :
    ∃ y : Reduction.normOneGL ℚ 2, ∀ ψ ∈ translateSpanCusp f,
      cuspToL2 μ (finRepCusp ℚ 2 g ψ) = cuspRep μ y (cuspToL2 μ ψ) := by
  have hex : ∃ (s : {r : ℝ // 0 < r}) (y : AdelicGL ℚ 2), y ∈ Reduction.normOneGL ℚ 2 ∧
      AutomorphicForm.finEmb ℚ 2 g = Reduction.centralSection ℚ 2 s * y :=
    CuspidalSpectrum.exists_centralSection_mul_mem_normOneGL _
  obtain ⟨s, y, hy, hxy⟩ := hex
  refine ⟨⟨y, hy⟩, fun ψ hψ => ?_⟩
  refine cuspToL2_rightTranslate μ ⟨y, hy⟩ ψ (finRepCusp ℚ 2 g ψ) ?_
  funext x
  rw [coe_finRepCusp_apply, coe_rightTranslate_apply]
  change (ψ : AdelicGL ℚ 2 → ℂ) (x * finEmb ℚ 2 g) = (ψ : AdelicGL ℚ 2 → ℂ) (x * y)
  rw [hxy, ← mul_assoc, ← Reduction.centralSection_mul_comm, mul_assoc,
    centralSection_of_mem_translateSpanCusp f hψ]
end GL2Classical
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
section Topology
variable [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]
end Topology
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
section Topology
variable [TopologicalSpace G] [IsTopologicalGroup G]
section Measure
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [DiscreteTopology Γ]
variable [LocallyCompactSpace G] [T2Space G]
end Measure
end Topology
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant]
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
theorem cuspToL2_eq_zero_iff (φ : cuspForms K n) :
    cuspToL2 μ φ = 0 ↔ ∀ x ∈ Reduction.normOneGL K n, (φ : AdelicGLn.AdelicGL K n → ℂ) x = 0 := by
  constructor
  · intro h x hx
    have h1 : cuspQuot φ.2.1.isLeftInvariant =ᵐ[quotientMeasure Γ₁ μ] 0 := by
      refine (coeFn_cuspToL2 μ φ).symm.trans ?_
      rw [h]
      exact Lp.coeFn_zero _ _ _
    have h2 : (fun y : Reduction.normOneGL K n => (φ : AdelicGLn.AdelicGL K n → ℂ) y) =ᵐ[μ] 0 :=
      (quasiMeasurePreserving_mk Γ₁ μ).ae_eq h1
    have h3 := (Continuous.ae_eq_iff_eq μ (φ.2.1.continuous.comp continuous_subtype_val)
      continuous_const).1 h2
    exact congrFun h3 ⟨x, hx⟩
  · intro h
    refine Subtype.ext ?_
    rw [Submodule.coe_zero]
    refine Lp.ext ((coeFn_cuspToL2 μ φ).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
    refine Eventually.of_forall fun q => ?_
    obtain ⟨y, rfl⟩ := mk_surjective Γ₁ q
    exact h y y.2
end CuspidalSpectrum
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
theorem injOn_cuspToL2 :
    Set.InjOn (cuspToL2 μ) {φ : cuspForms K n | ∀ (s : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n),
      (φ : AdelicGLn.AdelicGL K n → ℂ) (Reduction.centralSection K n s * x) =
        (φ : AdelicGLn.AdelicGL K n → ℂ) x} := by
  intro φ hφ ψ hψ h
  have h0 : cuspToL2 μ (φ - ψ) = 0 := by
    rw [LinearMap.map_sub]
    exact sub_eq_zero.2 h
  rw [cuspToL2_eq_zero_iff] at h0
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨s, y, hy, rfl⟩ := exists_centralSection_mul_mem_normOneGL x
  rw [hφ s y, hψ s y, ← sub_eq_zero]
  exact h0 y hy
end CuspidalSpectrum
end
end GroundTheory.Automorphic
end
section
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
theorem eq_zero_of_cuspFormLp_eq_zero (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    {v : cuspForms ℚ 2} (hv : v ∈ translateSpanCusp f) (h0 : cuspToL2 μ v = 0) : v = 0 :=
  injOn_cuspToL2 μ (fun s x => centralSection_of_mem_translateSpanCusp f hv s x)
    (fun _ _ => rfl) (h0.trans (map_zero _).symm)
end GL2Classical
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped Pointwise MatrixGroups ModularForm
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {k : ℤ}
variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]
end GL2Classical
end
end GroundTheory.Automorphic
end
section
noncomputable section
namespace GroundTheory.Automorphic
open Set Filter Topology
section General
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)
variable [TopologicalSpace G]
variable [IsTopologicalGroup G]
variable {ρ}
end General
end GroundTheory.Automorphic
end
end
section
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
theorem liftCusp_mem_of_le_translateSpanCusp_alt (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (ev : ℕ → ℂ) (hf : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k f = ev p • f)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) (Y : Submodule ℂ (cuspForms ℚ 2)) (hYT : Y ≤ translateSpanCusp f)
    (hY : ∀ g, ∀ y ∈ Y, finRepCusp ℚ 2 g y ∈ Y) (hY0 : Y ≠ ⊥) : liftCusp f ∈ Y := by
  have hex : ∀ g : FiniteAdelicGL ℚ 2, ∃ y : Reduction.normOneGL ℚ 2, ∀ ψ ∈ translateSpanCusp f,
      cuspToL2 μ (finRepCusp ℚ 2 g ψ) = cuspRep μ y (cuspToL2 μ ψ) := fun g => cuspToL2_finRepCusp μ f g
  have hφS : ∀ j : {p : ℕ // p.Prime}, ∑ g ∈ @heckeFin N j.1 ⟨j.2.ne_zero⟩, finRepCusp ℚ 2 g (liftCusp f) =
      (heckeConst j.1 k * ev j.1) • liftCusp f := by
    rintro ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    apply Subtype.ext
    rw [coe_sum_heckeFin]
    change heckeSum N p (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) = _
    rw [heckeSum_liftEquiv, ← heckeCusp_toSlashInvariantForm, hf p]
    have e : (ev p • f).toSlashInvariantForm = ev p • f.toSlashInvariantForm := rfl
    rw [e, map_smul, Submodule.coe_smul, Submodule.coe_smul, mul_smul]
    rfl
  have hP : ∀ z ∈ translateSpanCusp f, (∀ u : Gamma0Level N, finRepCusp ℚ 2 u z = z) →
      (∀ j : {p : ℕ // p.Prime}, ∑ g ∈ @heckeFin N j.1 ⟨j.2.ne_zero⟩, finRepCusp ℚ 2 g z =
        (heckeConst j.1 k * ev j.1) • z) → ∃ c : ℂ, z = c • liftCusp f := by
    intro z hzT hzK hzE
    obtain ⟨F, hF⟩ := exists_cuspForm_of_mem_translateSpan f (coe_mem_translateSpan f hzT)
      (fun u hu => congrArg Subtype.val (hzK ⟨u, hu⟩))
    have hFe : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k F = ev p • F := by
      intro p hp
      have : NeZero p := ⟨hp.out.ne_zero⟩
      have h1 : heckeSum N p (z : AdelicGL ℚ 2 → ℂ) = (heckeConst p k * ev p) • (z : AdelicGL ℚ 2 → ℂ) := by
        rw [← coe_sum_heckeFin]
        have := congrArg Subtype.val (hzE ⟨p, hp.out⟩)
        exact this
      rw [← hF, heckeSum_liftEquiv, mul_smul] at h1
      have h2 := smul_right_injective _ (heckeConst_ne_zero (k := k) p) h1
      have h3 : liftEquiv N k (heckeSlash N p k F.toSlashInvariantForm) =
          liftEquiv N k (ev p • F.toSlashInvariantForm) := by
        apply Subtype.ext
        rw [map_smul, Submodule.coe_smul]
        exact h2
      have h4 := (liftEquiv N k).injective h3
      ext w
      exact congrArg (fun G : SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k => G w) h4
    obtain ⟨c, hc⟩ : ∃ c : ℂ, F = c • f := ⟨_, eq_smul_of_eigen f F ev hf hFe hf1⟩
    subst hc
    refine ⟨c, Subtype.ext ?_⟩
    rw [← hF]
    have e : (c • f).toSlashInvariantForm = c • f.toSlashInvariantForm := rfl
    rw [e, map_smul, Submodule.coe_smul, Submodule.coe_smul]
    rfl
  have key := mem_of_stable_of_eigen (ρ := finRepCusp ℚ 2) (ι := cuspToL2 μ) (T := translateSpanCusp f)
    (φ := liftCusp f) (K := Gamma0Level N) (J := {p : ℕ // p.Prime})
    (S := fun j => @heckeFin N j.1 ⟨j.2.ne_zero⟩) (ev := fun j => heckeConst j.1 k * ev j.1)
  have k2 := key rfl (fun v hv h0 => eq_zero_of_cuspFormLp_eq_zero μ f hv h0)
  have hunit : ∀ g : FiniteAdelicGL ℚ 2, ∀ v ∈ translateSpanCusp f, ∀ w ∈ translateSpanCusp f,
      @inner ℂ (cuspidalL2 μ) InnerProductSpace.toInner (cuspToL2 μ (finRepCusp ℚ 2 g v))
        (cuspToL2 μ (finRepCusp ℚ 2 g w)) =
      @inner ℂ (cuspidalL2 μ) InnerProductSpace.toInner (cuspToL2 μ v) (cuspToL2 μ w) := by
    intro g v hv w hw
    have hy := (hex g).choose_spec
    exact (congrArg₂ (fun a b : cuspidalL2 μ => @inner ℂ (cuspidalL2 μ) InnerProductSpace.toInner a b)
      (hy v hv) (hy w hw)).trans (UnitaryRep.inner_map_map _ _ _ _)
  exact k2 hunit (fun u => Subtype.ext (funext fun x => (liftEquiv N k f.toSlashInvariantForm).2.right_level x u u.2))
    (fun v hv => finite_range_of_isOpen_stabilizer _ (mem_smoothVectors.1 (translateSpanCusp_le_smoothVectors f hv)) _
      (isCompact_Gamma0Level N))
    (finiteDimensional_translateSpanCusp_fixed f) hφS hP Y hYT hY hY0
end GL2Classical
end
end GroundTheory.Automorphic
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
theorem solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (ev : ℕ → ℂ) (hf : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k f = ev p • f)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) (Y : Submodule ℂ (cuspForms ℚ 2)) (hYT : Y ≤ translateSpanCusp f)
    (hY : ∀ g, ∀ y ∈ Y, finRepCusp ℚ 2 g y ∈ Y) (hY0 : Y ≠ ⊥) : liftCusp f ∈ Y := by
  exact liftCusp_mem_of_le_translateSpanCusp_alt Measure.haar f ev hf hf1 Y hYT hY hY0
