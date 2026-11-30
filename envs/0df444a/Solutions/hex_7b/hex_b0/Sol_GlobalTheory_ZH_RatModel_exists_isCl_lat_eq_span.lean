-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.exists_isCl_lat_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:02.520139+00:00
-- url     : https://prove2.me/submissions/f65ae47b-aebb-4893-99dc-9cc8f8e53312

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveClosureIsProjOver
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveLatticeTwistGenerated
import Theorems.hex_44.hex_cb.Thm_GlobalTheory_ZH_RatModel_exists_isCl_of_isProjOver
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ca.hex_c5.Thm_GlobalTheory_ZH_RatModel_exists_forall_mul_pow_mem_O
import Theorems.hex_76.hex_74.Thm_GlobalTheory_ZH_RatModel_exists_forall_mul_prod_div_pow_mem_O
import Theorems.hex_4f.hex_be.Thm_GlobalTheory_ZH_RatModel_noetherianSpace_of_isNoetherianRing
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
namespace GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
variable {J : Type} [Fintype J] [DecidableEq J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry in
open scoped CategoryTheory.Obj in
attribute [local instance] Over.cartesianMonoidalCategory in
open Classical in
attribute [local instance] MvPolynomial.gradedAlgebra in
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : _root_.GlobalTheory.ZH.RatModel o Ω} in
private theorem mem_span_range_iff_vecMul_inv_mem {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
    {J : Type} [Fintype J] [DecidableEq J]
    (R : Subalgebra o Ω) (b : Matrix J J Ω) (hb : b.det ≠ 0) (w : J → Ω) :
    w ∈ Submodule.span R (Set.range b) ↔ ∀ k, Matrix.vecMul w b⁻¹ k ∈ R := by
  have hu : IsUnit b.det := isUnit_iff_ne_zero.mpr hb
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      intro k
      have hrow : Matrix.vecMul (b r) b⁻¹ = Pi.single r 1 := by
        funext j
        have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv b hu) r) j
        rw [Matrix.mul_apply] at h1
        simp only [Matrix.vecMul, dotProduct]
        rw [h1, Matrix.one_apply]
        by_cases hrj : r = j
        · subst hrj; simp
        · simp [hrj, Pi.single_apply, Ne.symm hrj]
      rw [hrow]
      by_cases hkr : k = r
      · subst hkr; simp [R.one_mem]
      · simp [Pi.single_apply, hkr, R.zero_mem]
    | zero => intro k; simp [R.zero_mem]
    | add x y _ _ hx hy =>
      intro k
      rw [Matrix.add_vecMul]
      exact R.add_mem (hx k) (hy k)
    | smul c x _ hx =>
      intro k
      have hsm : Matrix.vecMul (c • x) b⁻¹ = (c : Ω) • Matrix.vecMul x b⁻¹ := by
        rw [← Matrix.smul_vecMul]; rfl
      rw [hsm, Pi.smul_apply, smul_eq_mul]
      exact R.mul_mem c.2 (hx k)
  · intro hc
    have hw : w = Matrix.vecMul (Matrix.vecMul w b⁻¹) b := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul b hu, Matrix.vecMul_one]
    rw [hw, Matrix.vecMul_eq_sum]
    refine Submodule.sum_mem _ (fun k _ => ?_)
    have hsm : Matrix.vecMul w b⁻¹ k • b k = (⟨_, hc k⟩ : R) • b k := rfl
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
end GlobalTheory.ZH.RatModel
end
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
variable {J : Type} [Fintype J] [DecidableEq J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
attribute [local instance] MvPolynomial.gradedAlgebra
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : _root_.GlobalTheory.ZH.RatModel o Ω}
variable {J : Type} [Fintype J] [DecidableEq J]
namespace GlobalTheory.ZH.RatModel
namespace _root_.GlobalTheory.ZH.RatModel
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω]
    [IsNoetherianRing o] (M : _root_.GlobalTheory.ZH.RatModel o Ω), _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsProjOver M.s → ∀ (J : Type) [Fintype J]
    (EE : M.Lat J), ∃ (n : ℕ) (t : Fin (n + 1) → Ω) (e m : ℕ) (v : Fin m → J → Ω),
    M.IsCl t ∧ ∀ z i, M.Div t i z →
      EE.E z = Submodule.span (M.O z)
        (Set.range fun k j => v k j / t i ^ e) := by
  intro o Ω _ _ _ _ M hproj J _ EE
  obtain ⟨n, t, hcl⟩ := _root_.GlobalTheory.ZH.RatModel.exists_isCl_of_isProjOver hproj
  have hcl' := hcl
  unfold _root_.GlobalTheory.ZH.RatModel.IsCl at hcl'
  obtain ⟨hdiv, hchart⟩ := hcl'
  unfold _root_.GlobalTheory.ZH.RatModel.HasDiv at hdiv
  have hdivne : ∀ {i z}, M.Div t i z → t i ≠ 0 := by
    intro i z h
    unfold _root_.GlobalTheory.ZH.RatModel.Div at h
    exact h.1
  have hdivratio : ∀ {i z} (j : Fin (n + 1)), M.Div t i z →
      t j / t i ∈ M.O z := by
    intro i z j h
    unfold _root_.GlobalTheory.ZH.RatModel.Div at h
    exact h.2 j
  have hD : ∀ i, ∃ U : M.Z.Opens, (∀ z, z ∈ U ↔ M.Div t i z) ∧
      (t i ≠ 0 → IsAffineOpen U) := by
    intro i
    by_cases hi : t i ≠ 0
    · obtain ⟨U, hU, hUeq, _⟩ := hchart i hi
      refine ⟨U, fun z => ?_, fun _ => hU⟩
      rw [← SetLike.mem_coe, hUeq]
      rfl
    · refine ⟨⊥, fun z => ⟨fun h => absurd h (by simp), fun h => absurd (hdivne h) hi⟩, fun h => absurd h hi⟩
  choose D hDmem hDaff using hD
  have hloc : ∀ z : M.Z, ∃ (U : M.Z.Opens) (b : Matrix J J Ω) (i : Fin (n + 1)) (f : Γ(M.Z, D i)),
      z ∈ M.Z.basicOpen f ∧ M.Z.basicOpen f ≤ U ∧ b.det ≠ 0 ∧ t i ≠ 0 ∧
      ∀ z' ∈ U, EE.E z' = Submodule.span (M.O z') (Set.range b) := by
    intro z
    obtain ⟨U, b, hzU, hb, hspan⟩ := EE.loc z
    obtain ⟨i, hi⟩ := hdiv z
    have hzD : z ∈ D i := (hDmem i z).2 hi
    obtain ⟨f, hfle, hzf⟩ := (hDaff i (hdivne hi)).exists_basicOpen_le (V := D i ⊓ U) ⟨z, hzD, hzU⟩ hzD
    exact ⟨U, b, i, f, hzf, hfle.trans inf_le_right, hb, hdivne hi, hspan⟩
  choose Uz bz iz fz hzmem hzle hzdet hzti hzspan using hloc

  set u : M.Z → Ω := fun z => _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.valF M.pt (D (iz z)) (fz z) with hu_def
  have hu_mem : ∀ z z', z' ∈ D (iz z) → u z ∈ M.O z' :=
    fun z z' hz' => _root_.GlobalTheory.ZH.RatModel.valF_mem_O hz' (fz z)
  have hzD : ∀ z, z ∈ D (iz z) := fun z => (M.Z.basicOpen_le (fz z)) (hzmem z)
  have hu_unit : ∀ z z' (hz' : z' ∈ D (iz z)), z' ∈ M.Z.basicOpen (fz z) ↔
      (u z ≠ 0 ∧ (u z)⁻¹ ∈ M.O z') := by
    intro z z' hz'
    rw [← _root_.GlobalTheory.ZH.RatModel.isUnit_valF_iff hz' (fz z), _root_.GlobalTheory.ZH.RatModel.isUnit_O_iff]
  have hu_ne : ∀ z, u z ≠ 0 := fun z => ((hu_unit z z (hzD z)).1 (hzmem z)).1
  have hu_inv : ∀ z z', z' ∈ M.Z.basicOpen (fz z) → (u z)⁻¹ ∈ M.O z' :=
    fun z z' h => ((hu_unit z z' ((M.Z.basicOpen_le (fz z)) h)).1 h).2

  haveI := M.noetherianSpace_of_isNoetherianRing
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun z => (M.Z.basicOpen (fz z) : Set M.Z))
    (fun z => (M.Z.basicOpen (fz z)).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hzmem x⟩)
  have hcover : ∀ z : M.Z, ∃ z₀ ∈ F, z ∈ M.Z.basicOpen (fz z₀) := by
    intro z
    have := hF (Set.mem_univ z)
    simp only [Set.mem_iUnion] at this
    obtain ⟨z₀, hz₀, h⟩ := this
    exact ⟨z₀, hz₀, h⟩

  have hcoord : ∀ z₁ z', z' ∈ Uz z₁ → ∀ w : J → Ω, w ∈ EE.E z' ↔
      ∀ k, Matrix.vecMul w (bz z₁)⁻¹ k ∈ M.O z' := by
    intro z₁ z' hz' w
    rw [hzspan z₁ z' hz']
    exact mem_span_range_iff_vecMul_inv_mem _ _ (hzdet z₁) w
  have hrow : ∀ z₀ r z', z' ∈ Uz z₀ → bz z₀ r ∈ EE.E z' := by
    intro z₀ r z' hz'
    rw [hzspan z₀ z' hz']
    exact Submodule.subset_span ⟨r, rfl⟩

  have h1 : ∀ z₀ r z₁ k, ∃ C₀ : ℕ, ∀ C ≥ C₀, ∀ z' ∈ D (iz z₀) ⊓ Uz z₁,
      Matrix.vecMul (bz z₀ r) (bz z₁)⁻¹ k * u z₀ ^ C ∈ M.O z' := by
    intro z₀ r z₁ k
    refine _root_.GlobalTheory.ZH.RatModel.exists_forall_mul_pow_mem_O (D (iz z₀) ⊓ Uz z₁) (hu_ne z₀)
      (fun z' hz' => hu_mem z₀ z' hz'.1) (fun z' hz' hinv => ?_)
    have hb : z' ∈ M.Z.basicOpen (fz z₀) := ((hu_unit z₀ z' hz'.1).2 ⟨hu_ne z₀, hinv⟩)
    exact (hcoord z₁ z' hz'.2 _).1 (hrow z₀ r z' (hzle z₀ hb)) k
  choose C1 hC1 using h1
  set C : ℕ := (F ×ˢ F ×ˢ (Finset.univ : Finset J) ×ˢ (Finset.univ : Finset J)).sup
    (fun p => C1 p.1 p.2.2.1 p.2.1 p.2.2.2) with hC_def
  have hC : ∀ z₀ ∈ F, ∀ z₁ ∈ F, ∀ r k, C1 z₀ r z₁ k ≤ C := by
    intro z₀ hz₀ z₁ hz₁ r k
    rw [hC_def]
    exact Finset.le_sup (f := fun p : M.Z × M.Z × J × J => C1 p.1 p.2.2.1 p.2.1 p.2.2.2)
      (b := (z₀, z₁, r, k)) (Finset.mem_product.2 ⟨hz₀, Finset.mem_product.2 ⟨hz₁,
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩)

  have h2 : ∀ z₀ r (i : Fin (n + 1)) z₁ k, ∃ C₀ : ℕ, z₀ ∈ F → z₁ ∈ F → ∀ e ≥ C₀, ∀ z' ∈ D i ⊓ Uz z₁,
      Matrix.vecMul (bz z₀ r) (bz z₁)⁻¹ k * u z₀ ^ C * (t (iz z₀) / t i) ^ e ∈
        M.O z' := by
    intro z₀ r i z₁ k
    by_cases hmem : z₀ ∈ F ∧ z₁ ∈ F
    · obtain ⟨C₀, hC₀⟩ := _root_.GlobalTheory.ZH.RatModel.exists_forall_mul_prod_div_pow_mem_O o Ω M (Fin (n + 1)) t
        (D i ⊓ Uz z₁) i (fun z' hz' => (hDmem i z').1 hz'.1) {iz z₀}
        (Matrix.vecMul (bz z₀ r) (bz z₁)⁻¹ k * u z₀ ^ C)
        (fun z' hz' hI => hC1 z₀ r z₁ k C (hC z₀ hmem.1 z₁ hmem.2 r k) z'
          ⟨(hDmem (iz z₀) z').2 (hI _ (Finset.mem_singleton_self _)), hz'.2⟩)
        (fun j hj => by rw [Finset.mem_singleton.1 hj]; exact hzti z₀)
      refine ⟨C₀, fun _ _ e he z' hz' => ?_⟩
      have := hC₀ e he z' hz'
      rwa [Finset.prod_singleton] at this
    · exact ⟨0, fun h₀ h₁ => absurd ⟨h₀, h₁⟩ hmem⟩
  choose C2 hC2 using h2
  set e : ℕ := (F ×ˢ (Finset.univ : Finset J) ×ˢ (Finset.univ : Finset (Fin (n + 1))) ×ˢ F ×ˢ
    (Finset.univ : Finset J)).sup (fun p => C2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) with he_def
  have he : ∀ z₀ ∈ F, ∀ z₁ ∈ F, ∀ r i k, C2 z₀ r i z₁ k ≤ e := by
    intro z₀ hz₀ z₁ hz₁ r i k
    rw [he_def]
    exact Finset.le_sup (f := fun p : M.Z × J × Fin (n + 1) × M.Z × J =>
        C2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (b := (z₀, r, i, z₁, k)) (Finset.mem_product.2 ⟨hz₀, Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨hz₁, Finset.mem_univ _⟩⟩⟩⟩)

  let gen : F × J → J → Ω := fun p j => bz p.1 p.2 j * u p.1 ^ C * t (iz p.1) ^ e
  let eqv := Fintype.equivFin (F × J)
  refine ⟨n, t, e, Fintype.card (F × J), fun k => gen (eqv.symm k), hcl, fun z i hzi => ?_⟩
  have hti : t i ≠ 0 := hdivne hzi
  have hgen : ∀ p : F × J, (fun j => gen p j / t i ^ e) =
      (u p.1 ^ C * (t (iz p.1) / t i) ^ e) • bz p.1 p.2 := by
    intro p
    funext j
    simp only [gen, Pi.smul_apply, smul_eq_mul, div_pow]
    field_simp
  have hrange : (Set.range fun k j => gen (eqv.symm k) j / t i ^ e) =
      Set.range fun p : F × J => fun j => gen p j / t i ^ e := by
    ext w
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨eqv.symm k, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨eqv p, by simp⟩
  rw [hrange]
  apply le_antisymm
  ·
    obtain ⟨z₀, hz₀F, hz₀⟩ := hcover z
    rw [hzspan z₀ z (hzle z₀ hz₀)]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, rfl⟩
    set g : Ω := u z₀ ^ C * (t (iz z₀) / t i) ^ e with hg
    have htz₀ : t (iz z₀) ≠ 0 := hzti z₀
    have hg_ne : g ≠ 0 := mul_ne_zero (pow_ne_zero _ (hu_ne z₀)) (pow_ne_zero _ (div_ne_zero htz₀ hti))
    have hdz₀ : M.Div t (iz z₀) z :=
      (hDmem (iz z₀) z).1 ((M.Z.basicOpen_le (fz z₀)) hz₀)
    have hg_inv : g⁻¹ ∈ M.O z := by
      have h3 : g⁻¹ = (u z₀)⁻¹ ^ C * (t i / t (iz z₀)) ^ e := by
        rw [hg, mul_inv, ← inv_pow, ← inv_pow, inv_div]
      rw [h3]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hu_inv z₀ z hz₀) _)
        (Subalgebra.pow_mem _ (hdivratio i hdz₀) _)
    have hb : bz z₀ r = (⟨g⁻¹, hg_inv⟩ : M.O z) •
        (fun j => gen (⟨z₀, hz₀F⟩, r) j / t i ^ e) := by
      rw [hgen]
      show bz z₀ r = g⁻¹ • (g • bz z₀ r)
      rw [smul_smul, inv_mul_cancel₀ hg_ne, one_smul]
    rw [hb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨z₀, hz₀F⟩, r), rfl⟩)
  ·
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨z₁, hz₁F, hz₁⟩ := hcover z
    have hzU : z ∈ Uz z₁ := hzle z₁ hz₁
    rw [SetLike.mem_coe, hcoord z₁ z hzU]
    intro k
    dsimp only
    rw [hgen p, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
    have := hC2 p.1 p.2 i z₁ k p.1.2 hz₁F e (he p.1 p.1.2 z₁ hz₁F p.2 i k) z ⟨(hDmem i z).2 hzi, hzU⟩
    convert this using 1
    ring
end _root_.GlobalTheory.ZH.RatModel
end GlobalTheory.ZH.RatModel
