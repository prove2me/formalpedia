-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.exists_char_ne_one_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:02:10.386033+00:00
-- url     : https://prove2.me/submissions/b652e755-0be2-4374-ab97-c5dcd24122d5

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_bc.hex_2c.Thm_GroundTheory_Automorphic_CompactAbelianFourier_exists_char_of_translate
import Theorems.hex_0a.hex_3a.Thm_GroundTheory_Automorphic_CompactAbelianFourier_isCompactOperator_convOp
import Theorems.hex_e7.hex_6d.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convFun_apply
import Theorems.hex_f2.hex_1f.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convFun_smul
import Theorems.hex_ff.hex_31.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convOp_ae
import Theorems.hex_f6.hex_24.Thm_GroundTheory_Automorphic_CompactAbelianFourier_convFun_transl
import Theorems.hex_50.hex_8e.Thm_GroundTheory_Automorphic_CompactAbelianFourier_isSelfAdjoint_convOp
import Theorems.hex_a9.hex_22.Thm_GroundTheory_Automorphic_CompactAbelianFourier_diffForm_apply
import Theorems.hex_24.hex_ac.Thm_GroundTheory_Automorphic_CompactAbelianFourier_inner_symTransl
import Theorems.hex_01.hex_03.Thm_GroundTheory_Automorphic_CompactAbelianFourier_commute_symTransl
import Theorems.hex_a4.hex_12.Thm_GroundTheory_Automorphic_CompactAbelianFourier_commute_convOp_symTransl
import Theorems.hex_9f.hex_6f.Thm_GroundTheory_Automorphic_CompactSelfAdjoint_exists_hilbertBasis_eigenvectors_hasSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
variable (ψ : C(C, ℝ))
include μ
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution {g : C} (hg : g ≠ 1) : ∃ χ : C →ₜ* Circle, χ g ≠ 1 := by
  classical
  obtain ⟨W, hWo, hW1, hWW⟩ := exists_open_nhds_one_mul_subset
    (isOpen_compl_singleton.mem_nhds (Ne.symm hg) : ({g}ᶜ : Set C) ∈ 𝓝 1)
  obtain ⟨r, hr1, hr0, -, hr01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : C))) hWo.isClosed_compl
    (Set.disjoint_singleton_left.2 fun h => h hW1)
  let ψ : C(C, ℝ) := r * r.comp ⟨fun z => z⁻¹, continuous_inv⟩
  have hψ : ∀ z, ψ z = r z * r z⁻¹ := fun z => rfl
  have hψ_inv : ∀ z, ψ z⁻¹ = ψ z := fun z => by rw [hψ, hψ, inv_inv, mul_comm]
  have hr1' : r 1 = 1 := hr1 (Set.mem_singleton 1)
  have hψ1 : ψ 1 = 1 := by rw [hψ, inv_one, hr1', mul_one]
  have hψ0 : ∀ z ∉ W, ψ z = 0 := fun z hz => by rw [hψ, hr0 hz, Pi.zero_apply, zero_mul]
  have hT := isCompactOperator_convOp μ ψ
  have hT' := isSelfAdjoint_convOp μ ψ hψ_inv
  let ψc : C(C, ℂ) := ⟨fun z => (ψ z : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
  let φ₂ : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ ψc
  have hconv : ∀ x, convFun μ ψ φ₂ x = ∫ y, ((ψ (x / y) * ψ y : ℝ) : ℂ) ∂μ := by
    intro x
    rw [convFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) (𝕜 := ℂ) ψc] with y hy
    rw [hy]
    simp [ψc]
  have hl1 : convFun μ ψ φ₂ 1 = ((∫ y, ψ y ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [hconv, integral_complex_ofReal]
    congr 2
    funext y
    rw [one_div, hψ_inv, sq]
  have hlg : convFun μ ψ φ₂ g = 0 := by
    have h0 : ∀ y, ψ (g / y) * ψ y = 0 := by
      intro y
      by_cases hy : y ∈ W
      · by_cases hgy : g / y ∈ W
        · exact absurd (div_mul_cancel g y) (hWW (Set.mul_mem_mul hgy hy))
        · rw [hψ0 _ hgy, zero_mul]
      · rw [hψ0 _ hy, mul_zero]
    rw [hconv]
    simp [h0]
  have hpos : 0 < ∫ y, ψ y ^ 2 ∂μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop)
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
      (fun y => sq_nonneg _) (by simp [hψ1])
  have hℓφ : diffForm μ ψ g φ₂ ≠ 0 := by
    rw [diffForm_apply, hl1, hlg, sub_zero]
    exact_mod_cast hpos.ne'
  obtain ⟨s, b, l, hb, hTb, -, -⟩ :=
    CompactSelfAdjoint.exists_hilbertBasis_eigenvectors_hasSum hT hT'
  have hex : ∃ i, diffForm μ ψ g (b i) ≠ 0 := by
    by_contra hall
    have hall' : ∀ i, diffForm μ ψ g (b i) = 0 := fun i => by
      by_contra h
      exact hall ⟨i, h⟩
    have hs := (diffForm μ ψ g).hasSum (b.hasSum_repr φ₂)
    simp only [map_smul, hall', smul_zero] at hs
    exact hℓφ (hs.unique hasSum_zero)
  obtain ⟨i, hi⟩ := hex
  have hli : l i ≠ 0 := by
    intro h0
    apply hi
    have hz : convOp μ ψ (b i) = 0 := by rw [hTb, h0]; simp
    have hae : (convFun μ ψ (b i) : C → ℂ) =ᵐ[μ] (0 : C → ℂ) := by
      refine (convOp_ae μ ψ (b i)).symm.trans ?_
      rw [hz]
      exact Lp.coeFn_zero _ _ _
    have hcf := (Continuous.ae_eq_iff_eq μ (convFun μ ψ (b i)).continuous continuous_const).1 hae
    rw [diffForm_apply, congrFun hcf 1, congrFun hcf g]
    simp
  set T := convOp μ ψ with hTdef
  set E := eigenspace T.toLinearMap (l i : ℂ) with hEdef
  have : FiniteDimensional ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace hT _ (Complex.ofReal_ne_zero.2 hli)
  have hbE : b i ∈ E := mem_eigenspace_iff.2 (hTb i)
  have hmaps : ∀ j, Set.MapsTo (symTransl μ j) E E := by
    intro j f hf
    rw [SetLike.mem_coe, mem_eigenspace_iff] at hf ⊢
    change T (symTransl μ j f) = _
    have hc := congrArg (fun A => A f) (commute_convOp_symTransl μ ψ j).eq
    simp only [mul_apply_eq_comp] at hc
    rw [hc]
    change symTransl μ j (T f) = _
    rw [show T f = (l i : ℂ) • f from hf, map_smul]
  let Op : Bool × C → Module.End ℂ E := fun j =>
    (symTransl μ j : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).restrict (hmaps j)
  have hOp : ∀ j (x : E), ((Op j x : E) : Lp ℂ 2 μ) = symTransl μ j x := fun j x => rfl
  have hsym : ∀ j, (Op j).IsSymmetric := fun j x y => by
    rw [Submodule.coe_inner, Submodule.coe_inner, hOp, hOp]
    exact inner_symTransl μ j x y
  have hcomm : Pairwise (Function.onFun Commute Op) := by
    intro j k _
    change Op j * Op k = Op k * Op j
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hOp, hOp, hOp, hOp]
    have hc := congrArg (fun A => A (x : Lp ℂ 2 μ)) (commute_symTransl μ j k).eq
    simpa only [mul_apply_eq_comp] using hc
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hsym hcomm
  let ℓE : E →ₗ[ℂ] ℂ := (diffForm μ ψ g : Lp ℂ 2 μ →ₗ[ℂ] ℂ).comp E.subtype
  obtain ⟨γ, w, hw, hℓw⟩ : ∃ γ : Bool × C → ℂ, ∃ w ∈ ⨅ j, eigenspace (Op j) (γ j), ℓE w ≠ 0 := by
    by_contra hno
    have hle : (⨆ γ : Bool × C → ℂ, ⨅ j, eigenspace (Op j) (γ j)) ≤ LinearMap.ker ℓE :=
      iSup_le fun γ w hw => LinearMap.mem_ker.2 (by
        by_contra h
        exact hno ⟨γ, w, hw, h⟩)
    rw [htop] at hle
    exact hi (LinearMap.mem_ker.1 (hle (Submodule.mem_top (x := (⟨b i, hbE⟩ : E)))))
  have heig : ∀ j, symTransl μ j (w : Lp ℂ 2 μ) = γ j • (w : Lp ℂ 2 μ) := by
    intro j
    have h := (Submodule.mem_iInf _).1 hw j
    rw [mem_eigenspace_iff] at h
    rw [← hOp, h]
    rfl
  have htr : ∀ h : C, ∃ c : ℂ, transl μ h w = c • (w : Lp ℂ 2 μ) := by
    intro h
    refine ⟨(γ (true, h) - Complex.I * γ (false, h)) / 2, ?_⟩
    have e1 := heig (true, h)
    have e2 := heig (false, h)
    simp only [symTransl, _root_.add_apply, _root_.smul_apply, _root_.sub_apply] at e1 e2
    set u := transl μ h (w : Lp ℂ 2 μ)
    set v := transl μ h⁻¹ (w : Lp ℂ 2 μ)
    have e3 : u - v = (-(Complex.I * γ (false, h))) • (w : Lp ℂ 2 μ) := by
      have h3 := congrArg (fun z => (-Complex.I) • z) e2
      simp only [smul_smul] at h3
      rw [show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul]
        at h3
      rw [h3]
      congr 1
      ring
    calc u = (1 / 2 : ℂ) • ((u + v) + (u - v)) := by module
      _ = (1 / 2 : ℂ) • (γ (true, h) • (w : Lp ℂ 2 μ) + (-(Complex.I * γ (false, h))) • (w : Lp ℂ 2 μ)) := by
        rw [e1, e3]
      _ = ((γ (true, h) - Complex.I * γ (false, h)) / 2) • (w : Lp ℂ 2 μ) := by module
  have hF : ∀ h : C, ∃ c : ℂ, ∀ x, convFun μ ψ w (h * x) = c * convFun μ ψ w x := by
    intro h
    obtain ⟨c, hc⟩ := htr h
    exact ⟨c, fun x => by rw [← convFun_transl, hc, convFun_smul]; rfl⟩
  have hF1g : convFun μ ψ w 1 ≠ convFun μ ψ w g := fun h => hℓw (by
    change diffForm μ ψ g (w : Lp ℂ 2 μ) = 0
    rw [diffForm_apply, h, sub_self])
  exact exists_char_of_translate (convFun μ ψ w).continuous hF1g hF
end GroundTheory.Automorphic.CompactAbelianFourier
