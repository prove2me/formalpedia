-- Prove2me | solution 1 for GlobalTheory.ProjModelDim.isAbelianScheme_and_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:06:13.777257+00:00
-- url     : https://prove2.me/submissions/4e071028-4c6e-419c-a7d7-652229418493

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
import Theorems.hex_dc.hex_38.Thm_GlobalTheory_ProjModelDim_IsHolFamily_fderiv_eq_zero
import Theorems.hex_57.hex_90.Thm_GlobalTheory_ProjModelDim_IsHolFamily_der_apply
import Theorems.hex_bc.hex_04.Thm_GlobalTheory_ProjModelDim_IsHolFamily_der_mul
import Theorems.hex_76.hex_3b.Thm_GlobalTheory_ProjModelDim_IsHolFamily_der_constFn
import Theorems.hex_39.hex_fc.Thm_GlobalTheory_ProjModelDim_fderiv_eq_mul_of_mem_span
import Theorems.hex_ba.hex_14.Thm_GlobalTheory_ReducedSubgroup_exists_smooth_closed_subgroup
import Theorems.hex_d0.hex_fd.Thm_GlobalTheory_geometricallyConnected_of_isAlgClosed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
namespace GlobalTheory.ProjModelDim
section Deriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Scheme.{0}} {ex : E → (Sp ℂ ⟶ X)}
private theorem smooth_of_grpObj_reduced_finiteType (X : Over (Sp ℂ)) [GrpObj X] (hred : IsReduced X.left)
    (hft : LocallyOfFiniteType X.hom) : Smooth X.hom := by
  obtain ⟨N, _, ν, -, hci, hsm, hrange⟩ :=
    GlobalTheory.ReducedSubgroup.exists_smooth_closed_subgroup ℂ X hft ⊤ Set.univ isClosed_univ (fun x => by simp)
  have hsurj : Surjective ν.left := ⟨fun y => by
    have hy : y ∈ Set.range ν.left := by rw [hrange]; trivial
    exact hy⟩
  have hiso : IsIso ν.left := isIso_of_isClosedImmersion_of_surjective ν.left
  have e : X.hom = inv ν.left ≫ N.hom := by rw [← Over.w ν]; simp
  rw [e]
  infer_instance
end Deriv
end GlobalTheory.ProjModelDim
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ProjModelDim
namespace GlobalTheory.ProjModelDim
theorem _root_.solution : (∀ (K : Type) [Field K] (X : Scheme.{0}) (p : X ⟶ Sp K) (g
    : ℕ), SmoothOfRelativeDimension g p → ∀ U : X.Opens, IsAffineOpen U → (U
    : Set X).Nonempty → ringKrullDim Γ(X, U) = g) → (∀ (X : Over (Sp ℂ)) (g
    : ℕ), SmoothOfRelativeDimension g X.hom → ∀ e : (𝟙_ (Over (Sp ℂ)) ⟶ X), ∃ (W : Set (Fin g →
    ℂ)) (σ : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ X)) (U : X.left.Opens) (t : Fin g → Γ(X.left,
    U)), IsOpen W ∧ 0 ∈ W ∧ σ 0 = e ∧ IsAffineOpen U ∧ (∀ (U : (X).left.Opens) (f : Γ((X).left,
    U)), IsOpen {w | w ∈ W ∧ ⊤ ≤ (σ w).left ⁻¹ᵁ U} ∧ DifferentiableOn ℂ (fun w => valAt' (σ
    w).left U f) {w | w ∈ W ∧ ⊤ ≤ (σ w).left ⁻¹ᵁ U}) ∧ (∀ w ∈ W, ⊤ ≤ (σ
    w).left ⁻¹ᵁ U ∧ ∀ i, valAt' (σ w).left U (t i) = w i) ∧ IsOpen[(TopologicalSpace.generateFrom {S
    : Set (𝟙_ (Over (Sp ℂ)) ⟶ X) | ∃ (U : X.left.Opens) (f : Γ(X.left, U)) (O
    : Set ℂ), IsOpen O ∧ S = {x | ⊤ ≤ (x).left ⁻¹ᵁ U ∧ valAt' x.left U f ∈ O}})] (σ ''
    W) ∧ (∀ D : Γ(X.left, U) →+ ℂ, (∀ a, D (constFn X.hom U a) = 0) → (∀ f f', D (f *
    f') = valAt' e.left U f * D f' + valAt' e.left U f' * D f) → (∀ i, D (t
    i) = 0) → D = 0)) → (∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), τ ∈ SiegelH (Fin
    g) → ∀ N : ℕ, 1 ≤ N → (∀ c : Fin g → Fin N, (Differentiable ℂ (fun z => theta (fun i => ((c i
    : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)) ∧ ∀ (n n'
    : Fin g → ℤ) z, (fun z => theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)) (z
    + τ *ᵥ ofIntVec n + ofIntVec n') = eC (-(N : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 +
    ofIntVec n ⬝ᵥ z)) * (fun z => theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) •
    τ)) z)) ∧ LinearIndependent ℂ (fun (c : Fin g → Fin N) (z : Fin g → ℂ) => theta (fun i => ((c i
    : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ))) → (∀ (g : ℕ) (τ : Matrix (Fin g) (Fin
    g) ℂ), τ ∈ SiegelH (Fin g) → ∀ N : ℕ, 1 ≤ N → ∀ f : (Fin g → ℂ) → ℂ, (Differentiable ℂ f ∧ ∀ (n
    n' : Fin g → ℤ) z, f (z + τ *ᵥ ofIntVec n + ofIntVec n') = eC (-(N : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ
    ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * f z) → f ∈ Submodule.span ℂ (Set.range (fun (c
    : Fin g → Fin N) (z : Fin g → ℂ) => theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N
    : ℂ) • τ)))) → (∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), τ ∈ SiegelH (Fin
    g) → ∀ N : ℕ, 3 ≤ N → ∀ (z ξ : Fin g → ℂ) (gam : ℂ), (∀ f : (Fin g → ℂ) → ℂ, (Differentiable ℂ f
    ∧ ∀ (n n' : Fin g → ℤ) z, f (z + τ *ᵥ ofIntVec n + ofIntVec n') = eC (-(N : ℂ) * (ofIntVec n ⬝ᵥ
    (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * f z) → fderiv ℂ f z ξ = gam * f z) → ξ = 0) → (∀ (g
    : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), τ ∈ SiegelH (Fin g) → ∀ N : ℕ, 3 ≤ N → ∀ (X : Over (Sp
    ℂ)) (ex : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ X)) (D : (Fin g → Fin
    N) → X.left.Opens), (IsIntegral X.left ∧ IsProper X.hom ∧ Function.Surjective ex ∧
    (∀ z z', ex z = ex z' ↔ z - z' ∈ periodLattice τ) ∧ (∀ (U : (X).left.Opens) (f : Γ((X).left,
    U)), IsOpen {w | w ∈ (Set.univ : Set (Fin g → ℂ)) ∧ ⊤ ≤ (ex
    w).left ⁻¹ᵁ U} ∧ DifferentiableOn ℂ (fun w => valAt' (ex w).left U f) {w | w ∈ (Set.univ
    : Set (Fin g → ℂ)) ∧ ⊤ ≤ (ex w).left ⁻¹ᵁ U}) ∧ (∀ c, IsAffineOpen (D c) ∧ ringKrullDim Γ(X.left,
    D c) ≤ g ∧ (∀ z, ⊤ ≤ (ex z).left ⁻¹ᵁ D c ↔ theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) •
    z) ((N : ℂ) • τ) ≠ 0) ∧ ∃ r : (Fin g → Fin N) → Γ(X.left, D c), (∀ c' z, theta (fun i => ((c i
    : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ) ≠ 0 → valAt' (ex z).left (D c) (r
    c') = theta (fun i => ((c' i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ) / theta (fun i => ((c
    i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)) ∧ ∀ f : Γ(X.left, D c), ∃ F : MvPolynomial (Fin
    g → Fin N) ℂ, f = MvPolynomial.eval₂ (RingHom.comp (X.hom.appLE ⊤ _ le_top).hom (Scheme.ΓSpecIso
    (CommRingCat.of ℂ)).inv.hom) r F) ∧ (⨆ c, D c = ⊤)) → (∀ (d : ℕ) (p q : (Fin g →
    ℂ) → ℂ), (Differentiable ℂ p ∧ ∀ (n n' : Fin g → ℤ) z, p (z + τ *ᵥ ofIntVec n + ofIntVec
    n') = eC (-((N * d : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ
    z)) * p z) → (Differentiable ℂ q ∧ ∀ (n n' : Fin g → ℤ) z, q (z + τ *ᵥ ofIntVec n + ofIntVec
    n') = eC (-((N * d : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ
    z)) * q z) → ∃ (U : X.left.Opens) (φ : Γ(X.left, U)), ∀ z, (⊤ ≤ (ex z).left ⁻¹ᵁ U ↔ q z ≠
    0) ∧ (q z ≠ 0 → valAt' (ex z).left U φ = p z / q z)) → ∀ [GrpObj
    X], IsCommMonObj X → IsAbelianScheme X ∧ SmoothOfRelativeDimension g X.hom) := by
  intro H1 H2 H3 H4 H5 g τ hτ N hN X ex D hX _hmero _ hcomm
  obtain ⟨hint, hprop, hsurj, _hker, hhol, hD, hcov⟩ := hX
  have := hint
  have := hprop
  have hsm : Smooth X.hom := smooth_of_grpObj_reduced_finiteType X inferInstance inferInstance
  have hgc : GeometricallyConnected X.hom := geometricallyConnected_of_isAlgClosed X.hom
  have hAb : IsAbelianScheme X := ⟨hcomm, hsm, hprop, hgc⟩
  refine ⟨hAb, ?_⟩
  have pt : Sp ℂ := by exact IsLocalRing.closedPoint ℂ
  have hall : ∀ q : Sp ℂ, q = pt := fun q => Subsingleton.elim _ _
  have : PreconnectedSpace X.left := inferInstance
  obtain ⟨n, hn⟩ := exists_dim_of_preconnected X.hom ((ex 0).left.base pt)
  have htop : ∀ (x : Sp ℂ ⟶ X.left) (V : X.left.Opens), x.base pt ∈ V → ⊤ ≤ x ⁻¹ᵁ V := by
    intro x V hx q _
    rw [hall q]
    exact hx
  have hx0 : (ex 0).left.base pt ∈ ⨆ c, D c := by
    rw [hcov]
    trivial
  obtain ⟨c₀, hc₀⟩ := TopologicalSpace.Opens.mem_iSup.mp hx0
  have hz0 : ⊤ ≤ (ex 0).left ⁻¹ᵁ D c₀ := htop _ _ hc₀
  have hle : n ≤ g := by
    have hdim := H1 ℂ X.left X.hom n hn (D c₀) (hD c₀).1 ⟨_, hc₀⟩
    have hdle := (hD c₀).2.1
    rw [hdim] at hdle
    exact_mod_cast hdle
  have hge : g ≤ n := by
    by_contra hlt'
    have hlt : n < g := not_le.mp hlt'
    obtain ⟨W, σ, U, t, hW, hW0, hσ0, hU, hσhol, hσU, hopen, hder⟩ := H2 X n hn (ex 0)
    have hzU : ⊤ ≤ (ex 0).left ⁻¹ᵁ U := by
      rw [← hσ0]
      exact (hσU 0 hW0).1
    have hF : IsHolFamily (fun w => (ex w).left) := fun V f => by
      simpa using hhol V f
    let Φ : (Fin g → ℂ) →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi (fun i =>
      ((fderiv ℂ (fun w => valAt' (ex w).left U (t i)) 0 : (Fin g → ℂ) →L[ℂ] ℂ) : (Fin g → ℂ) →ₗ[ℂ] ℂ))
    have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
    obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).mp hker
    have hξt : ∀ i, fderiv ℂ (fun w => valAt' (ex w).left U (t i)) 0 ξ = 0 := fun i => by
      have h1 := congrFun (LinearMap.mem_ker.mp hξ) i
      simpa [Φ] using h1
    have hp : ∀ w, (ex w).left ≫ X.hom = 𝟙 _ := fun w => by
      simpa using Over.w (ex w)
    have hD0 := hder (hF.der hzU ξ) (fun a => hF.der_constFn hzU ξ X.hom hp a)
      (fun f f' => hF.der_mul hzU ξ f f') (fun i => by rw [hF.der_apply]; exact hξt i)
    have hUzero : ∀ f : Γ(X.left, U), fderiv ℂ (fun w => valAt' (ex w).left U f) 0 ξ = 0 := fun f =>
      (hF.der_apply hzU ξ f).symm.trans (by simp [hD0])
    have hVzero : ∀ r' : Γ(X.left, D c₀), fderiv ℂ (fun w => valAt' (ex w).left (D c₀) r') 0 ξ = 0 :=
      fun r' => hF.fderiv_eq_zero hU hzU hz0 hUzero r'
    set θ : (Fin g → Fin N) → (Fin g → ℂ) → ℂ :=
      fun c z => theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ) with hθdef
    have hθd : ∀ c, Differentiable ℂ (θ c) := fun c => ((H3 g τ hτ N (by omega)).1 c).1
    have hθ0 : θ c₀ 0 ≠ 0 := ((hD c₀).2.2.1 0).mp hz0
    obtain ⟨r, hr, -⟩ := (hD c₀).2.2.2
    have hratio : ∀ c', fderiv ℂ (fun w => θ c' w / θ c₀ w) 0 ξ = 0 := by
      intro c'
      have hev : (fun w => valAt' (ex w).left (D c₀) (r c')) =ᶠ[𝓝 0] fun w => θ c' w / θ c₀ w := by
        filter_upwards [((hθd c₀).continuous.continuousAt).eventually_ne hθ0] with w hw
        exact hr c' w hw
      rw [← hev.fderiv_eq]
      exact hVzero (r c')
    have hall' : ∀ f : (Fin g → ℂ) → ℂ, (Differentiable ℂ f ∧ ∀ (n n' : Fin g → ℤ) z,
        f (z + τ *ᵥ ofIntVec n + ofIntVec n') =
          eC (-(N : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * f z) →
        fderiv ℂ f 0 ξ = fderiv ℂ (θ c₀) 0 ξ / θ c₀ 0 * f 0 := by
      intro f hf
      exact (fderiv_eq_mul_of_mem_span θ hθd c₀ hθ0 hratio f (H4 g τ hτ N (by omega) f hf)).2
    exact hξ0 (H5 g τ hτ N hN 0 ξ _ hall')
  rw [← le_antisymm hle hge]
  exact hn
end GlobalTheory.ProjModelDim
