-- Prove2me | solution 1 for GlobalTheory.T.length_inertia_restriction_cocycles_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:24:29.621326+00:00
-- url     : https://prove2.me/submissions/5e03cb2d-eb2a-4474-b6d2-f97a112a0a89

import Mathlib
import Definitions.hex_b2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInertiaRestrictionCocyclesLe
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInertiaRestrictionCocyclesLeStatement
import Theorems.hex_56.hex_05.Thm_GlobalTheory_Cut_Check_WKG_eq_matKO
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_Cut_Check_cocW_quad
import Theorems.hex_96.hex_c6.Thm_GlobalTheory_Cut_Check_matKO_smul_one
import Theorems.hex_86.hex_54.Thm_GlobalTheory_Cut_Quad_eq_zero_of_tameGen
import Theorems.hex_4d.hex_ff.Thm_GlobalTheory_Cut_Quad_length_torsionBy_le
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Cut_Quad_psiChi_group
import Theorems.hex_b2.hex_b5.Thm_GlobalTheory_T_cyclotomicChar_unramified_away_from_ell
import Theorems.hex_04.hex_a4.Thm_GlobalTheory_T_finiteQuotientCocycleSpan_rho_char_le_cocycles
import Theorems.hex_88.hex_43.Thm_GlobalTheory_WildAdditive_exists_pow_nsmul_eq_zero
import Theorems.hex_a3.hex_b6.Thm_GlobalTheory_WildInertiaChar_fixed_of_pow_fixed
import Theorems.hex_73.hex_12.Thm_GlobalTheory_WildInertiaChar_wild_pow
import Theorems.hex_48.hex_26.Thm_ReciprocityTheory_Gal_mem_Ine
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.WildAdditive
theorem eq_zero_of_wild (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (v : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (l : ℕ)
    (hl : l.Prime) (hlv : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal) (hA : IsPlaceOver A v)
    (M : Type) [AddCommGroup M] (f : G E Ω → M) (hf : IsLocallyConstant f)
    (I : Subgroup (G E Ω)) (hadd : ∀ a ∈ I, ∀ b ∈ I, f (a * b) = f a + f b)
    (hM : ∀ x : M, ∃ n : ℕ, l ^ n • x = 0) (σ : G E Ω) (hI : σ ∈ I)
    (hσ : ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1) : f σ = 0 := by
  classical
  have hI1 : (1 : G E Ω) ∈ I := I.one_mem
  have hf1 : f 1 = 0 := by
    have h := hadd 1 hI1 1 hI1
    rw [one_mul] at h
    simpa using h
  have hpow : ∀ n : ℕ, f (σ ^ n) = n • f σ := by
    intro n
    induction n with
    | zero => simp [hf1]
    | succ n ih => rw [pow_succ, hadd _ (I.pow_mem hI n) _ hI, ih, succ_nsmul]
  have hU : f ⁻¹' {f 1} ∈ nhds (1 : G E Ω) := (hf.isOpen_fiber (f 1)).mem_nhds rfl
  obtain ⟨L, hLfin, hLsub⟩ := (krullTopology_mem_nhds_one_iff E Ω _).mp hU
  have hUo : IsOpen (L.fixingSubgroup : Set (G E Ω)) := L.fixingSubgroup_isOpen
  have : Finite (G E Ω ⧸ L.fixingSubgroup) := L.fixingSubgroup.quotient_finite_of_isOpen hUo
  have : L.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hd : L.fixingSubgroup.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hσU : σ ^ L.fixingSubgroup.normalCore.index ∈ L.fixingSubgroup :=
    L.fixingSubgroup.normalCore_le (L.fixingSubgroup.normalCore.pow_index_mem σ)
  obtain ⟨a, d, hdl, hdec⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd l hl.ne_one

  have hl1 : A.valuation (l : Ω) = 1 := by
    have h1 := (hA (l : 𝓞 E)).not.mpr hlv
    have h2 := A.valuation_le_one (l : A)
    simp only [map_natCast] at h1 h2
    exact le_antisymm h2 (not_lt.mp h1)
  have hk : ¬ A.valuation ((l ^ a : ℕ) : Ω) < 1 := by
    rw [Nat.cast_pow, map_pow, hl1, one_pow]
    exact lt_irrefl _
  have hτ : ∀ y : Ω, y ≠ 0 → A.valuation ((σ ^ d) y / y - 1) < 1 :=
    GlobalTheory.WildInertiaChar.wild_pow A σ hσ d
  have hτU : σ ^ d ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply GlobalTheory.WildInertiaChar.fixed_of_pow_fixed A (σ ^ d) hτ (l ^ a) hk x
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσU
    rw [← pow_mul, mul_comm, ← hdec]
    exact hσU x hx
  have hd0 : d • f σ = 0 := by
    rw [← hpow d]
    have := hLsub hτU
    simpa [hf1] using this
  obtain ⟨n, hn⟩ := hM (f σ)
  have hcop : IsCoprime ((l ^ n : ℕ) : ℤ) (d : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hl).mpr hdl))
  obtain ⟨u, w, huw⟩ := hcop
  calc f σ = (1 : ℤ) • f σ := (one_zsmul _).symm
    _ = (u * ((l ^ n : ℕ) : ℤ) + w * (d : ℤ)) • f σ := by rw [huw]
    _ = u • ((l ^ n) • f σ) + w • (d • f σ) := by
        rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    _ = 0 := by rw [hn, hd0, smul_zero, smul_zero, add_zero]
end GlobalTheory.WildAdditive
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.WildAdditive
private theorem valuation_apply_eq_of_valuation_div_sub_one_lt {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    (A : ValuationSubring Ω) (σ : Ω ≃ₐ[E] Ω)
    (hσ : ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1) (y : Ω) :
    A.valuation (σ y) = A.valuation y := by
  by_cases hy : y = 0
  · simp [hy]
  · have h1 : A.valuation (σ y / y) = 1 := by
      have := Valuation.map_one_add_of_lt A.valuation (hσ y hy)
      simpa using this
    rw [← div_mul_cancel₀ (σ y) hy, map_mul, h1, one_mul]
end GlobalTheory.WildAdditive
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.WildAdditive
private theorem mem_ine_of_valuation_div_sub_one_lt_one {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    (A : ValuationSubring Ω) (σ : G E Ω)
    (hσ : ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1) : σ ∈ Ine (F := E) A := by
  rw [mem_Ine]
  let : MulAction (G E Ω) (ValuationSubring Ω) := ValuationSubring.pointwiseMulAction
  refine ⟨MulAction.mem_stabilizer_iff.mpr ?_, ?_⟩
  · ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← ValuationSubring.valuation_le_one_iff,
      ← ValuationSubring.valuation_le_one_iff]
    have key : A.valuation x = A.valuation (σ⁻¹ • x) := by
      have h := valuation_apply_eq_of_valuation_div_sub_one_lt A σ hσ (σ⁻¹ • x)
      rwa [← AlgEquiv.smul_def, smul_inv_smul] at h
    rw [key]
  · intro x hx
    by_cases h0 : x = 0
    · simp [h0]
    · have h3 : σ x - x = x * (σ x / x - 1) := by
        rw [mul_sub, mul_div_cancel₀ _ h0, mul_one]
      rw [h3, map_mul]
      calc _ ≤ 1 * A.valuation (σ x / x - 1) := by gcongr
        _ < 1 := by rw [one_mul]; exact hσ x h0
end GlobalTheory.WildAdditive
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.WildAdditive
theorem main : ∀ (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)), v ∉ placesOver D.host.E (D.nd.l i) → ∀ f : GE D.nd → KOG (D.nd.O i) 1, IsLocallyConstant f → (∀ a ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), ∀ b ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), f (a * b) = f a + f b) → ∀ σ ∈ wildSet D.nd (D.nd.plOm.1 v), f σ = 0 := by
  intro D i v hv f hf hadd σ hσ
  exact eq_zero_of_wild D.host.E D.nd.Om v (D.nd.plOm.1 v) (D.nd.l i) (D.nd.lPrime i).out hv
    (D.nd.plOm.2 v) (KOG (D.nd.O i) 1) f hf (Ine (F := D.host.E) (D.nd.plOm.1 v)) hadd
    (exists_pow_nsmul_eq_zero (D.nd.l i) (D.nd.O i)) σ (mem_ine_of_valuation_div_sub_one_lt_one _ σ hσ) hσ
end GlobalTheory.WildAdditive
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wildInertia_killed_by_additive_locallyConstant : ∀ (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)), v ∉ placesOver D.host.E (D.nd.l i) → ∀ f : GE D.nd → KOG (D.nd.O i) 1, IsLocallyConstant f → (∀ a ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), ∀ b ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), f (a * b) = f a + f b) → ∀ σ ∈ wildSet D.nd (D.nd.plOm.1 v), f σ = 0 := by
  first | exact @GlobalTheory.WildAdditive.main | exact GlobalTheory.WildAdditive.main | (intros; apply GlobalTheory.WildAdditive.main <;> assumption)
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.Cut.Quad
theorem main : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → GoodCongruenceObjects D.nd r ρ π S → π ∈ Xs → ∀ v, v ∈ D.nd.S i ∨ v ∈ D.nd.Q i → QuadAt i r Xs v → ∀ c : Fin D.R.t, Module.length (D.nd.O i) ↥(resIne i (cocChi i r S Xs c) v) ≤ lenQ i (D.nd.zeta i v - 1) := by
  intro D i r ρ π Xs S hr hS hπ v hv hq c
  have hl := D.nd.SQ_l i v hv
  have hchi : ∀ γ ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), chiU D.nd i ((c : ℕ) + 1) γ = chiU D.nd i 1 γ :=
    fun γ hγ => (GlobalTheory.T.cyclotomicChar_unramified_away_from_ell D i v hl γ hγ).2 _ (by omega) c.2
  have hγ0 := D.nd.locNd_chebotarevPlace_mem i v
  have htor : ∀ f ∈ cocChi i r S Xs c, (D.nd.zeta i v - 1) • f (D.nd.gam0 i v) = 0 := by
    intro f hf
    have := Check.cocW_quad i r S Xs _ hq hf _ hγ0
    rw [Check.matKO_smul_one, psiChi_group hS, hchi _ hγ0] at this
    rw [sub_smul, one_smul, sub_eq_zero]
    exact this
  have hdet : ∀ f ∈ cocChi i r S Xs c, f (D.nd.gam0 i v) = 0 →
      ∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), f σ = 0 := by
    intro f hf h0
    obtain ⟨hc, hz⟩ := (GlobalTheory.T.finiteQuotientCocycleSpan_rho_char_le_cocycles D i r ρ π Xs S hr hS hπ).2 c hf
    have : DiscreteTopology (KOG (D.nd.O i) 1) := ⟨rfl⟩
    have hlc : IsLocallyConstant f := (IsLocallyConstant.iff_continuous f).2 hc
    have hadd : ∀ a ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), ∀ b ∈ Ine (F := D.host.E) (D.nd.plOm.1 v),
        f (a * b) = f a + f b := by
      intro a ha b _
      have e : chiRatO D.nd i ((c : ℕ) + 1) a = (1 : D.nd.O i) • 1 := by
        change (((chiU D.nd i ((c : ℕ) + 1) a * (chiU D.nd i 1 a)⁻¹ : (D.nd.O i)ˣ) : D.nd.O i)) •
          (1 : Matrix (Fin 1) (Fin 1) (D.nd.O i)) = _
        rw [hchi a ha, mul_inv_cancel, Units.val_one]
      rw [hz, Check.WKG_eq_matKO, e, Check.matKO_smul_one, one_smul]
    exact eq_zero_of_tameGen (D.nd.restN_tameGenerator_generates i v hv) f hlc hadd (GlobalTheory.T.wildInertia_killed_by_additive_locallyConstant D i v hl f hlc hadd) h0
  refine le_trans ?_ (length_torsionBy_le (D.nd.zeta i v - 1))
  refine Module.length_le_of_injective
    (LinearMap.restrict (LinearMap.proj (⟨D.nd.gam0 i v, hγ0⟩ : Ine (F := D.host.E) (D.nd.plOm.1 v))) ?_) ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact htor f hf
  · rw [injective_iff_map_eq_zero]
    rintro ⟨_, f, hf, rfl⟩ h0
    refine Subtype.ext (funext fun σ => ?_)
    exact hdet f hf (congrArg Subtype.val h0) σ.1 σ.2
end GlobalTheory.Cut.Quad
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → GoodCongruenceObjects D.nd r ρ π S → π ∈ Xs → ∀ v, v ∈ D.nd.S i ∨ v ∈ D.nd.Q i → QuadAt i r Xs v → ∀ c : Fin D.R.t, Module.length (D.nd.O i) ↥(resIne i (cocChi i r S Xs c) v) ≤ lenQ i (D.nd.zeta i v - 1) := by
  first | exact @GlobalTheory.Cut.Quad.main | exact GlobalTheory.Cut.Quad.main | (intros; apply GlobalTheory.Cut.Quad.main <;> assumption)
