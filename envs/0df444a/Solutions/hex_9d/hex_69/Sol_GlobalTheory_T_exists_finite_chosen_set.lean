-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_chosen_set
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:09:39.595731+00:00
-- url     : https://prove2.me/submissions/799ff3b7-78e9-4629-9172-4c833a4c916f

import Mathlib
import Definitions.hex_0a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteChosenSet
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_41.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteChosenSetStatement
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Theorems.hex_ac.hex_b2.Thm_GlobalTheory_ConsExists_consExist
import Theorems.hex_c8.hex_80.Thm_GlobalTheory_EpsInertia_epsAll
import Theorems.hex_95.hex_f8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CongruenceModuleMatrices_isEnlargement_self
import Theorems.hex_18.hex_5e.Thm_GlobalTheory_OChoose_blockPol_iota
import Theorems.hex_d2.hex_5d.Thm_GlobalTheory_OChoose_exists_fin_roots
import Theorems.hex_0e.hex_5a.Thm_GlobalTheory_OChoose_placesOver_nonempty
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_PtCore_EpsAll_exists_generator
import Theorems.hex_6a.hex_25.Thm_GlobalTheory_T_exists_decomposition_setting
import Theorems.hex_5e.hex_92.Thm_GlobalTheory_TypeDegOne_degree_one
import Theorems.hex_33.hex_a8.Thm_GlobalTheory_WildCycGen_ex_mod
import Theorems.hex_cb.hex_38.Thm_GlobalTheory_WildCycGen_one_add_pow_sub_mem
import Theorems.hex_ed.hex_13.Thm_GlobalTheory_WildCycGen_pow_ex
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_Gal_isClosed_Ine
import Theorems.hex_2f.hex_31.Thm_ReciprocityTheory_Gal_isOpen_setOf_apply
import Theorems.hex_a5.hex_2a.Thm_UpperTheory_KStar_S0_one_le_localLevel
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
noncomputable section
namespace GlobalTheory.WildCycGen
theorem exists_proL {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {l : ℕ} (hl : l.Prime) (σ : G) : ∃ g0 : G,
    (∀ C : Set G, IsClosed C → (∀ k, σ ^ ex hl k ∈ C) → g0 ∈ C) ∧
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ a : ℕ, g0 ^ (l ^ a) ∈ N := by
  obtain ⟨g0, -, hg0⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map (fun k => σ ^ ex hl k) Filter.atTop) (by simp)
  have hmem : ∀ C : Set G, IsClosed C → (∀ᶠ k in Filter.atTop, σ ^ ex hl k ∈ C) → g0 ∈ C := by
    intro C hC hev
    have h := hg0.mem_closure_of_mem (s := C) hev
    rwa [hC.closure_eq] at h
  refine ⟨g0, fun C hC h => hmem C hC (Filter.Eventually.of_forall h), fun N hN hNo => ?_⟩
  have hfin := Subgroup.quotient_finite_of_isOpen N hNo
  have hd : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hx : ((σ : G ⧸ N)) ^ N.index = 1 := by
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 (N.pow_index_mem σ)
  obtain ⟨h1, h2⟩ := pow_ex hl (σ : G ⧸ N) hd hx
  have hC : IsClosed {τ : G | τ⁻¹ * σ ^ ex hl N.index ∈ N} :=
    (N.isClosed_of_isOpen hNo).preimage (by fun_prop)
  have hg : g0⁻¹ * σ ^ ex hl N.index ∈ N := by
    refine hmem _ hC ?_
    rw [Filter.eventually_atTop]
    refine ⟨N.index, fun k hk => ?_⟩
    show (σ ^ ex hl k)⁻¹ * σ ^ ex hl N.index ∈ N
    rw [← QuotientGroup.eq, QuotientGroup.mk_pow, QuotientGroup.mk_pow]
    exact h1 k hk
  refine ⟨N.index.factorization l, ?_⟩
  have hq : (g0 : G ⧸ N) = (σ : G ⧸ N) ^ ex hl N.index := by
    rw [QuotientGroup.eq.2 hg, QuotientGroup.mk_pow]
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hq, ← pow_mul, h2]
end GlobalTheory.WildCycGen
end
end
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
namespace GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
section Galois
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
end Galois
end GlobalTheory.PrimeToInertia
end
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
namespace GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
section Galois
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
end Galois
end GlobalTheory.PrimeToInertia
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
noncomputable section
namespace GlobalTheory.WildCycGen
theorem wild_of_pow {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {l : ℕ} (hl : l.Prime) (hA : A.valuation (l : Ω) < 1)
    {σ : G E Ω} (hσ : σ ∈ Ine (F := E) A) {y : Ω} (hy : y ≠ 0) {n : ℕ} (hn : (σ ^ (l ^ n)) y = y) :
    A.valuation (σ y / y - 1) < 1 := by
  have hdec : σ ∈ Dec (F := E) A := hσ.1
  have hvs : ∀ (j : ℕ) (z : Ω), A.valuation ((σ ^ j) z) = A.valuation z := fun j z =>
    GlobalTheory.PrimeToInertia.valuation_apply_eq (pow_mem hdec j) z
  set x := σ y / y with hx
  have hy0 : A.valuation y ≠ 0 := by simpa using hy
  have hx1 : A.valuation x = 1 := by
    rw [hx, map_div₀, show σ y = (σ ^ 1) y by rw [pow_one], hvs 1 y, div_self hy0]
  have hxy : σ y = x * y := by rw [hx]; field_simp
  have hprod : ∀ k : ℕ, (σ ^ k) y = (∏ j ∈ Finset.range k, (σ ^ j) x) * y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hxy, map_mul, ih, Finset.prod_range_succ]
      ring
  have hj : ∀ j : ℕ, A.valuation ((σ ^ j) x - x) < 1 := fun j => (pow_mem hσ j).2 x hx1.le
  have hpk : ∀ k : ℕ, A.valuation ((∏ j ∈ Finset.range k, (σ ^ j) x) - x ^ k) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have e : (∏ j ∈ Finset.range k, (σ ^ j) x) * (σ ^ k) x - x ^ k * x =
          ((∏ j ∈ Finset.range k, (σ ^ j) x) - x ^ k) * (σ ^ k) x + x ^ k * ((σ ^ k) x - x) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hvs k x, hx1, mul_one]; exact ih
      · rw [map_mul, map_pow, hx1, one_pow, one_mul]; exact hj k
  have hP : (∏ j ∈ Finset.range (l ^ n), (σ ^ j) x) = 1 := by
    have h := hprod (l ^ n)
    rw [hn] at h
    exact mul_right_cancel₀ hy (h.symm.trans (one_mul y).symm)
  have hxN : A.valuation (x ^ (l ^ n) - 1) < 1 := by
    have h := hpk (l ^ n)
    rw [hP, ← Valuation.map_neg, neg_sub] at h
    exact h

  have hxA : x ∈ A := (A.valuation_le_one_iff x).1 hx1.le
  set xa : A := ⟨x, hxA⟩
  haveI : Fact l.Prime := ⟨hl⟩
  have hlm : ((l : A) : Ω) = (l : Ω) := by simp
  have hl0 : ((l : ℕ) : IsLocalRing.ResidueField A) = 0 := by
    rw [← map_natCast (IsLocalRing.residue A), IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff, hlm]
    exact hA
  haveI : CharP (IsLocalRing.ResidueField A) l := (CharP.charP_iff_prime_eq_zero hl).2 hl0
  have h1 : IsLocalRing.residue A (xa ^ (l ^ n) - 1) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    simpa [xa] using hxN
  have h2 : IsLocalRing.residue A (xa - 1) = 0 := by
    rw [map_sub, map_pow, map_one] at h1
    have h3 : (IsLocalRing.residue A xa - 1) ^ (l ^ n) = 0 := by
      rw [sub_pow_char_pow, one_pow, h1]
    rw [map_sub, map_one]
    exact pow_eq_zero_iff (pow_ne_zero _ hl.ne_zero) |>.1 h3
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h2
  simpa [xa] using h2
end GlobalTheory.WildCycGen
end
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
noncomputable section
namespace GlobalTheory.WildCycGen
theorem main : ∀ (D : D7) (i : D.nd.Loc) (k : Fin 2), D.nd.l i = D.host.g k → ∃ g0 : GE D.nd, (∃ w ∈ placesOver D.host.E (D.nd.l i), g0 ∈ Ine (F := D.host.E) (D.nd.plOm.1 w)) ∧ (∃ u : ℤ_[D.nd.l i]ˣ, ((cycZ (F := D.host.E) (Ω := D.nd.Om) (D.nd.l i) g0 : ℤ_[D.nd.l i]ˣ) : ℤ_[D.nd.l i]) = 1 + (D.nd.l i : ℤ_[D.nd.l i]) ^ D.nd.s0 i * (u : ℤ_[D.nd.l i])) ∧ ∀ w ∈ placesOver D.host.E (D.nd.l i), g0 ∈ Ine (F := D.host.E) (D.nd.plOm.1 w) → g0 ∈ wildSet D.nd (D.nd.plOm.1 w) := by
  intro D i k hk
  have hl : (D.nd.l i).Prime := Fact.out

  obtain ⟨w, hw⟩ : (placesOver D.host.E (D.nd.l i)).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [(GlobalTheory.TypeDegOne.degree_one D i k hk).1]
    have h5 : D.R.f = 2 * D.R.ord := rfl
    rw [h5]
    positivity
  obtain ⟨σ, hσI, hσc⟩ := GlobalTheory.PtCore.EpsAll.exists_generator (GlobalTheory.EpsInertia.epsAll D i) w hw
  obtain ⟨g0, hC, hP⟩ := exists_proL hl σ
  have hs : 1 ≤ D.nd.s0 i := by
    exact UpperTheory.KStar.S0.one_le_localLevel D.nd i
  refine ⟨g0, ⟨w, hw, hC _ (isClosed_Ine (F := D.host.E) (D.nd.plOm.1 w)) fun k => pow_mem hσI _⟩, ?_, ?_⟩
  ·
    set L : ℤ_[D.nd.l i] := (D.nd.l i : ℤ_[D.nd.l i])
    have hcont : Continuous fun τ : GE D.nd =>
        ‖((cycZ (F := D.host.E) (Ω := D.nd.Om) (D.nd.l i) τ : ℤ_[D.nd.l i]ˣ) : ℤ_[D.nd.l i]) -
          (1 + L ^ D.nd.s0 i)‖ :=
      continuous_norm.comp ((Units.continuous_val.comp (continuous_cycZ _ _ (D.nd.l i))).sub continuous_const)
    have hg := hC _ (isClosed_le hcont continuous_const) fun k => by
      show ‖((cycZ (F := D.host.E) (Ω := D.nd.Om) (D.nd.l i) (σ ^ ex hl k) : ℤ_[D.nd.l i]ˣ) : ℤ_[D.nd.l i]) -
          (1 + L ^ D.nd.s0 i)‖ ≤ ((D.nd.l i : ℝ)) ^ (-((D.nd.s0 i + 1 : ℕ) : ℤ))
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, map_pow, Units.val_pow_eq_pow_val, hσc]
      exact one_add_pow_sub_mem hs (ex_mod hl k)
    rw [Set.mem_setOf_eq, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton'] at hg
    obtain ⟨t, ht⟩ := hg
    have hu : IsUnit (1 + L * t) := by
      rw [← sub_neg_eq_add]
      refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ fun h => ?_
      exact PadicInt.irreducible_p.not_isUnit (isUnit_of_mul_isUnit_left ((IsUnit.neg_iff _).1 h))
    refine ⟨hu.unit, ?_⟩
    rw [IsUnit.unit_spec]
    linear_combination (-1 : ℤ_[D.nd.l i]) * ht
  ·
    intro w' hw' hine y hy
    have hA : (D.nd.plOm.1 w').valuation ((D.nd.l i : ℕ) : D.nd.Om) < 1 := by
      have h := (D.nd.plOm.2 w' ((D.nd.l i : ℕ) : 𝓞 D.host.E)).2 hw'
      simpa using h
    have hfd : FiniteDimensional D.host.E (IntermediateField.adjoin D.host.E {y}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
    have ho := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin D.host.E {y})
    obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
      ⟨Subgroup.isClosed_of_isOpen _ ho, ho⟩ (IntermediateField.adjoin D.host.E {y}).fixingSubgroup.one_mem
    obtain ⟨a, ha⟩ := hP H.toSubgroup H.isNormal' H.isOpen
    have hfix : (g0 ^ (D.nd.l i ^ a)) y = y :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hH ha) y
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton y))
    exact wild_of_pow hl hA hine hy hfix
end GlobalTheory.WildCycGen
end
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_wildInertia_generating_cyclotomicValue : ∀ (D : D7) (i : D.nd.Loc) (k : Fin 2), D.nd.l i = D.host.g k → ∃ g0 : GE D.nd, (∃ w ∈ placesOver D.host.E (D.nd.l i), g0 ∈ Ine (F := D.host.E) (D.nd.plOm.1 w)) ∧ (∃ u : ℤ_[D.nd.l i]ˣ, ((cycZ (F := D.host.E) (Ω := D.nd.Om) (D.nd.l i) g0 : ℤ_[D.nd.l i]ˣ) : ℤ_[D.nd.l i]) = 1 + (D.nd.l i : ℤ_[D.nd.l i]) ^ D.nd.s0 i * (u : ℤ_[D.nd.l i])) ∧ ∀ w ∈ placesOver D.host.E (D.nd.l i), g0 ∈ Ine (F := D.host.E) (D.nd.plOm.1 w) → g0 ∈ wildSet D.nd (D.nd.plOm.1 w) := by
  first | exact @GlobalTheory.WildCycGen.main | exact GlobalTheory.WildCycGen.main | (intros; apply GlobalTheory.WildCycGen.main <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
  GlobalTheory.EtaJoin GlobalTheory.CoefDuty
namespace GlobalTheory.OChoose
theorem exists_wild_inertia_cyclotomic_generator (D : D7) (i : D.nd.Loc) : ∃ g0, IsWildInertiaCyclotomicElement D.nd i g0 := by
  by_cases ht : ∃ k, D.nd.l i = D.host.g k
  · obtain ⟨k, hk⟩ := ht
    obtain ⟨g0, h1, h2, h3⟩ := GlobalTheory.T.exists_wildInertia_generating_cyclotomicValue D i k hk
    exact ⟨g0, ⟨h1, h2⟩, fun _ => h3⟩
  · obtain ⟨w, hw⟩ := placesOver_nonempty D.host.E (D.nd.l i) (D.nd.lPrime i).out
    obtain ⟨g, hg, hc⟩ := GlobalTheory.EpsInertia.epsAll D i w hw 1
    exact ⟨g, ⟨⟨w, hw, hg⟩, 1, by simpa using hc⟩, fun h => absurd h ht⟩
end GlobalTheory.OChoose
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
  GlobalTheory.EtaJoin GlobalTheory.CoefDuty
namespace GlobalTheory.OChoose
theorem oChoose : GlobalTheory.TwSys.Cheb → ∀ (D : D7), SumRepresentations.Conclusion41 D → GlobalTheory.SplitCoef.OSplit D → ∀ i : D.nd.Loc,
    ZDecomp D.nd i → Live D.nd i → ∃ S : Finset ℂ, Chosen D.nd D.naut i ↑S := by
  intro hC D hP hO i hZ hL
  classical
  obtain ⟨rep, ρ, hG, hS⟩ := GlobalTheory.T.exists_decomposition_setting hC D hP hO i hZ hL
  obtain ⟨g0, hg0⟩ := exists_wild_inertia_cyclotomic_generator D i
  have hcont : GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.RepCont D.nd i rep := fun x => (hG x).1
  have ha := (GlobalTheory.ConsExists.consExist D.nd i rep ρ (D.nd.O i) (D.nd.T i) rep ρ (D.nd.chi i) hcont
    (GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.isEnlargement_self D.nd i rep ρ) hS).1
  have hch : ∀ π : D.nd.Z i, ∃ q : (D.nd.X i → Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)) ×
      (D.nd.X i → Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)) ×
      (D.nd.X i → Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)),
      GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.IsChoice D.R.t (D.nd.T i) rep ρ (D.nd.chi i) π g0 0 q.1 q.2.1 q.2.2 := fun π => by
    obtain ⟨eB, e1, X0, h⟩ := ha π π.2 g0 hg0.1 0
    exact ⟨(eB, e1, X0), h⟩
  choose q hq using hch
  refine ⟨Finset.univ.biUnion fun π : D.nd.Z i => Finset.univ.biUnion fun x : D.nd.X i =>
    ((GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.blockPol ((q π).1 x) ((q π).2.2 x)).map (iotaO D.nd D.naut i)).roots.toFinset,
    rep, ρ, hG, hS, fun π hπ => ?_⟩
  refine ⟨g0, 0, (q ⟨π, hπ⟩).1, (q ⟨π, hπ⟩).2.1, (q ⟨π, hπ⟩).2.2, hg0, hq ⟨π, hπ⟩, fun x => ?_⟩
  obtain ⟨hm, hd⟩ := blockPol_iota D i hS (hq ⟨π, hπ⟩) x
  obtain ⟨α, hα, he⟩ := exists_fin_roots hm hd
  refine ⟨α, fun c => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨⟨π, hπ⟩, Finset.mem_univ _,
    Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, Multiset.mem_toFinset.2 (hα c)⟩⟩), he⟩
end GlobalTheory.OChoose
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.TwSys.Cheb → ∀ (D : D7), SumRepresentations.Conclusion41 D → GlobalTheory.SplitCoef.OSplit D → ∀ i : D.nd.Loc, ZDecomp D.nd i → Live D.nd i → ∃ S : Finset ℂ, Chosen D.nd D.naut i ↑S := by
  first | exact @GlobalTheory.OChoose.oChoose | exact GlobalTheory.OChoose.oChoose | (intros; apply GlobalTheory.OChoose.oChoose <;> assumption)
