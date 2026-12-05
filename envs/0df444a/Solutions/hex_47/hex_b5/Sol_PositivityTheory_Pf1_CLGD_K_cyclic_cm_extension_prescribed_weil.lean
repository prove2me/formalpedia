-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.cyclic_cm_extension_prescribed_weil
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:51:42.209907+00:00
-- url     : https://prove2.me/submissions/49580797-e0cc-4c39-95d5-381ee3fc57ec

import Mathlib
import Definitions.hex_1a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOneStatement
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_02.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicCMExtension
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Theorems.hex_1f.hex_5c.Thm_GlobalTheory_T_chebotarev_degree_one
import Theorems.hex_93.hex_8b.Thm_GlobalTheory_T_weilGroupAtPlace_dense_in_decompositionGroup
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_0a.hex_12.Thm_GlobalTheory_WeilDeligne_mem_Weil
import Theorems.hex_e7.hex_6a.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_dvd_of_pow_sub_one_dvd
import Theorems.hex_f9.hex_78.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_eq_one_of_val_sub_one_lt
import Theorems.hex_90.hex_43.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_exists_fd_fix_le
import Theorems.hex_f3.hex_91.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_exists_gen
import Theorems.hex_8a.hex_ac.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_natCast_normV_mem
import Theorems.hex_d0.hex_10.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_val_eq_one_of_pow
import Theorems.hex_d7.hex_ef.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_continuous_res
import Theorems.hex_15.hex_f8.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_eq_on_of_not_fix
import Theorems.hex_7e.hex_5c.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_exists_conj
import Theorems.hex_67.hex_be.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_isPlaceOver_under
import Theorems.hex_a9.hex_51.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_isTotallyReal_fixedField
import Theorems.hex_ae.hex_7e.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_res_liftE
import Theorems.hex_cb.hex_12.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_res_mem_decompositionSubgroup
import Theorems.hex_07.hex_6b.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_res_smul
import Theorems.hex_45.hex_f5.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_smul_valuation_lt_one_iff
import Theorems.hex_1d.hex_72.Thm_ReciprocityTheory_Gal_eq_of_isPlaceOver
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate
section CM
open ComplexConjugate
theorem cm_of_descend (F : Type*) {E Ω : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Field Ω]
    [CharZero Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω] [IsTotallyReal F] [IsTotallyComplex E]
    [Algebra.IsQuadraticExtension F E] [IsAlgClosure F Ω] [IsAlgClosure E Ω]
    (Hp : Subgroup (Ω ≃ₐ[F] Ω)) (hHo : IsOpen (Hp : Set (Ω ≃ₐ[F] Ω)))
    (hc : ∀ (c : Ω ≃ₐ[F] Ω) (j : Ω →+* ℂ), (∀ x, j (c x) = conj (j x)) → c ∈ Hp)
    (Y : IntermediateField F Ω) (hYE : ∀ e : E, algebraMap E Ω e ∈ Y) (hsup : Hp ⊔ Y.fixingSubgroup = ⊤) :
    FiniteDimensional E (IntermediateField.fixedField (Hp.comap (res F (E := E) (Ω := Ω)))) ∧
      IsCMField (IntermediateField.fixedField (Hp.comap (res F (E := E) (Ω := Ω)))) := by
  classical
  have : IsGalois F Ω := inferInstance
  have : IsGalois E Ω := inferInstance
  have : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
  have hint : ∀ x : Ω, IsIntegral F x → IsIntegral E x := fun x hx ↦ hx.tower_top
  set H := Hp.comap (res F (E := E) (Ω := Ω)) with hH
  have hHo' : IsOpen (H : Set (Ω ≃ₐ[E] Ω)) := hHo.preimage (continuous_res F hint)
  let Hc : ClosedSubgroup (Ω ≃ₐ[E] Ω) := ⟨H, Subgroup.isClosed_of_isOpen H hHo'⟩
  have hfixH : (IntermediateField.fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  have hfin : FiniteDimensional E (IntermediateField.fixedField H) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (by rw [hfixH]; exact hHo')
  refine ⟨hfin, ?_⟩
  let Hpc : ClosedSubgroup (Ω ≃ₐ[F] Ω) := ⟨Hp, Subgroup.isClosed_of_isOpen Hp hHo⟩
  have hfixHp : (IntermediateField.fixedField Hp).fixingSubgroup = Hp := InfiniteGalois.fixingSubgroup_fixedField Hpc
  set Ep := IntermediateField.fixedField Hp with hEp
  set E' := IntermediateField.fixedField H with hE'
  have h2 : Module.finrank F E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F E
  obtain ⟨α, hα⟩ : ∃ α : E, α ∉ Set.range (algebraMap F E) := by
    by_contra! h
    have hbt : (⊥ : IntermediateField F E) = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [IntermediateField.mem_bot]; exact h x
    rw [IntermediateField.bot_eq_top_iff_finrank_eq_one, h2] at hbt
    norm_num at hbt
  have htop : IntermediateField.adjoin F {α} = ⊤ := by
    have := (IntermediateField.isSimpleOrder_of_finrank_prime F E (h2 ▸ Nat.prime_two)).eq_bot_or_eq_top
      (IntermediateField.adjoin F {α})
    refine this.resolve_left fun h ↦ hα ?_
    have hm : α ∈ IntermediateField.adjoin F {α} := IntermediateField.mem_adjoin_simple_self F α
    rw [h, IntermediateField.mem_bot] at hm
    exact hm
  have hαint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hfixE : ∀ σ : Ω ≃ₐ[F] Ω, σ (algebraMap E Ω α) = algebraMap E Ω α →
      ∀ e : E, σ (algebraMap E Ω e) = algebraMap E Ω e := by
    intro σ hσ e
    have hadj : Algebra.adjoin F {α} = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x hx ↦ ?_), htop,
        IntermediateField.top_toSubalgebra]
      rw [Set.mem_singleton_iff.1 hx]; exact hαint.isAlgebraic
    have := AlgHom.ext_of_adjoin_eq_top hadj (φ₁ := (σ : Ω →ₐ[F] Ω).comp (IsScalarTower.toAlgHom F E Ω))
      (φ₂ := IsScalarTower.toAlgHom F E Ω) (by
        intro x hx; rw [Set.mem_singleton_iff.1 hx]; simpa using hσ)
    simpa using congrArg (fun f ↦ f e) this
  set a := algebraMap E Ω α with ha
  have haEp : a ∉ Ep := by
    intro haE
    have hle : Hp ⊔ Y.fixingSubgroup ≤ MulAction.stabilizer (Ω ≃ₐ[F] Ω) a := by
      refine sup_le (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
      · rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
        exact (IntermediateField.mem_fixedField_iff _ _).1 haE σ hσ
      · rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ a (hYE α)
    have hall : ∀ σ : Ω ≃ₐ[F] Ω, σ a = a := by
      intro σ
      have := hle (hsup ▸ Subgroup.mem_top σ)
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a).2 hall
    apply hα
    refine ⟨y, (algebraMap E Ω).injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply, hy]
  have haF : IsIntegral F a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have haint : IsIntegral Ep a := haF.tower_top
  have hdegF : (minpoly F a).natDegree = 2 := by
    rw [ha, ← IsScalarTower.toAlgHom_apply F E Ω, minpoly.algHom_eq _ (algebraMap E Ω).injective,
      ← IntermediateField.adjoin.finrank hαint, htop, IntermediateField.finrank_top', h2]
  have hdeg : (minpoly Ep a).natDegree = 2 := by
    have hdvd := minpoly.dvd_map_of_isScalarTower F Ep a
    have hle : (minpoly Ep a).natDegree ≤ 2 := by
      have := Polynomial.natDegree_le_of_dvd hdvd ((minpoly.monic haF).map (algebraMap F Ep)).ne_zero
      rwa [Polynomial.natDegree_map, hdegF] at this
    have hne1 : (minpoly Ep a).natDegree ≠ 1 := by
      rw [Ne, minpoly.natDegree_eq_one_iff]
      rintro ⟨y, hy⟩
      exact haEp (by rw [← hy]; exact y.2)
    have hpos := minpoly.natDegree_pos haint
    omega
  have hfinrank : Module.finrank Ep (IntermediateField.adjoin Ep {a}) = 2 := by
    rw [IntermediateField.adjoin.finrank haint, hdeg]
  have hEpE' : ∀ y ∈ Ep, y ∈ E' := by
    intro y hy
    rw [IntermediateField.mem_fixedField_iff] at hy ⊢
    intro σ hσ
    exact hy (res F σ) hσ
  have haE' : a ∈ E' := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ _
    exact σ.commutes α
  have hset : ∀ x : Ω, x ∈ E' ↔ x ∈ IntermediateField.adjoin Ep {a} := by
    intro x
    constructor
    · intro hx
      let L₁ := (IntermediateField.adjoin Ep {a}).restrictScalars F
      have hx' : x ∈ IntermediateField.fixedField L₁.fixingSubgroup := by
        rw [IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have hσEp : σ ∈ Hp := by
          rw [← hfixHp, IntermediateField.mem_fixingSubgroup_iff]
          intro y hy
          exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y
            (IntermediateField.algebraMap_mem (IntermediateField.adjoin Ep {a}) (⟨y, hy⟩ : Ep))
        have hσa : σ a = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ a
          (IntermediateField.mem_adjoin_simple_self Ep a)
        have hσE := hfixE σ hσa
        have hmem : liftE F σ hσE ∈ H := by
          rw [hH, Subgroup.mem_comap, res_liftE]; exact hσEp
        exact (IntermediateField.mem_fixedField_iff _ _).1 hx _ hmem
      rwa [InfiniteGalois.fixedField_fixingSubgroup] at hx'
    · intro hx
      let K' : IntermediateField Ep Ω := E'.toSubfield.toIntermediateField (fun y ↦ hEpE' y.1 y.2)
      have hle : IntermediateField.adjoin Ep {a} ≤ K' := IntermediateField.adjoin_simple_le_iff.2 haE'
      exact hle hx
  let ι : Ep →+* E' :=
    { toFun := fun y ↦ ⟨y, hEpE' y y.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl }
  let _ : Algebra Ep E' := ι.toAlgebra
  let jeq : IntermediateField.adjoin Ep {a} ≃+* E' :=
    { toFun := fun y ↦ ⟨y, (hset y).2 y.2⟩, invFun := fun y ↦ ⟨y, (hset y).1 y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hq : Module.finrank Ep E' = 2 := by
    rw [← hfinrank]
    exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl Ep) jeq (by ext; rfl)).symm
  have : IsTotallyReal Ep := isTotallyReal_fixedField Hp hc
  have : FiniteDimensional ℚ E' := Module.Finite.trans E E'
  have : Algebra.IsIntegral ℚ E' := Algebra.IsIntegral.of_finite ℚ E'
  have : IsTotallyComplex E' := isTotallyComplex_of_algebra E E'
  have : Algebra.IsQuadraticExtension Ep E' := { toFree := Module.Free.of_divisionRing Ep E', finrank_eq_two' := hq }
  exact IsCMField.ofCMExtension Ep E'
end CM
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate
section SlopeTestRemainingChoices
theorem exists_finite_part_one_idele_split_congruence_quotient {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (N : Subgroup (G E Ω)) (hN : N.Normal) (hNo : IsOpen (N : Set (G E Ω)))
    (S0 : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))) (hS0 : S0.Finite) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
      (B : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) → ValuationSubring Ω),
      (∀ t ∈ T, t ∉ S0) ∧ (∀ t ∈ T, IsPlaceOver (B t) t) ∧
      ∀ g : G E Ω, ∃ t ∈ T, ∃ σ : G E Ω, σ * g⁻¹ ∈ N ∧ ∃ τ : G (maximalRealSubfield E) Ω,
        τ⁻¹ * res (maximalRealSubfield E) σ * τ ∈ Dec (F := maximalRealSubfield E) (B t) := by
  classical
  let F := maximalRealSubfield E
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F E Ω
  have : IsGalois E Ω := inferInstance
  let Nc : ClosedSubgroup (G E Ω) := ⟨N, N.isClosed_of_isOpen hNo⟩
  let M := IntermediateField.fixedField N
  have hfixN : M.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField Nc
  have : FiniteDimensional E M := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [hfixN]; exact hNo)
  have : IsGalois E M := (InfiniteGalois.normal_iff_isGalois _).1 (by rw [hfixN]; exact hN)

  have hfib : ∀ t : HeightOneSpectrum (𝓞 F), {v : HeightOneSpectrum (𝓞 E) | v.under (𝓞 F) = t}.Finite := by
    intro t
    have : t.asIdeal.IsMaximal := t.isMaximal
    have hP := IsDedekindDomain.primesOver_finite t.asIdeal (𝓞 E)
    refine (hP.preimage (f := fun v : HeightOneSpectrum (𝓞 E) ↦ v.asIdeal)
      (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    refine ⟨v.isPrime, ⟨?_⟩⟩
    rw [← hv]
    rfl
  let SE : Set (HeightOneSpectrum (𝓞 E)) := (fun v ↦ v.under (𝓞 F)) ⁻¹' S0
  have hSE : SE.Finite := hS0.preimage' (fun t _ ↦ hfib t)
  have : Finite (G E Ω ⧸ N) := Subgroup.quotient_finite_of_isOpen _ hNo
  have : Fintype (G E Ω ⧸ N) := Fintype.ofFinite _
  have hch := fun q : G E Ω ⧸ N ↦ GlobalTheory.T.chebotarev_degree_one E Ω M (AlgEquiv.restrictNormalHom M q.out) SE hSE
  choose v hvS _ B hB _ σ hσ hσg using hch
  let T : Finset (HeightOneSpectrum (𝓞 F)) := Finset.univ.image (fun q ↦ (v q).under (𝓞 F))
  let Bt : HeightOneSpectrum (𝓞 F) → ValuationSubring Ω := fun t ↦
    if h : ∃ q, (v q).under (𝓞 F) = t then B h.choose else ⊤
  have hBt : ∀ q, IsPlaceOver (Bt ((v q).under (𝓞 F))) ((v q).under (𝓞 F)) := by
    intro q
    have hex : ∃ q', (v q').under (𝓞 F) = (v q).under (𝓞 F) := ⟨q, rfl⟩
    simp only [Bt, dif_pos hex]
    have := isPlaceOver_under (F := F) (hB hex.choose)
    rwa [hex.choose_spec] at this
  refine ⟨T, Bt, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    exact hvS q
  · intro t ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    exact hBt q
  · intro g
    let q : G E Ω ⧸ N := g
    refine ⟨(v q).under (𝓞 F), Finset.mem_image_of_mem _ (Finset.mem_univ q), σ q, ?_, ?_⟩
    · have h1' : (q.out)⁻¹ * σ q ∈ M.fixingSubgroup := by
        rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, hσg q,
          inv_mul_cancel]
      have h1 : (q.out)⁻¹ * σ q ∈ N := hfixN.le h1'
      have h2 : g⁻¹ * q.out ∈ N :=
        (QuotientGroup.eq (s := N)).1 (show (g : G E Ω ⧸ N) = (q.out : G E Ω ⧸ N) from (QuotientGroup.out_eq' q).symm)
      have h3 : g⁻¹ * σ q ∈ N := by simpa [mul_assoc] using N.mul_mem h2 h1
      have := hN.conj_mem _ h3 g
      simpa [mul_assoc] using this
    · obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isPlaceOver (hBt q) (isPlaceOver_under (F := F) (hB q))
      refine ⟨τ, ?_⟩
      have hd : res F (σ q) • B q = B q := res_mem_decompositionSubgroup F (hσ q).1
      show (τ⁻¹ * res F (σ q) * τ) • Bt _ = Bt _
      rw [mul_smul, mul_smul, hτ, hd, ← hτ, inv_smul_smul]
end SlopeTestRemainingChoices
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
section Deg
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable [IsAlgClosure E Ω]
theorem dvd_deg_of_fix {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) {m : ℕ}
    (hm : 0 < m) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (normV w ^ m - 1)) (σ : Weil h) (hσ : (σ : G E Ω) ζ = ζ) :
    (m : ℤ) ∣ deg σ := by
  have hq : 1 < normV w := one_lt_normV w
  set q := normV w with hq_def
  set N := q ^ m - 1 with hN_def
  have hqm : 1 < q ^ m := Nat.one_lt_pow hm.ne' hq
  have hN0 : 0 < N := by omega
  have hqv : A.valuation (q : Ω) < 1 := by
    have := (h ((normV w : ℕ) : 𝓞 E)).2 (natCast_normV_mem w)
    simpa using this
  have hNv : A.valuation (N : Ω) = 1 := by
    rw [hN_def, Nat.cast_sub hqm.le, Nat.cast_pow, Nat.cast_one, Valuation.map_sub_eq_of_lt_right, map_one]
    rw [map_pow, map_one]; exact pow_lt_one₀ zero_le hqv hm.ne'
  have hζN : ζ ^ N = 1 := hζ.pow_eq_one
  have hζv : A.valuation ζ = 1 := val_eq_one_of_pow hN0 hζN
  have hcop : Nat.Coprime N q := by
    have hc : Nat.Coprime N (N + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right N)
    have e : N + 1 = q ^ m := by omega
    rw [e] at hc
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self q hm.ne') hc
  have key : ∀ s t : ℕ, s ≤ t → A.valuation (ζ ^ (q ^ s) - ζ ^ (q ^ t)) < 1 → m ∣ t - s := by
    intro s t hst hv
    have hqst : q ^ s ≤ q ^ t := Nat.pow_le_pow_right (by omega) hst
    have hr : (ζ ^ (q ^ t - q ^ s)) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
    have e : ζ ^ (q ^ s) - ζ ^ (q ^ t) = -(ζ ^ (q ^ s) * (ζ ^ (q ^ t - q ^ s) - 1)) := by
      have : ζ ^ (q ^ t) = ζ ^ (q ^ s) * ζ ^ (q ^ t - q ^ s) := by rw [← pow_add, Nat.add_sub_cancel' hqst]
      rw [this]; ring
    have hr1 : A.valuation (ζ ^ (q ^ t - q ^ s) - 1) < 1 := by
      rw [e, Valuation.map_neg, map_mul, map_pow, hζv, one_pow, one_mul] at hv; exact hv
    have hr' := eq_one_of_val_sub_one_lt hNv hr hr1
    have hdvd : N ∣ q ^ t - q ^ s := (hζ.pow_eq_one_iff_dvd _).1 hr'
    have hsplit : q ^ t - q ^ s = q ^ s * (q ^ (t - s) - 1) := by
      rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hst]
    rw [hsplit] at hdvd
    exact dvd_of_pow_sub_one_dvd hq hm _ ((hcop.pow_right s).dvd_of_dvd_mul_left hdvd)
  obtain ⟨a, b, hab⟩ := (mem_Weil h).1 σ.2
  rw [deg_eq hab]
  have hc := hab.2 ζ (le_of_eq hζv)
  rw [hσ] at hc
  rcases le_total b a with hba | hab'
  · obtain ⟨k, hk⟩ := key b a hba hc
    refine ⟨k, ?_⟩
    have : a = b + m * k := by omega
    rw [this]; push_cast; ring
  · have hc' : A.valuation (ζ ^ (q ^ a) - ζ ^ (q ^ b)) < 1 := by rwa [Valuation.map_sub_swap] at hc
    obtain ⟨k, hk⟩ := key a b hab' hc'
    refine ⟨-k, ?_⟩
    have : b = a + m * k := by omega
    rw [this]; push_cast; ring
end Deg
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
section Main
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
theorem exists_localChar {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w)
    (V : Subgroup (Weil h)) (hVn : V.Normal) (hp : V.index.Prime) (hV : SmoothSub V) :
    ∃ (y : Ω) (χ : Dec (F := E) A →* ℂˣ), (∀ d : Dec (F := E) A, (d : G E Ω) y = y → χ d = 1) ∧
      ∀ σ : Weil h, σ ∈ V ↔ χ ⟨σ, Weil_le_Dec h σ.2⟩ = 1 := by
  classical
  obtain ⟨O, hOo, hOV⟩ := hV
  set p := V.index with hp_def
  have : IsGalois E Ω := inferInstance
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have : Algebra.IsAlgebraic E Ω := IsAlgClosure.isAlgebraic
  obtain ⟨L₀, hL₀, hL₀O⟩ := exists_fd_fix_le O hOo
  let L₁ := IntermediateField.normalClosure E L₀ Ω
  have : FiniteDimensional E L₁ := inferInstance
  have : IsGalois E L₁ := inferInstance
  have hL₀L₁ : L₀ ≤ L₁ := IntermediateField.le_normalClosure L₀
  have hfixO : ∀ g : G E Ω, g ∈ L₁.fixingSubgroup → g ∈ O := fun g hg ↦
    hL₀O (IntermediateField.fixingSubgroup_le hL₀L₁ hg)

  let φ : Weil h := frob h
  set n := orderOf (AlgEquiv.restrictNormalHom L₁ (φ : G E Ω)) with hn_def
  have hnpos : 0 < n := orderOf_pos _
  have hφn : ((φ ^ n : Weil h) : G E Ω) ∈ L₁.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, Subgroup.coe_pow, map_pow,
      pow_orderOf_eq_one]

  have hpp : 0 < p := hp.pos
  have hq : 1 < normV w := one_lt_normV w
  have hN1 : 1 < normV w ^ (p * n) := Nat.one_lt_pow (Nat.mul_pos hpp hnpos).ne' hq
  have hN0 : normV w ^ (p * n) - 1 ≠ 0 := by omega
  have : NeZero ((normV w ^ (p * n) - 1 : ℕ) : Ω) := ⟨Nat.cast_ne_zero.2 hN0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (normV w ^ (p * n) - 1)
  have : FiniteDimensional E (IntermediateField.adjoin E {ζ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  let L₂ := IntermediateField.normalClosure E (IntermediateField.adjoin E {ζ}) Ω
  let L := L₁ ⊔ L₂
  have : FiniteDimensional E L := inferInstance
  have : IsGalois E L := inferInstance
  have hζL : ζ ∈ L := (le_sup_right : L₂ ≤ L)
    (IntermediateField.le_normalClosure _ (IntermediateField.mem_adjoin_simple_self E ζ))
  have hL₁L : L₁ ≤ L := le_sup_left
  obtain ⟨y, hy⟩ := exists_gen L

  have := hVn
  have hkey : ∀ σ : Weil h, (σ : G E Ω) ∈ L.fixingSubgroup → σ ∈ V := by
    intro σ hσ
    have hσζ : (σ : G E Ω) ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ ζ hζL
    obtain ⟨s, hs⟩ := dvd_deg_of_fix h (Nat.mul_pos hpp hnpos) hζ σ hσζ
    let τ : Weil h := ((φ ^ n) ^ s) ^ p
    have hτV : τ ∈ V := V.pow_index_mem _
    have hτdeg : deg τ = deg σ := by
      simp only [τ, deg_pow, deg_zpow, φ, deg_frob, hs]
      push_cast; ring
    have hτL : (τ : G E Ω) ∈ L₁.fixingSubgroup := by
      simp only [τ, Subgroup.coe_pow, Subgroup.coe_zpow]
      exact L₁.fixingSubgroup.pow_mem (L₁.fixingSubgroup.zpow_mem (by simpa using hφn) s) p
    have hO : ((σ * τ⁻¹ : Weil h) : G E Ω) ∈ O := by
      refine hfixO _ ?_
      have h1 : (σ : G E Ω) ∈ L₁.fixingSubgroup := IntermediateField.fixingSubgroup_le hL₁L hσ
      simpa using L₁.fixingSubgroup.mul_mem h1 (L₁.fixingSubgroup.inv_mem hτL)
    have hdeg0 : deg (σ * τ⁻¹) = 0 := by rw [deg_mul, deg_inv, hτdeg, add_neg_cancel]
    have := V.mul_mem (hOV _ hdeg0 hO) hτV
    simpa using this

  let D := Dec (F := E) A
  let M : Subgroup (G E Ω) := L.fixingSubgroup
  have hMn : M.Normal := (InfiniteGalois.normal_iff_isGalois L).2 inferInstance
  let π : G E Ω →* G E Ω ⧸ M := QuotientGroup.mk' M
  let Kt : Subgroup D := (V.map (π.comp (Weil h).subtype)).comap (π.comp D.subtype)
  have hmemKt : ∀ d : D, d ∈ Kt ↔ ∃ τ ∈ V, π τ = π d := by
    intro d
    simp [Kt, Subgroup.mem_comap, Subgroup.mem_map]
  have hMKt : ∀ d : D, (d : G E Ω) ∈ M → d ∈ Kt := fun d hd ↦
    (hmemKt d).2 ⟨1, V.one_mem, by
      rw [OneMemClass.coe_one, map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hd⟩
  have hWeilKt : ∀ σ : Weil h, (⟨σ, Weil_le_Dec h σ.2⟩ : D) ∈ Kt ↔ σ ∈ V := by
    intro σ
    rw [hmemKt]
    constructor
    · rintro ⟨τ, hτ, hπ⟩
      have hm : ((τ⁻¹ * σ : Weil h) : G E Ω) ∈ M := by
        have := (QuotientGroup.eq (s := M)).1 hπ
        simpa using this
      have := V.mul_mem hτ (hkey _ hm)
      simpa using this
    · intro hσ
      exact ⟨σ, hσ, rfl⟩
  have hdens : ∀ d : D, ∃ ρ : Weil h, π ρ = π d := by
    intro d
    obtain ⟨ρ, hρW, hρy⟩ := GlobalTheory.T.weilGroupAtPlace_dense_in_decompositionGroup E Ω A w h d d.2 y
    refine ⟨⟨ρ, hρW⟩, ?_⟩
    show π ρ = π d
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    apply hy
    rw [AlgEquiv.mul_apply, ← hρy, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hKtn : Kt.Normal := by
    constructor
    intro k hk d
    rw [hmemKt] at hk ⊢
    obtain ⟨τ, hτ, hπ⟩ := hk
    obtain ⟨ρ, hρ⟩ := hdens d
    refine ⟨ρ * τ * ρ⁻¹, hVn.conj_mem τ hτ ρ, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hπ, hρ]
  have := hKtn
  let f : Weil h →* D ⧸ Kt := (QuotientGroup.mk' Kt).comp (Subgroup.inclusion (Weil_le_Dec h))
  have hfsurj : Function.Surjective f := by
    intro q
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective Kt q
    obtain ⟨ρ, hρ⟩ := hdens d
    refine ⟨ρ, ?_⟩
    show (QuotientGroup.mk' Kt) (Subgroup.inclusion _ ρ) = QuotientGroup.mk' Kt d
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    refine hMKt _ ?_
    have := (QuotientGroup.eq (s := M)).1 hρ
    simpa using this
  have hfker : f.ker = V := by
    ext σ
    rw [MonoidHom.mem_ker]
    show QuotientGroup.mk' Kt (Subgroup.inclusion _ σ) = 1 ↔ σ ∈ V
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hWeilKt σ
  have hcard : Nat.card (D ⧸ Kt) = p := by
    have : Nat.card (D ⧸ Kt) = f.ker.index :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv).symm
    rw [this, hfker]
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : D ⧸ Kt ≃* rootsOfUnity p ℂ := mulEquivOfPrimeCardEq hcard (Complex.card_rootsOfUnity p)
  let χ : D →* ℂˣ := (rootsOfUnity p ℂ).subtype.comp (e.toMonoidHom.comp (QuotientGroup.mk' Kt))
  have hχ : ∀ d : D, χ d = 1 ↔ d ∈ Kt := by
    intro d
    simp only [χ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
      OneMemClass.coe_eq_one, MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  refine ⟨y, χ, fun d hd ↦ (hχ d).2 (hMKt d (hy _ hd)), fun σ ↦ ?_⟩
  rw [hχ]
  exact (hWeilKt σ).symm
end Main
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate
section Local
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
theorem exists_localChar {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w)
    (V : Subgroup (Weil h)) (hVn : V.Normal) (hp : V.index.Prime) (hV : SmoothSub V) :
    ∃ (y : Ω) (χ : Dec (F := E) A →* ℂˣ), (∀ d : Dec (F := E) A, (d : G E Ω) y = y → χ d = 1) ∧
      ∀ σ : Weil h, σ ∈ V ↔ χ ⟨σ, Weil_le_Dec h σ.2⟩ = 1 :=
  Loc.exists_localChar h V hVn hp hV
end Local
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate
section Places
theorem fix_of_mem_dec {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) (hs : IsSplitAt w)
    (g : Ω ≃ₐ[maximalRealSubfield E] Ω) (hg : g ∈ Dec (F := maximalRealSubfield E) A) (e : E) :
    g (algebraMap E Ω e) = algebraMap E Ω e := by
  classical
  let F := maximalRealSubfield E
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F E Ω
  have h2 : Module.finrank F E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F E
  by_contra hne
  obtain ⟨u, hu, huw⟩ := hs
  obtain ⟨Au, hAu⟩ := exists_isPlaceOver Ω u
  have hA' : IsPlaceOver A (w.under (𝓞 F)) := isPlaceOver_under h
  have hAu' : IsPlaceOver Au (w.under (𝓞 F)) := huw ▸ isPlaceOver_under hAu
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isPlaceOver hA' hAu'
  have hmove : ∃ e : E, g (algebraMap E Ω e) ≠ algebraMap E Ω e := ⟨e, hne⟩
  have key : ∀ x : E, A.valuation (τ⁻¹ (algebraMap E Ω x)) < 1 ↔ A.valuation (algebraMap E Ω x) < 1 := by
    intro x
    by_cases hτE : ∀ e : E, τ⁻¹ (algebraMap E Ω e) = algebraMap E Ω e
    · rw [hτE x]
    · push Not at hτE
      rw [eq_on_of_not_fix h2 hτE hmove x]
      exact valuation_apply_lt_one_iff hg _
  apply hu
  refine eq_of_isPlaceOver hAu ?_
  intro x
  rw [← hτ, smul_valuation_lt_one_iff, key]
  exact h x
end Places
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate
theorem cyclic_cm_extension_prescribed_weil : CyclicCMExtensionExists := by
  intro hK1 E Ω _ _ _ _ _ _ A w h hs V hVn hp hV N hN hNo
  classical
  let F := maximalRealSubfield E
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F E Ω
  have hint : ∀ x : Ω, IsIntegral F x → IsIntegral E x := fun x hx ↦ hx.tower_top
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : IsGalois F Ω := inferInstance
  have : IsGalois E Ω := inferInstance
  have h2 : Module.finrank F E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F E

  obtain ⟨y, χ, hχy, hχV⟩ := exists_localChar h V hVn hp hV
  have hfix := fix_of_mem_dec h hs
  have hliftDec : ∀ g : Dec (F := F) A, liftE F g.1 (hfix g.1 g.2) ∈ Dec (F := E) A := by
    intro g
    have h1 : (g.1 : Ω ≃ₐ[F] Ω) • A = A := g.2
    show liftE F g.1 (hfix g.1 g.2) • A = A
    rw [← res_smul F, res_liftE]
    exact h1
  let χF : Dec (F := F) A →* ℂˣ :=
    { toFun := fun g ↦ χ ⟨liftE F g.1 (hfix g.1 g.2), hliftDec g⟩
      map_one' := by
        rw [← map_one χ]
        exact congrArg χ (Subtype.ext (AlgEquiv.ext fun _ ↦ rfl))
      map_mul' := fun a b ↦ by
        rw [← map_mul χ]
        exact congrArg χ (Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)) }
  have hχF : ∀ σ : Weil h, ∀ hm : res F (σ : G E Ω) ∈ Dec (F := F) A,
      χF ⟨res F (σ : G E Ω), hm⟩ = χ ⟨σ, Weil_le_Dec h σ.2⟩ := fun σ hm ↦
    congrArg χ (Subtype.ext (AlgEquiv.ext fun _ ↦ rfl))
  have hχFo : IsOpen (χF.ker : Set (Dec (F := F) A)) := by
    let Oy : Subgroup (G F Ω) := (IntermediateField.adjoin F {y}).fixingSubgroup
    have : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
    have : FiniteDimensional F (IntermediateField.adjoin F {y}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    have hOy : IsOpen (Oy : Set (G F Ω)) := IntermediateField.fixingSubgroup_isOpen _
    refine Subgroup.isOpen_mono (H₁ := Oy.subgroupOf (Dec (F := F) A)) ?_ (hOy.preimage continuous_subtype_val)
    intro g hg
    rw [Subgroup.mem_subgroupOf] at hg
    have hgy : (g : G F Ω) y = y :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg y (IntermediateField.mem_adjoin_simple_self F y)
    exact hχy _ hgy

  obtain ⟨T, B, hT0, hTB, hcov⟩ := exists_finite_part_one_idele_split_congruence_quotient N hN hNo {w.under (𝓞 F)} (Set.finite_singleton _)
  let S := Option T
  let v : S → HeightOneSpectrum (𝓞 F) := fun s ↦ s.elim (w.under (𝓞 F)) (fun t ↦ t.1)
  let AA : S → ValuationSubring Ω := fun s ↦ s.elim A (fun t ↦ B t.1)
  have hvinj : Function.Injective v := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) hab
    · rfl
    · exact absurd hab.symm (hT0 b hb)
    · exact absurd hab (hT0 a ha)
    · simp only [v, Option.elim_some] at hab
      subst hab; rfl
  have hAA : ∀ s, IsPlaceOver (AA s) (v s) := by
    rintro (_ | ⟨a, ha⟩)
    · exact isPlaceOver_under h
    · exact hTB a ha
  let χs : ∀ s, Dec (F := F) (AA s) →* ℂˣ := fun s ↦ match s with
    | none => χF
    | some _ => 1
  have hχso : ∀ s, IsOpen ((χs s).ker : Set (Dec (F := F) (AA s))) := by
    rintro (_ | ⟨a, ha⟩)
    · exact hχFo
    · show IsOpen (((1 : Dec (F := F) (B a) →* ℂˣ).ker : Subgroup _) : Set (Dec (F := F) (B a)))
      rw [MonoidHom.ker_one, Subgroup.coe_top]
      exact isOpen_univ
  obtain ⟨ψ, hψo, hψloc, hψc⟩ := hK1 F Ω S v AA hvinj hAA χs hχso
  have hψA : ∀ g : Dec (F := F) A, ψ g = χF g := fun g ↦ hψloc none g
  have hψB : ∀ t ∈ T, ∀ g ∈ Dec (F := F) (B t), ψ g = 1 := fun t ht g hg ↦ hψloc (some ⟨t, ht⟩) ⟨g, hg⟩
  have hc : ∀ (c : Ω ≃ₐ[F] Ω) (j : Ω →+* ℂ), (∀ x, j (c x) = conj (j x)) → c ∈ ψ.ker := fun c j hcj ↦
    hψc _ (IsTotallyReal.isReal _) c ⟨j, hcj, rfl⟩
  let H : Subgroup (G E Ω) := ψ.ker.comap (res F (E := E) (Ω := Ω))
  have hmemH : ∀ σ : G E Ω, σ ∈ H ↔ ψ (res F σ) = 1 := fun σ ↦ Iff.rfl
  refine ⟨H, ⟨inferInstance, hψo.preimage (continuous_res F hint), ?_, ?_⟩, ?_, ?_⟩
  ·
    have hfin : Finite (G F Ω ⧸ ψ.ker) := Subgroup.quotient_finite_of_isOpen _ hψo
    let φ : G E Ω →* ℂˣ := ψ.comp (res F)
    have : Finite ψ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    have : Finite φ.range := Finite.Set.subset (ψ.range : Set ℂˣ) (fun x ⟨g, hg⟩ ↦ ⟨res F g, hg⟩)
    obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := φ.range)
    obtain ⟨g₀, hg₀⟩ := z.2
    refine ⟨g₀, ?_⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hz ⟨φ g, g, rfl⟩)
    have hφk : φ (g₀ ^ k) = φ g := by
      rw [map_zpow, hg₀]
      simpa using congrArg Subtype.val hk
    have hgk : g * (g₀ ^ k)⁻¹ ∈ H := by
      show φ (g * (g₀ ^ k)⁻¹) = 1
      rw [map_mul, map_inv, hφk, mul_inv_cancel]
    have := Subgroup.mul_mem_sup hgk (Subgroup.zpow_mem_zpowers g₀ k)
    simpa using this
  ·
    intro L hL
    let Hp : Subgroup (G F Ω) := ψ.ker ⊔ L.fixingSubgroup.map (res F (E := E) (Ω := Ω))
    have hcomap : Hp.comap (res F (E := E) (Ω := Ω)) = L.fixingSubgroup := by
      ext σ
      constructor
      · intro hσ
        obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.1 (Subgroup.mem_comap.1 hσ)
        obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hb
        have hres : res F (σ * τ⁻¹) = a := by rw [map_mul, map_inv, ← hab, mul_inv_cancel_right]
        have hστ : σ * τ⁻¹ ∈ H := by rw [hmemH, hres]; exact (MonoidHom.mem_ker).1 ha
        have := L.fixingSubgroup.mul_mem (hL hστ) hτ
        simpa using this
      · intro hσ
        exact Subgroup.mem_comap.2 (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ hσ))
    let Y : IntermediateField F Ω := (⊥ : IntermediateField E Ω).restrictScalars F
    have hYE : ∀ e : E, algebraMap E Ω e ∈ Y := fun e ↦ (⊥ : IntermediateField E Ω).algebraMap_mem e
    have : Algebra.IsAlgebraic E Ω := IsAlgClosure.isAlgebraic
    have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ E Ω
    let j : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
    have hjF : ∀ x : F, conj (j (algebraMap F Ω x)) = j (algebraMap F Ω x) := by
      intro x
      have hr := IsTotallyReal.isReal (InfinitePlace.mk (j.comp (algebraMap F Ω)))
      rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hr
      simpa [ComplexEmbedding.conjugate_coe_eq] using RingHom.congr_fun hr x
    obtain ⟨c, hcj⟩ := exists_conj j hjF
    have hcE : ∃ e : E, c (algebraMap E Ω e) ≠ algebraMap E Ω e := by
      by_contra! hce
      apply IsTotallyComplex.complexEmbedding_not_isReal (j.comp (algebraMap E Ω))
      rw [ComplexEmbedding.isReal_iff]
      ext e
      rw [ComplexEmbedding.conjugate_coe_eq]
      simp only [RingHom.comp_apply]
      rw [← hcj, hce e]
    have hsup : Hp ⊔ Y.fixingSubgroup = ⊤ := by
      rw [eq_top_iff]
      intro g _
      by_cases hg : ∀ e : E, g (algebraMap E Ω e) = algebraMap E Ω e
      · refine Subgroup.mem_sup_right ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_)
        obtain ⟨e, rfl⟩ := IntermediateField.mem_bot.1 (show x ∈ (⊥ : IntermediateField E Ω) from hx)
        exact hg e
      · push Not at hg
        have hce := eq_on_of_not_fix h2 hcE hg
        have h1 : c⁻¹ * g ∈ Y.fixingSubgroup := by
          refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_
          obtain ⟨e, rfl⟩ := IntermediateField.mem_bot.1 (show x ∈ (⊥ : IntermediateField E Ω) from hx)
          rw [AlgEquiv.mul_apply, ← hce e, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
        have := Subgroup.mul_mem_sup (Subgroup.mem_sup_left (hc c j hcj) : c ∈ Hp) h1
        simpa using this
    obtain ⟨-, hcm⟩ := cm_of_descend F Hp (Subgroup.isOpen_mono le_sup_left hψo)
      (fun c j hcj ↦ Subgroup.mem_sup_left (hc c j hcj)) Y hYE hsup
    rw [hcomap, InfiniteGalois.fixedField_fixingSubgroup] at hcm
    exact hcm
  ·
    rw [eq_top_iff]
    intro g _
    obtain ⟨t, ht, σ, hσN, τ, hτ⟩ := hcov g
    have hσH : σ ∈ H := by
      rw [hmemH]
      have h1 := hψB t ht _ hτ
      rw [map_mul, map_mul, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h1
      exact h1
    have hgN : σ⁻¹ * g ∈ N := by
      have := hN.conj_mem _ (N.inv_mem hσN) σ⁻¹
      simpa [mul_assoc] using this
    have := Subgroup.mul_mem_sup hσH hgN
    simpa using this
  ·
    intro σ
    have hm : res F (σ : G E Ω) ∈ Dec (F := F) A := res_mem_decompositionSubgroup F (Weil_le_Dec h σ.2)
    rw [hχV σ, hmemH, ← hχF σ hm, ← hψA ⟨_, hm⟩]
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
theorem solution : CyclicCMExtensionExists := by
  exact CyclicCMExtension.cyclic_cm_extension_prescribed_weil
