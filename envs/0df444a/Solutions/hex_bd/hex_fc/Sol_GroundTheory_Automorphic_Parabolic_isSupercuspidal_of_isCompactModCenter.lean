-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isSupercuspidal_of_isCompactModCenter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:40.546668+00:00
-- url     : https://prove2.me/submissions/95314959-bc22-4854-9b1f-7d95bac76fb9

import Mathlib
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Theorems.hex_41.hex_c8.Thm_GroundTheory_Automorphic_Parabolic_mk_fixedProj_eq
import Theorems.hex_fa.hex_f0.Thm_GroundTheory_Automorphic_Parabolic_rankTorus_apply_self
import Theorems.hex_a0.hex_8b.Thm_GroundTheory_Automorphic_Parabolic_rankTorus_inv_apply_self
import Theorems.hex_5b.hex_04.Thm_GroundTheory_Automorphic_Parabolic_nonneg_of_zpow_mem
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_a1.hex_3c.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_antitone
import Theorems.hex_ad.hex_ec.Thm_GroundTheory_Automorphic_GLnLocal_exists_pow_mul_mem_of_isCompact
import Theorems.hex_dc.hex_bc.Thm_GroundTheory_Automorphic_GLnLocal_hasBasis_nhds_one
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_d5.hex_fa.Thm_GroundTheory_Automorphic_Parabolic_blockRank_lt
import Theorems.hex_a2.hex_91.Thm_GroundTheory_Automorphic_Parabolic_conj_mem_unipotentRadical
import Theorems.hex_ce.hex_25.Thm_GroundTheory_Automorphic_Parabolic_rankTorus_commute
import Theorems.hex_85.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_rankTorus_inv_conj_mem_congruenceSubgroup
import Theorems.hex_86.hex_30.Thm_GroundTheory_Automorphic_Parabolic_rankTorus_mem_blockUpper
import Theorems.hex_33.hex_55.Thm_GroundTheory_Automorphic_Parabolic_rankTorus_pow
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_da.hex_31.Thm_GroundTheory_Automorphic_coinvariantsTranslate_injective
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_b3.hex_fa.Thm_GroundTheory_Automorphic_fixedProj_apply_act
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_72.hex_2a.Thm_GroundTheory_Automorphic_iterate_coinvariantsTranslate_mk
import Theorems.hex_09.hex_61.Thm_P2M_GroundTheory_Automorphic_Parabolic_congruenceSubgroup_iwahoriFactorization__1a3f2202716c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Filter Set
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (hπ : IsAdmissible π)
    (h : ∀ v : V, ∀ f ∈ smoothVectors (Representation.dual π),
      IsCompactModCenter (matrixCoeff π v f)) :
    IsSupercuspidal π := by
  classical
  intro γ hγ
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : JacquetModule F n γ π)
  obtain ⟨x₀, rfl⟩ := Representation.Coinvariants.mk_surjective _ y₀
  set q := Representation.Coinvariants.mk (π.comp (unipotentRadical F n γ).subtype) with hqdef

  obtain ⟨m₁, -, hm₁⟩ := (hasBasis_nhds_one F n).mem_iff.1 ((hπ.1 x₀).mem_nhds (one_mem _))
  set m := max m₁ 1
  have hm : 1 ≤ m := le_max_right _ _
  set K := congruenceSubgroup F n m
  have hKc : IsCompact (K : Set (GL (Fin n) F)) := isCompact_congruenceSubgroup F n m
  have hKo : IsOpen (K : Set (GL (Fin n) F)) := isOpen_congruenceSubgroup F n m
  have hx₀K : x₀ ∈ fixedVectors π K := fun k hk =>
    hm₁ (congruenceSubgroup_antitone F n (le_max_left _ _) hk)
  set e := fixedProj π hπ.1 hKc hKo

  set a := rankTorus F n γ 1 with hadef
  have hapow : ∀ j : ℕ, a ^ j = rankTorus F n γ j := fun j => by
    rw [hadef, rankTorus_pow, one_mul]
  have haN : ∀ u ∈ unipotentRadical F n γ, a * u * a⁻¹ ∈ unipotentRadical F n γ :=
    fun u hu => conj_mem_unipotentRadical (rankTorus_mem_blockUpper 1) hu
  have haN' : ∀ u ∈ unipotentRadical F n γ, a⁻¹ * u * a ∈ unipotentRadical F n γ := fun u hu => by
    simpa using conj_mem_unipotentRadical ((blockUpper F n γ).inv_mem (rankTorus_mem_blockUpper 1)) hu
  set A := coinvariantsTranslate π (unipotentRadical F n γ) a haN
  have hAinj : Function.Injective A := coinvariantsTranslate_injective haN haN'
  have hAiter : ∀ (j : ℕ) (x : V), A^[j] (q x) = q (π (a ^ j) x) := fun j x =>
    iterate_coinvariantsTranslate_mk haN j x

  have hkey : ∀ (j : ℕ), ∀ x ∈ fixedVectors π K,
      q (e (π (a ^ j) x) : V) = q (π (a ^ j) x) := by
    intro j x hx
    refine mk_fixedProj_eq hπ.1 hKc hKo (congruenceSubgroup_iwahoriFactorization' γ hm)
      (fun z hz => ?_) (fun y hy => ?_)
    · have hz' := (Subgroup.mem_inf.1
        (rankTorus_inv_conj_mem_congruenceSubgroup (e := j) hz)).1
      have hz'' : (a ^ j)⁻¹ * z * a ^ j ∈ K := by
        rw [hapow]
        exact congruenceSubgroup_antitone F n (by omega) hz'
      have hzeq : z = a ^ j * ((a ^ j)⁻¹ * z * a ^ j) * (a ^ j)⁻¹ := by group
      rw [hzeq, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        ← Module.End.mul_apply (π (a ^ j)⁻¹), ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply, hx _ hz'']
    · have hc : y * a ^ j = a ^ j * y := by
        rw [hapow]
        exact (rankTorus_commute j (Subgroup.mem_inf.1 hy).2).symm
      rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply,
        hx y (Subgroup.mem_inf.1 hy).1]

  set I : Submodule ℂ (JacquetModule F n γ π) := Submodule.map q (fixedVectors π K)
  have : FiniteDimensional ℂ (fixedVectors π K) := hπ.2 K hKc hKo
  have hIfin : FiniteDimensional ℂ I := inferInstance
  have hAI : ∀ j : ℕ, A^[j] (q x₀) ∈ I := fun j =>
    ⟨(e (π (a ^ j) x₀) : V), (e _).2, by rw [hkey j x₀ hx₀K, hAiter]⟩
  have hne : ∀ j : ℕ, A^[j] (q x₀) ≠ 0 := by
    intro j hj
    apply hy₀
    have h0 : A^[j] (0 : JacquetModule F n γ π) = 0 := Function.iterate_fixed (map_zero A) j
    exact (hAinj.iterate j) (hj.trans h0.symm)

  obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual ℂ I, ∀ J : ℕ, ∃ j ≥ J,
      lam ⟨A^[j] (q x₀), hAI j⟩ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    let b := Module.finBasis ℂ I
    choose J hJ using fun i => hcon (b.coord i)
    set J₀ := Finset.univ.sup J
    have h0 : (⟨A^[J₀] (q x₀), hAI J₀⟩ : I) = 0 := by
      refine b.ext_elem fun i => ?_
      rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply]
      exact hJ i J₀ (Finset.le_sup (Finset.mem_univ i))
    exact hne J₀ (congrArg Subtype.val h0)
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend lam

  set f : Module.Dual ℂ V := Λ ∘ₗ q ∘ₗ (fixedVectors π K).subtype ∘ₗ e with hfdef
  have hf : f ∈ smoothVectors (Representation.dual π) := by
    refine mem_smoothVectors_of_mem_fixedVectors hKo (mem_fixedVectors_dual.2 fun k hk y => ?_)
    simp only [hfdef, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [fixedProj_apply_act hπ.1 hKc hKo hk]
  have hcoef : ∀ j : ℕ, matrixCoeff π x₀ f (a ^ j) = lam ⟨A^[j] (q x₀), hAI j⟩ := by
    intro j
    simp only [matrixCoeff, hfdef, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [hkey j x₀ hx₀K, ← hAiter]
    exact LinearMap.congr_fun hΛ ⟨A^[j] (q x₀), hAI j⟩

  obtain ⟨C, hC, hsupp⟩ := h x₀ f hf
  obtain ⟨eb, heb⟩ := exists_pow_mul_mem_of_isCompact F n (hC.union hC.inv)
  obtain ⟨i, i', hlt⟩ : ∃ i i', γ i' < γ i := by
    obtain ⟨i, i', hii'⟩ := hγ
    rcases lt_or_gt_of_ne hii' with h' | h'
    · exact ⟨i', i, h'⟩
    · exact ⟨i, i', h'⟩
  have hr := blockRank_lt hlt
  obtain ⟨j, hj, hjne⟩ := hlam (2 * eb + 1)
  have hmem : a ^ j ∈ (Subgroup.center (GL (Fin n) F) : Set (GL (Fin n) F)) * C :=
    hsupp (by rw [Function.mem_support, hcoef]; exact hjne)
  obtain ⟨z, hz, g, hg, hzg⟩ := Set.mem_mul.1 hmem
  obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  have h1 : s * g i i = (a ^ j) i i := by
    rw [← hzg]
    show s * g i i = ((z : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F)) i i
    rw [← hs, Matrix.scalar_apply, diagonal_mul]
  have hginv : g⁻¹ = (a ^ j)⁻¹ * z := by
    rw [← hzg]
    group
  have h2 : (g⁻¹ : GL (Fin n) F) i' i' = ((a ^ j)⁻¹ : GL (Fin n) F) i' i' * s := by
    rw [hginv]
    show ((((a ^ j)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
      (z : Matrix (Fin n) (Fin n) F)) i' i' = _
    rw [← hs, Matrix.scalar_apply, mul_diagonal]
  have hb1 := heb g (Or.inl hg) i i
  have hb2 := heb g⁻¹ (Or.inr (by simpa using hg)) i' i'
  have hprod : ((uniformizer F : F) ^ eb * g i i) * ((uniformizer F : F) ^ eb * (g⁻¹ : GL (Fin n) F) i' i') =
      (uniformizer F : F) ^ ((2 * eb : ℕ) + (((j * blockRank γ i' : ℕ) : ℤ) -
        ((j * blockRank γ i : ℕ) : ℤ))) := by
    rw [h2]
    have h3 : ((uniformizer F : F) ^ eb * g i i) * ((uniformizer F : F) ^ eb *
        (((a ^ j)⁻¹ : GL (Fin n) F) i' i' * s)) =
        (uniformizer F : F) ^ eb * (uniformizer F : F) ^ eb * ((s * g i i) *
          ((a ^ j)⁻¹ : GL (Fin n) F) i' i') := by ring
    rw [h3, h1, hapow, rankTorus_apply_self, rankTorus_inv_apply_self, ← pow_add,
      ← zpow_natCast, ← zpow_add₀ (Cartan.uniformizer_ne_zero F),
      ← zpow_add₀ (Cartan.uniformizer_ne_zero F)]
    congr 1
    push_cast
    ring
  have hnn := nonneg_of_zpow_mem (hprod ▸ mul_mem hb1 hb2)
  have hj' : (j : ℤ) * ((blockRank γ i' : ℤ) + 1) ≤ (j : ℤ) * blockRank γ i :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by positivity)
  push_cast at hnn
  nlinarith
end GroundTheory.Automorphic.Parabolic
