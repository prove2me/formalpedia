-- Prove2me | solution 1 for GlobalTheory.ZH.FieldOfTest.exists_finiteDimensional_of_isComplete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:35:51.946126+00:00
-- url     : https://prove2.me/submissions/fe3e5e5e-c691-45bf-a232-92820f7ee54f

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadic
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
namespace GlobalTheory.ZH.FieldOfTest
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry in
open scoped CategoryTheory.Obj in
open IntermediateField in
private lemma finrank_le_of_le_of_adjoin_finrank_le {K E : Type} [Field K] [Field E] [Algebra K E]
    [CharZero K] (N : ℕ) (F : IntermediateField K E)
    (h : ∀ x ∈ F, Module.finrank K K⟮x⟯ ≤ N) (E' : IntermediateField K E) (hE' : E' ≤ F)
    [FiniteDimensional K E'] : Module.finrank K E' ≤ N := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E'
  have hint : IsIntegral K α := IsIntegral.of_finite K α
  have h1 : Module.finrank K E' = (minpoly K α).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
  have h2 : (minpoly K α).natDegree = Module.finrank K K⟮(α : E)⟯ := by
    have hint' : IsIntegral K (α : E) := hint.map E'.val
    rw [IntermediateField.adjoin.finrank hint', IntermediateField.minpoly_eq]
  rw [h1, h2]
  exact h _ (hE' α.2)
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry in
open scoped CategoryTheory.Obj in
open IntermediateField in
private lemma finiteDimensional_of_finrank_adjoin_le {K E : Type} [Field K] [Field E] [Algebra K E]
    [CharZero K] (N : ℕ) (F : IntermediateField K E) (halg : ∀ x ∈ F, IsIntegral K x)
    (h : ∀ x ∈ F, Module.finrank K K⟮x⟯ ≤ N) : FiniteDimensional K F := by
  classical
  let P : ℕ → Prop := fun d => ∃ E' : IntermediateField K E, E' ≤ F ∧
    FiniteDimensional K E' ∧ Module.finrank K E' = d
  have hP1 : P 1 := ⟨⊥, bot_le, inferInstance, IntermediateField.finrank_bot⟩
  have hbound : ∀ d, P d → d ≤ N := by
    rintro d ⟨E', hE'F, hfin, rfl⟩
    exact finrank_le_of_le_of_adjoin_finrank_le N F h E' hE'F
  obtain ⟨E', hE'F, hfin, hE'd⟩ := Nat.findGreatest_spec (hbound 1 hP1) hP1
  have hmax : ∀ E'' : IntermediateField K E, E'' ≤ F → FiniteDimensional K E'' →
      Module.finrank K E'' ≤ Module.finrank K E' := by
    intro E'' hE'' hfin''
    rw [hE'd]
    exact Nat.le_findGreatest (hbound _ ⟨E'', hE'', hfin'', rfl⟩) ⟨E'', hE'', hfin'', rfl⟩
  have hFE : F ≤ E' := by
    intro x hx
    have hfx : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional (halg x hx)
    have hle : E' ≤ E' ⊔ K⟮x⟯ := le_sup_left
    have heq : E' = E' ⊔ K⟮x⟯ := IntermediateField.eq_of_le_of_finrank_le hle
      (hmax _ (sup_le hE'F ((IntermediateField.adjoin_simple_le_iff).2 hx)) inferInstance)
    rw [heq]
    exact (le_sup_right : K⟮x⟯ ≤ E' ⊔ K⟮x⟯) (IntermediateField.mem_adjoin_simple_self K x)
  obtain rfl : F = E' := le_antisymm hFE hE'F
  exact hfin
end GlobalTheory.ZH.FieldOfTest
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FieldOfTest
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open IntermediateField
namespace GlobalTheory.ZH.FieldOfTest
namespace _root_.GlobalTheory.ZH.FieldOfTest
theorem _root_.solution (p : ℕ) [Fact p.Prime]
    (L : Subfield (PadicAlgCl p)) (hL : IsComplete (L : Set (PadicAlgCl p))) :
    ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧
      (K : Set (PadicAlgCl p)) = L := by
  classical
  have hQ : ∀ a : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) a ∈ L := by
    intro a
    have hcl : IsClosed (L : Set (PadicAlgCl p)) := hL.isClosed
    have hmem := map_mem_closure (continuous_algebraMap ℚ_[p] (PadicAlgCl p))
      (Padic.denseRange_ratCast (p := p) a) (t := (L : Set (PadicAlgCl p))) (by
        rintro _ ⟨q, rfl⟩
        simpa using SubfieldClass.ratCast_mem L q)
    rwa [hcl.closure_eq] at hmem
  let K : IntermediateField ℚ_[p] (PadicAlgCl p) := { L with algebraMap_mem' := hQ }
  haveI : CompleteSpace L := hL.completeSpace_coe
  have hc : Continuous (fun z : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) (z : ℚ_[p])) :=
    (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
  let A : ℕ → Set L := fun n => {x | ∃ c : Fin (n + 1) → ℤ_[p], (∃ i, ‖c i‖ = 1) ∧
    ∑ i, algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) * (x : PadicAlgCl p) ^ (i : ℕ) = 0}
  have hAclosed : ∀ n, IsClosed (A n) := by
    intro n
    have hA : A n = Prod.snd '' {q : (Fin (n + 1) → ℤ_[p]) × L | (∃ i, ‖q.1 i‖ = 1) ∧
        ∑ i, algebraMap ℚ_[p] (PadicAlgCl p) (q.1 i : ℚ_[p]) * (q.2 : PadicAlgCl p) ^ (i : ℕ)
          = 0} := by
      ext x
      simp [A]
    rw [hA]
    apply isClosedMap_snd_of_compactSpace
    apply IsClosed.inter
    · have hset : {q : (Fin (n + 1) → ℤ_[p]) × L | ∃ i, ‖q.1 i‖ = 1} =
          ⋃ i, {q : (Fin (n + 1) → ℤ_[p]) × L | ‖q.1 i‖ = 1} := by
        ext q
        simp
      have hcl : IsClosed {q : (Fin (n + 1) → ℤ_[p]) × L | ∃ i, ‖q.1 i‖ = 1} := by
        rw [hset]
        exact isClosed_iUnion_of_finite fun i =>
          isClosed_eq (continuous_norm.comp ((continuous_apply i).comp continuous_fst))
            continuous_const
      exact hcl
    · exact isClosed_eq (continuous_finset_sum _ fun i _ =>
        (hc.comp ((continuous_apply i).comp continuous_fst)).mul
          ((continuous_subtype_val.comp continuous_snd).pow _)) continuous_const
  have hcover : ⋃ n, A n = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨f, hf0, hfx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) (x : PadicAlgCl p)
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (f.natDegree + 1))
      (fun i => ‖f.coeff i‖) ⟨f.natDegree, by simp⟩
    have hc0 : f.coeff i₀ ≠ 0 := by
      intro h0
      apply hf0
      have := hmax f.natDegree (by simp)
      rw [h0, norm_zero] at this
      exact Polynomial.leadingCoeff_eq_zero.1 (norm_le_zero_iff.1 this)
    let c : Fin (f.natDegree + 1) → ℤ_[p] := fun i => ⟨f.coeff i / f.coeff i₀, by
      rw [norm_div]
      exact div_le_one_of_le₀ (hmax i (Finset.mem_range.2 i.2)) (norm_nonneg _)⟩
    refine ⟨f.natDegree, c, ⟨⟨i₀, Finset.mem_range.1 hi₀⟩, ?_⟩, ?_⟩
    · show ‖f.coeff i₀ / f.coeff i₀‖ = 1
      rw [div_self hc0, norm_one]
    · have hsum : ∑ i : Fin (f.natDegree + 1), algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) *
          (x : PadicAlgCl p) ^ (i : ℕ) = (algebraMap ℚ_[p] (PadicAlgCl p) (f.coeff i₀))⁻¹ *
          ∑ i ∈ Finset.range (f.natDegree + 1),
            algebraMap ℚ_[p] (PadicAlgCl p) (f.coeff i) * (x : PadicAlgCl p) ^ i := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        show algebraMap ℚ_[p] (PadicAlgCl p) (f.coeff i / f.coeff i₀) * _ = _
        rw [map_div₀, div_eq_inv_mul, _root_.mul_assoc]
      rw [hsum, Polynomial.aeval_eq_sum_range] at *
      simp only [Algebra.smul_def] at hfx
      rw [hfx, mul_zero]
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hAclosed hcover
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior a ha
  have hdeg : ∀ y : L, y ∈ A n → (minpoly ℚ_[p] (y : PadicAlgCl p)).natDegree ≤ n := by
    rintro y ⟨c, ⟨i, hi⟩, hsum⟩
    let g : Polynomial ℚ_[p] :=
      ∑ j : Fin (n + 1), Polynomial.C (c j : ℚ_[p]) * Polynomial.X ^ (j : ℕ)
    have hgi : g.coeff i = c i := by
      simp [g, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj]
    have hg0 : g ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hgi
      have : ‖c i‖ = 0 := by
        show ‖(c i : ℚ_[p])‖ = 0
        rw [← hgi, norm_zero]
      rw [hi] at this
      exact one_ne_zero this
    have hgy : Polynomial.aeval (y : PadicAlgCl p) g = 0 := by
      simpa [g, map_sum] using hsum
    have hgdeg : g.natDegree ≤ n :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)
    exact (Polynomial.natDegree_le_natDegree
      (minpoly.degree_le_of_ne_zero ℚ_[p] _ hg0 hgy)).trans hgdeg
  have hint : ∀ z : PadicAlgCl p, IsIntegral ℚ_[p] z := fun z => Algebra.IsIntegral.isIntegral z
  have hfr : ∀ y : L, y ∈ A n → Module.finrank ℚ_[p] ℚ_[p]⟮(y : PadicAlgCl p)⟯ ≤ n := by
    intro y hy
    rw [IntermediateField.adjoin.finrank (hint _)]
    exact hdeg y hy
  refine ⟨K, ?_, rfl⟩
  refine finiteDimensional_of_finrank_adjoin_le (n * n) K (fun x _ => hint x) fun x hx => ?_
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < r / (‖x‖ + 1) by positivity) hp1
  let b : L := a + ⟨(p : PadicAlgCl p) ^ j * x, L.mul_mem (L.pow_mem (_root_.natCast_mem L p) j) hx⟩
  have hb : b ∈ A n := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    show ‖(a : PadicAlgCl p) + (p : PadicAlgCl p) ^ j * x - a‖ < r
    rw [add_sub_cancel_left, norm_mul, norm_pow]
    calc ‖(p : PadicAlgCl p)‖ ^ j * ‖x‖ ≤ r / (‖x‖ + 1) * ‖x‖ := by gcongr
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg x]
  have ha' : a ∈ A n := interior_subset ha
  haveI := IntermediateField.adjoin.finiteDimensional (hint (a : PadicAlgCl p))
  haveI := IntermediateField.adjoin.finiteDimensional (hint (b : PadicAlgCl p))
  have hxmem : x ∈ ℚ_[p]⟮(a : PadicAlgCl p)⟯ ⊔ ℚ_[p]⟮(b : PadicAlgCl p)⟯ := by
    have hpj : ((p : PadicAlgCl p) ^ j) ≠ 0 := pow_ne_zero _ (by
      have := (Fact.out : p.Prime).ne_zero
      exact_mod_cast this)
    have hx' : x = ((b : PadicAlgCl p) - a) / (p : PadicAlgCl p) ^ j := by
      show x = ((a : PadicAlgCl p) + (p : PadicAlgCl p) ^ j * x - a) / _
      field_simp
      ring
    rw [hx']
    refine div_mem (sub_mem ((le_sup_right : ℚ_[p]⟮(b : PadicAlgCl p)⟯ ≤ _)
      (IntermediateField.mem_adjoin_simple_self _ _))
      ((le_sup_left : ℚ_[p]⟮(a : PadicAlgCl p)⟯ ≤ _)
      (IntermediateField.mem_adjoin_simple_self _ _))) (pow_mem (_root_.natCast_mem _ p) j)
  calc Module.finrank ℚ_[p] ℚ_[p]⟮x⟯
      ≤ Module.finrank ℚ_[p] ↥(ℚ_[p]⟮(a : PadicAlgCl p)⟯ ⊔ ℚ_[p]⟮(b : PadicAlgCl p)⟯) :=
        IntermediateField.finrank_le_of_le_right
          ((IntermediateField.adjoin_simple_le_iff).2 hxmem)
    _ ≤ Module.finrank ℚ_[p] ℚ_[p]⟮(a : PadicAlgCl p)⟯ *
          Module.finrank ℚ_[p] ℚ_[p]⟮(b : PadicAlgCl p)⟯ :=
        IntermediateField.finrank_sup_le _ _
    _ ≤ n * n := Nat.mul_le_mul (hfr a ha') (hfr b hb)
end _root_.GlobalTheory.ZH.FieldOfTest
end GlobalTheory.ZH.FieldOfTest
