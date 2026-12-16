-- Prove2me | solution 1 for P06PartialXorLinearCertificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T05:57:48.331165+00:00
-- url     : https://prove2.me/submissions/5f7576d5-cae2-477c-923d-9059f3d6f4b9

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Combinatorics.Nullstellensatz
import Definitions.hex_48.hex_ae.Def_P06PartialXor

/-!
Formalization of the P06-06 clause semantics and exact source-degree-one IPS
model. Clauses use canonical representatives of local rows; repeated clause
polynomials remain repeated source occurrences. The iff theorem is proved for
the complete blocks selected in the finite system.
-/

namespace XorPartial

open Definitions.Def_P06PartialXor
export Definitions.Def_P06PartialXor (failure)

/-- A monomial of support size at least two cannot be supported inside two
distinct blocks whose variable supports meet in at most one variable. -/
theorem no_shared_high_support {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (S : κ → Finset ι) (hS : PairwiseOne S) {b c : κ}
    (hbc : b ≠ c) {T : Finset ι}
    (hb : T ⊆ S b) (hc : T ⊆ S c) (hlarge : 2 ≤ T.card) : False := by
  have ht : T ⊆ S b ∩ S c := Finset.subset_inter hb hc
  have hcard := Finset.card_mono ht
  have hcap := hS b c hbc
  omega




/-- Flip one Boolean coordinate by adding the nonzero element of `F₂`. -/
def flipBit {ι : Type*} [DecidableEq ι] (x : Assignment ι) (i : ι) : Assignment ι :=
  Function.update x i (x i + 1)

/-- Affine functions restricted to a block's variable support. -/
def blockAffine {ι : Type*} (b : XorBlock ι) (constant : F2)
    (coeff : ι → F2) (x : Assignment ι) : F2 :=
  constant + ∑ i ∈ b.support, coeff i * x i

theorem blockAffine_flip {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (constant : F2) (coeff : ι → F2)
    (x : Assignment ι) (i : ι) :
    blockAffine b constant coeff (flipBit x i) =
      blockAffine b constant coeff x +
        (if i ∈ b.support then coeff i else 0) := by
  classical
  have hpoint (j : ι) :
      coeff j * flipBit x i j =
        coeff j * x j + (if j = i then coeff i else 0) := by
    by_cases hji : j = i <;> simp [flipBit, Function.update, hji] <;> ring
  simp [blockAffine, hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring


/-- A block parity changes under a coordinate flip exactly when that
coordinate belongs to its affine support. -/
theorem blockParity_flip {ι : Type*} [DecidableEq ι] (b : XorBlock ι)
    (x : Assignment ι) (i : ι) :
    blockParity b (flipBit x i) =
      blockParity b x + (if i ∈ b.support then 1 else 0) := by
  classical
    have hpoint (j : ι) : flipBit x i j = x j + (if j = i then 1 else 0) := by
      by_cases hji : j = i <;> simp [flipBit, Function.update, hji]
    simp [blockParity, hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- The affine support of a block parity is exactly the set of coordinates
whose flip changes its value. -/
theorem block_support_iff_flip_changes {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (i : ι) :
    i ∈ b.support ↔ ∀ x : Assignment ι,
      blockParity b (flipBit x i) ≠ blockParity b x := by
  constructor
  · intro hi x heq
    have heq' : blockParity b x + 1 = blockParity b x + 0 := by
      simpa [blockParity_flip, hi] using heq
    exact one_ne_zero (add_left_cancel heq')
  · intro h
    by_contra hi
    have heq := blockParity_flip b (fun _ => 0) i
    simp [hi] at heq
    exact (h (fun _ => 0)) heq




theorem canonicalRow_zeroOutsideSupport {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (x : Assignment ι) :
    rowZeroOutsideSupport b (canonicalRow b x) := by
  intro i hi
  simp [canonicalRow, hi]

theorem canonicalRow_agreesOnSupport {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (x : Assignment ι) :
    ∀ i ∈ b.support, canonicalRow b x i = x i := by
  intro i hi
  simp [canonicalRow, hi]

theorem canonicalRow_unique {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (x y : Assignment ι)
    (hy : rowZeroOutsideSupport b y)
    (hxy : ∀ i ∈ b.support, y i = x i) :
    y = canonicalRow b x := by
  funext i
  by_cases hi : i ∈ b.support
  · simp [canonicalRow, hi, hxy i hi]
  · simp [canonicalRow, hi, hy i hi]






/-- Clause rows agreeing on the support define the same formal source,
regardless of irrelevant coordinates outside the support. -/
theorem failurePoly_congr {ι : Type*} [DecidableEq ι]
    (c d : Clause ι) (hs : c.support = d.support)
    (hr : ∀ i ∈ c.support, c.falsifyingRow i = d.falsifyingRow i) :
    failurePoly c = failurePoly d := by
  simp only [failurePoly]
  rw [hs]
  apply Finset.prod_congr rfl
  intro i hi
  have hc : i ∈ c.support := by simpa [hs] using hi
  simp [clauseFactor, hr i hc]
/-- Canonicalizing any raw global falsifying row preserves its clause source:
only support coordinates define the clause. -/
theorem failurePoly_canonicalRow {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (x : Assignment ι) :
    failurePoly (clauseForRow b x) =
      failurePoly (clauseForRow b (canonicalRow b x)) := by
  apply failurePoly_congr
  · rfl
  · intro i hi
    exact (canonicalRow_agreesOnSupport b x i hi).symm

private theorem clauseFactor_vars_subset_singleton {ι : Type*} [DecidableEq ι]
    (i : ι) (a : F2) : (clauseFactor i a).vars ⊆ {i} := by
  by_cases ha : a = 1
  · simp [clauseFactor, ha]
  · calc
      (clauseFactor i a).vars ⊆
          (1 : MvPolynomial ι F2).vars ∪ (MvPolynomial.X i).vars := by
            simp only [clauseFactor, if_neg ha]
            exact MvPolynomial.vars_sub_subset
              (p := (1 : MvPolynomial ι F2)) (q := MvPolynomial.X i)
      _ = {i} := by
        rw [show (MvPolynomial.X i : MvPolynomial ι F2).vars = {i} from
          MvPolynomial.vars_X]
        simp

/-- Every variable in a clause source belongs to its block support. -/
theorem failurePoly_vars_subset_support {ι : Type*} [DecidableEq ι]
    (c : Clause ι) : (failurePoly c).vars ⊆ c.support := by
  rw [failurePoly]
  apply Finset.Subset.trans (MvPolynomial.vars_prod _)
  intro z hz
  rcases Finset.mem_biUnion.mp hz with ⟨i, hi, hzi⟩
  have hs := clauseFactor_vars_subset_singleton i (c.falsifyingRow i) hzi
  have hzi' : z = i := Finset.mem_singleton.mp hs
  simpa [hzi'] using hi

/-- Distinct blocks cannot contain the same clause-source monomial whose
variable support has at least two elements. -/
theorem no_shared_high_clause_monomial {κ ι : Type*} [Fintype κ]
    [DecidableEq ι] (S : κ → Finset ι) (hS : PairwiseOne S)
    {b c : κ} (hbc : b ≠ c) (cb cc : Clause ι)
    (hcb : cb.support = S b) (hcc : cc.support = S c)
    {m : ι →₀ ℕ}
    (hmb : m ∈ (failurePoly cb).support)
    (hmc : m ∈ (failurePoly cc).support)
    (hlarge : 2 ≤ m.support.card) : False := by
  have hleft' : m.support ⊆ cb.support :=
    (MvPolynomial.support_subset_vars_of_mem_support hmb).trans
      (failurePoly_vars_subset_support cb)
  have hright' : m.support ⊆ cc.support :=
    (MvPolynomial.support_subset_vars_of_mem_support hmc).trans
      (failurePoly_vars_subset_support cc)
  have hleft : m.support ⊆ S b := by simpa [hcb] using hleft'
  have hright : m.support ⊆ S c := by simpa [hcc] using hright'
  exact no_shared_high_support S hS hbc hleft hright hlarge







/-- Boolean generators have source degree exactly two, even though they
vanish as functions on Boolean assignments. -/
theorem booleanGenerator_sourceDegree {ι : Type*} [DecidableEq ι] (i : ι) :
    sourceDegree (booleanGenerator i) = 2 := by
  rw [sourceDegree, booleanGenerator, sub_eq_add_neg]
  calc
    (MvPolynomial.X i ^ 2 + -MvPolynomial.X i).totalDegree =
        (MvPolynomial.X i ^ 2).totalDegree := by
          apply MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
          rw [MvPolynomial.totalDegree_neg]
          simp
    _ = 2 := by simp

private theorem failureFactor_degree_le_one {ι : Type*} [DecidableEq ι] (i : ι) (a : F2) :
    (clauseFactor i a).totalDegree ≤ 1 := by
  by_cases ha : a = 1
  · simp [clauseFactor, ha]
  · simp only [clauseFactor, if_neg ha]
    calc
      ((1 : MvPolynomial ι F2) - MvPolynomial.X i).totalDegree ≤
          max (1 : MvPolynomial ι F2).totalDegree (MvPolynomial.X i).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
      _ = 1 := by simp

/-- The unreduced formal degree of a clause source is at most its support size. -/
theorem failurePoly_sourceDegree_le {ι : Type*} [DecidableEq ι] (c : Clause ι) :
    sourceDegree (failurePoly c) ≤ c.support.card := by
  rw [sourceDegree, failurePoly]
  calc
    (∏ i ∈ c.support, clauseFactor i (c.falsifyingRow i)).totalDegree
        ≤ ∑ i ∈ c.support, (clauseFactor i (c.falsifyingRow i)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ c.support, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      exact failureFactor_degree_le_one i (c.falsifyingRow i)
    _ = c.support.card := by simp
private theorem clauseFactor_degreeOf_le_indicator {ι : Type*} [DecidableEq ι]
    (j i : ι) (a : F2) :
    (clauseFactor j a).degreeOf i ≤ if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst j
    simpa using
      (MvPolynomial.degreeOf_le_totalDegree (clauseFactor i a) i).trans
        (failureFactor_degree_le_one i a)
  · have hv : i ∉ (clauseFactor j a).vars := by
      intro hiv
      have hs := clauseFactor_vars_subset_singleton j a hiv
      exact hji (Finset.mem_singleton.mp hs).symm
    have hz : (clauseFactor j a).degreeOf i = 0 := by
      by_contra hn
      exact hv ((MvPolynomial.mem_vars_iff_degreeOf_ne_zero).2 hn)
    simpa [hji, hz]

/-- Every formal monomial in a clause source is squarefree: each variable
exponent is at most one. -/
theorem failurePoly_squarefree {ι : Type*} [DecidableEq ι] (c : Clause ι)
    {m : ι →₀ ℕ} (hm : m ∈ (failurePoly c).support) :
    ∀ i, m i ≤ 1 := by
  intro i
  have hdeg : m i ≤ (failurePoly c).degreeOf i :=
    MvPolynomial.le_degreeOf_of_mem_support i hm
  exact hdeg.trans (by
    calc
      (failurePoly c).degreeOf i ≤
          ∑ j ∈ c.support, if j = i then 1 else 0 := by
            rw [failurePoly]
            calc
              (∏ j ∈ c.support, clauseFactor j (c.falsifyingRow j)).degreeOf i
                  ≤ ∑ j ∈ c.support, (clauseFactor j (c.falsifyingRow j)).degreeOf i :=
                    MvPolynomial.degreeOf_prod_le i c.support
                      (fun j => clauseFactor j (c.falsifyingRow j))
              _ ≤ ∑ j ∈ c.support, if j = i then 1 else 0 := by
                apply Finset.sum_le_sum
                intro j hj
                exact clauseFactor_degreeOf_le_indicator j i (c.falsifyingRow j)
      _ = if i ∈ c.support then 1 else 0 := by simp
      _ ≤ 1 := by split <;> omega)



private theorem f2_cases (z : F2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> (first | exact Or.inl rfl | exact Or.inr rfl)

private theorem f2_add_eq {a b : F2} (h : a + b = 0) : a = b := by
  rcases f2_cases a with ha | ha <;> rcases f2_cases b with hb | hb <;>
    simp [ha, hb] at h ⊢
private noncomputable def homogenizedBlockEquation {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (b : κ) :
    (F2 × Assignment ι) →ₗ[F2] F2 where
  toFun z := blockParity (S.blocks b) z.2 + (S.blocks b).rhs * z.1
  map_add' := by
    intro z w
    simp [blockParity, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro a z
    simp [blockParity, smul_eq_mul, Prod.smul_mk]
    rw [← Finset.mul_sum]
    ring


private noncomputable def completeBlockHomogenizedEquation
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (b : κ) :
    (F2 × Assignment ι) →ₗ[F2] F2 := by
  classical
  exact if isCompleteBlock S b then homogenizedBlockEquation S b else 0


private noncomputable def homogenizingCoordinate {ι : Type*} :
    (F2 × Assignment ι) →ₗ[F2] F2 where
  toFun z := z.1
  map_add' := by intro z w; rfl
  map_smul' := by intro a z; rfl


set_option maxHeartbeats 2000000 in
theorem completeBlocks_dual_linear_combination {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (hinconsistent : completeBlocksInconsistent S) :
    ∃ weight : κ → F2,
      (∀ b, ¬ isCompleteBlock S b → weight b = 0) ∧
      ∀ x : Assignment ι,
        (∑ b : κ, weight b *
          (blockParity (S.blocks b) x + (S.blocks b).rhs)) = 1 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L : κ → (F2 × Assignment ι) →ₗ[F2] F2 :=
    fun b => completeBlockHomogenizedEquation S b
  let K : (F2 × Assignment ι) →ₗ[F2] F2 := homogenizingCoordinate
  have hker : (⨅ b : κ, LinearMap.ker (L b)) ≤ LinearMap.ker K := by
    intro z hz
    by_contra hnz
    have ht : z.1 = 1 := by
      rcases f2_cases z.1 with h0 | h1
      · exact False.elim (hnz h0)
      · exact h1
    obtain ⟨b, hbcomplete, hviol⟩ := hinconsistent z.2
    have hmem : z ∈ LinearMap.ker (L b) :=
      (Submodule.mem_iInf (fun i : κ => LinearMap.ker (L i))).mp hz b
    have heq := LinearMap.mem_ker.mp hmem
    have hpar : blockParity (S.blocks b) z.2 + (S.blocks b).rhs = 0 := by
      simpa [L, completeBlockHomogenizedEquation, hbcomplete,
        homogenizedBlockEquation, ht] using heq
    exact hviol (f2_add_eq hpar)
  have hspan : K ∈ Submodule.span F2 (Set.range L) :=
    _root_.mem_span_of_iInf_ker_le_ker
      (ι := κ) (𝕜 := F2) (E := F2 × Assignment ι)
      (L := L) (K := K) hker
  obtain ⟨alpha, hcomb⟩ :=
    (Submodule.mem_span_range_iff_exists_fun F2 (v := L) (x := K)).1 hspan
  refine ⟨fun b => if isCompleteBlock S b then alpha b else 0, ?_⟩
  constructor
  · intro b hb
    simp [hb]
  · intro x
    have heval := congrArg (fun f : (F2 × Assignment ι) →ₗ[F2] F2 => f (1, x)) hcomb
    have hsum :
        (∑ b : κ, if isCompleteBlock S b then
          alpha b * (blockParity (S.blocks b) x + (S.blocks b).rhs) else 0) = 1 := by
      calc
        (∑ b : κ, if isCompleteBlock S b then
          alpha b * (blockParity (S.blocks b) x + (S.blocks b).rhs) else 0)
            =
          ∑ b : κ, (if isCompleteBlock S b then
            alpha b • homogenizedBlockEquation S b else 0) (1, x) := by
              apply Finset.sum_congr rfl
              intro b hb
              by_cases h : isCompleteBlock S b
              · simp [h, homogenizedBlockEquation, LinearMap.smul_apply, blockParity]
              · simp [h]
        _ = 1 := by
          simpa [L, K, completeBlockHomogenizedEquation,
            homogenizingCoordinate] using heval
    calc
      (∑ b : κ, (if isCompleteBlock S b then alpha b else 0) *
          (blockParity (S.blocks b) x + (S.blocks b).rhs))
          =
        ∑ b : κ, if isCompleteBlock S b then
          alpha b * (blockParity (S.blocks b) x + (S.blocks b).rhs) else 0 := by
            apply Finset.sum_congr rfl
            intro b hb
            by_cases h : isCompleteBlock S b <;> simp [h]
      _ = 1 := hsum




private theorem blockParity_update_zero {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) {i : ι} (hi : i ∈ b.support) :
    blockParity b (Function.update (fun _ => 0) i b.rhs) = b.rhs := by
  simp [blockParity, Function.update, Finset.sum_ite_eq', hi]

/-- An affine function that vanishes on the satisfying hyperplane is either
zero or exactly the complete block-conflict affine function. -/
theorem blockAffine_zero_on_hyperplane {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (constant : F2) (coeff : ι → F2)
    (hzero : ∀ x, blockParity b x = b.rhs → blockAffine b constant coeff x = 0) :
    (∀ x, blockAffine b constant coeff x = 0) ∨
      (∀ x, blockAffine b constant coeff x = blockParity b x + b.rhs) := by
  classical
  obtain ⟨i₀, hi₀⟩ := b.support_nonempty
  let x₀ : Assignment ι := Function.update (fun _ => 0) i₀ b.rhs
  have hbase : blockParity b x₀ = b.rhs := by
    simpa [x₀] using blockParity_update_zero b hi₀
  have hbaseF : blockAffine b constant coeff x₀ = 0 := hzero x₀ hbase
  have hcoeff : ∀ j ∈ b.support, coeff j = coeff i₀ := by
    intro j hj
    by_cases hji : j = i₀
    · simpa [hji]
    · let x₂ := flipBit (flipBit x₀ i₀) j
      have hpar : blockParity b x₂ = b.rhs := by
        dsimp [x₂]
        rw [blockParity_flip, blockParity_flip]
        have hdouble : b.rhs + 1 + 1 = b.rhs := by
          calc
            b.rhs + 1 + 1 = b.rhs + (1 + 1) := by ac_rfl
            _ = b.rhs := by rw [ZModModule.add_self, add_zero]
        simpa [hi₀, hj, hbase] using hdouble
      have hval : blockAffine b constant coeff x₂ = 0 := hzero x₂ hpar
      have hstep :
          blockAffine b constant coeff x₂ =
            blockAffine b constant coeff x₀ + coeff i₀ + coeff j := by
        dsimp [x₂]
        rw [blockAffine_flip, blockAffine_flip]
        simp [hi₀, hj, add_assoc]
      have hsum : coeff i₀ + coeff j = 0 := by
        simpa [hstep, hbaseF, add_assoc] using hval
      exact (f2_add_eq hsum).symm
  have hlinear (x : Assignment ι) :
      (∑ j ∈ b.support, coeff j * x j) =
        coeff i₀ * blockParity b x := by
    calc
      (∑ j ∈ b.support, coeff j * x j) =
          ∑ j ∈ b.support, coeff i₀ * x j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hcoeff j hj]
      _ = coeff i₀ * blockParity b x := by
            rw [← Finset.mul_sum, blockParity]
  have hconstant : constant + coeff i₀ * b.rhs = 0 := by
    simpa [blockAffine, hlinear, hbase] using hbaseF
  rcases f2_cases (coeff i₀) with hl0 | hl1
  · left
    have hc : constant = 0 := by simpa [hl0] using hconstant
    intro x
    simp [blockAffine, hlinear x, hl0, hc]
  · right
    have hc : constant = b.rhs := by
      have hcr : constant + b.rhs = 0 := by simpa [hl1] using hconstant
      have hneg : constant = -b.rhs := (eq_neg_iff_add_eq_zero).2 hcr
      simpa using hneg
    intro x
    rw [blockAffine, hlinear x, hl1, hc]
    ring

theorem eval_booleanGenerator {ι : Type*} [DecidableEq ι]
    (x : Assignment ι) (i : ι) :
    MvPolynomial.eval x (booleanGenerator i) = 0 := by
  rcases f2_cases (x i) with hx | hx <;>
    simp [booleanGenerator, hx, MvPolynomial.eval_X]


private theorem eval_failure_factor {ι : Type*} (x : Assignment ι) (i : ι)
    (a : F2) :
    MvPolynomial.eval x (if a = 1 then MvPolynomial.X i else 1 - MvPolynomial.X i) =
      (if x i = a then 1 else 0) := by
  rcases f2_cases a with ha | ha <;> rcases f2_cases (x i) with hx | hx <;>
    simp [ha, hx, MvPolynomial.eval_X]

theorem eval_failurePoly {ι : Type*} [DecidableEq ι] (c : Clause ι)
    (x : Assignment ι) :
    MvPolynomial.eval x (failurePoly c) = failure c x := by
  simp only [failurePoly, clauseFactor, failure, MvPolynomial.eval_prod]
  congr 1
  funext i
  exact eval_failure_factor x i (c.falsifyingRow i)

private theorem prod_zero_one_eq_one_iff {ι : Type*} (s : Finset ι)
    (f : ι → F2) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      simp only [Finset.mem_insert, forall_eq_or_imp]
      have hfa := hf a (by simp)
      have hfs : ∀ i ∈ s, f i = 0 ∨ f i = 1 := fun i hi => hf i (by simp [hi])
      rcases hfa with h0 | h1
      · simp [h0]
      · simp [h1, ih hfs]

theorem failure_eq_one_iff {ι : Type*} (c : Clause ι) (x : Assignment ι) :
    failure c x = 1 ↔ ∀ i ∈ c.support, x i = c.falsifyingRow i := by
  classical
  rw [failure, prod_zero_one_eq_one_iff]
  · simp
  · intro i hi
    split <;> simp

theorem failure_eq_rowIndicator {ι : Type*} (c : Clause ι)
    (x : Assignment ι) :
    failure c x =
      if ∀ i ∈ c.support, x i = c.falsifyingRow i then 1 else 0 := by
  by_cases hrow : ∀ i ∈ c.support, x i = c.falsifyingRow i
  · rw [if_pos hrow]
    exact (failure_eq_one_iff c x).2 hrow
  · have hne : failure c x ≠ 1 := fun h =>
      hrow ((failure_eq_one_iff c x).1 h)
    rcases f2_cases (failure c x) with h0 | h1
    · simp [h0, hrow]
    · exact (hne h1).elim
/-- A row matches an assignment on precisely the block's used coordinates. -/
def rowAgrees {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (x row : Assignment ι) : Prop :=
  ∀ i ∈ b.support, x i = row i

/-- Sum of the failure indicators of the selected local rows. -/
def selectedBlockFailureSum {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (rows : Finset (Assignment ι)) (x : Assignment ι) : F2 :=
  ∑ row ∈ rows, failure (clauseForRow b row) x

/-- For distinct canonical local rows, a selected-clause sum is the indicator
of membership in the selected row set. -/
theorem selectedBlockFailureSum_eq_one_iff {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (rows : Finset (Assignment ι))
    (hcanon : ∀ row ∈ rows, rowZeroOutsideSupport b row)
    (x : Assignment ι) :
    selectedBlockFailureSum b rows x = 1 ↔
      ∃ row ∈ rows, rowAgrees b x row := by
  classical
  by_cases hex : ∃ row ∈ rows, rowAgrees b x row
  · obtain ⟨r, hr, hmatch⟩ := hex
    have hsum : selectedBlockFailureSum b rows x = 1 := by
      rw [selectedBlockFailureSum, Finset.sum_eq_single r]
      · exact (failure_eq_one_iff (clauseForRow b r) x).2
          (by simpa [clauseForRow, rowAgrees] using hmatch)
      · intro s hs hsr
        have hrEq : r = canonicalRow b x :=
          canonicalRow_unique b x r (hcanon r hr)
            (fun i hi => (hmatch i hi).symm)
        have hnot : ¬ rowAgrees b x s := by
          intro hsm
          have hsEq := canonicalRow_unique b x s (hcanon s hs)
            (fun i hi => (hsm i hi).symm)
          exact hsr (hsEq.trans hrEq.symm)
        have hnot' :
            ¬ ∀ i ∈ (clauseForRow b s).support,
              x i = (clauseForRow b s).falsifyingRow i := by
          simpa [clauseForRow, rowAgrees] using hnot
        rw [failure_eq_rowIndicator]
        simp [hnot']
      · intro hnot
        exact (hnot hr).elim
    constructor
    · intro _
      exact ⟨r, hr, hmatch⟩
    · intro _
      exact hsum
  · have hsum : selectedBlockFailureSum b rows x = 0 := by
      rw [selectedBlockFailureSum]
      apply Finset.sum_eq_zero
      intro row hrow
      have hnot : ¬ rowAgrees b x row := fun h => hex ⟨row, hrow, h⟩
      have hnot' :
          ¬ ∀ i ∈ (clauseForRow b row).support,
            x i = (clauseForRow b row).falsifyingRow i := by
        simpa [clauseForRow, rowAgrees] using hnot
      rw [failure_eq_rowIndicator]
      simp [hnot']
    constructor
    · intro heq
      rw [hsum] at heq
      exact (zero_ne_one heq).elim
    · intro ⟨row, hrow, hmatch⟩
      exact (hex ⟨row, hrow, hmatch⟩).elim

theorem blockParity_eq_of_rowAgrees {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (x y : Assignment ι)
    (hxy : rowAgrees b x y) :
    blockParity b x = blockParity b y := by
  unfold blockParity
  apply Finset.sum_congr rfl
  intro i hi
  rw [hxy i hi]

/-- A partial clause selection from one XOR block vanishes on its
satisfying hyperplane. -/
theorem selectedBlockFailureSum_zero_on_satisfying {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : XorBlock ι) (rows : Finset (Assignment ι))
    (hsel : rows ⊆ violationRows b) (x : Assignment ι)
    (hpar : blockParity b x = b.rhs) :
    selectedBlockFailureSum b rows x = 0 := by
  have hcanon : ∀ row ∈ rows, rowZeroOutsideSupport b row := by
    intro row hr
    have hv : row ∈ violationRows b := hsel hr
    have hv' : rowZeroOutsideSupport b row ∧ blockParity b row ≠ b.rhs := by
      simpa [violationRows] using hv
    exact hv'.1
  have hnot : selectedBlockFailureSum b rows x ≠ 1 := by
    intro hone
    obtain ⟨row, hr, hmatch⟩ :=
      (selectedBlockFailureSum_eq_one_iff b rows hcanon x).mp hone
    have hv : row ∈ violationRows b := hsel hr
    have hv' : rowZeroOutsideSupport b row ∧ blockParity b row ≠ b.rhs := by
      simpa [violationRows] using hv
    have hrowPar : blockParity b row ≠ b.rhs := hv'.2
    have hrowParEq : blockParity b row = b.rhs := by
      calc
        blockParity b row = blockParity b x :=
          (blockParity_eq_of_rowAgrees b x row hmatch).symm
        _ = b.rhs := hpar
    exact hrowPar hrowParEq
  rcases f2_cases (selectedBlockFailureSum b rows x) with h0 | h1
  · exact h0
  · exact (hnot h1).elim
private theorem f2_add_one_of_ne {a b : F2} (h : a ≠ b) : a + b = 1 := by
  rcases f2_cases a with ha | ha <;> rcases f2_cases b with hb | hb <;>
    simp [ha, hb] at h ⊢

/-- Formal polynomial sum of every canonical clause in a block's violation
table. -/
noncomputable def fullViolationFailurePoly {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : XorBlock ι) : MvPolynomial ι F2 :=
  ∑ row ∈ violationRows b, failurePoly (clauseForRow b row)


theorem eval_fullViolationFailurePoly {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : XorBlock ι) (x : Assignment ι) :
    MvPolynomial.eval x (fullViolationFailurePoly b) =
      selectedBlockFailureSum b (violationRows b) x := by
  simp [fullViolationFailurePoly, selectedBlockFailureSum, eval_failurePoly]


theorem failurePoly_degreeOf_le_one {ι : Type*} [DecidableEq ι]
    (c : Clause ι) (i : ι) :
    MvPolynomial.degreeOf i (failurePoly c) ≤ 1 :=
  (MvPolynomial.degreeOf_le_iff).2
    (fun m hm => failurePoly_squarefree c hm i)



theorem fullViolationFailureSum_eq_parity_add_rhs {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : XorBlock ι) (x : Assignment ι) :
    selectedBlockFailureSum b (violationRows b) x =
      blockParity b x + b.rhs := by
  by_cases hpar : blockParity b x = b.rhs
  · have hzero := selectedBlockFailureSum_zero_on_satisfying
      b (violationRows b) (by intro row hr; exact hr) x hpar
    calc
      selectedBlockFailureSum b (violationRows b) x = 0 := hzero
      _ = blockParity b x + b.rhs := by
        rw [hpar]
        have htwo : (2 : F2) = 0 := CharP.cast_eq_zero F2 2
        rw [← two_mul, htwo, zero_mul]
  · have hcanon : ∀ row ∈ violationRows b, rowZeroOutsideSupport b row := by
      intro row hr
      have hv : row ∈ violationRows b := hr
      have hv' : rowZeroOutsideSupport b row ∧ blockParity b row ≠ b.rhs := by
        simpa [violationRows] using hv
      exact hv'.1
    have hmatch : rowAgrees b x (canonicalRow b x) := by
      intro i hi
      exact (canonicalRow_agreesOnSupport b x i hi).symm
    have hcanpar := blockParity_eq_of_rowAgrees b x (canonicalRow b x) hmatch
    have hcanneq : blockParity b (canonicalRow b x) ≠ b.rhs := by
      intro heq
      exact hpar (hcanpar.trans heq)
    have hcanviol : canonicalRow b x ∈ violationRows b := by
      have hv : rowZeroOutsideSupport b (canonicalRow b x) ∧
          blockParity b (canonicalRow b x) ≠ b.rhs :=
        ⟨canonicalRow_zeroOutsideSupport b x, hcanneq⟩
      simpa [violationRows] using hv
    have hone : selectedBlockFailureSum b (violationRows b) x = 1 :=
      (selectedBlockFailureSum_eq_one_iff b (violationRows b) hcanon x).2
        ⟨canonicalRow b x, hcanviol, hmatch⟩
    exact hone.trans (f2_add_one_of_ne hpar).symm

/-- The formal parity residual polynomial for a block. -/
noncomputable def blockEquationPoly {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) : MvPolynomial ι F2 :=
  MvPolynomial.C b.rhs + ∑ i ∈ b.support, MvPolynomial.X i


theorem eval_blockEquationPoly {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (x : Assignment ι) :
    MvPolynomial.eval x (blockEquationPoly b) =
      blockParity b x + b.rhs := by
  simp [blockEquationPoly, blockParity]
  ring


set_option maxHeartbeats 2000000 in
theorem fullViolationFailurePoly_eq_blockEquationPoly {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : XorBlock ι) :
    fullViolationFailurePoly b = blockEquationPoly b := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R : MvPolynomial ι F2 :=
    fullViolationFailurePoly b - blockEquationPoly b
  have hdegQ (i : ι) :
      MvPolynomial.degreeOf i (fullViolationFailurePoly b) ≤ 1 := by
    rw [fullViolationFailurePoly]
    calc
      MvPolynomial.degreeOf i
          (∑ row ∈ violationRows b, failurePoly (clauseForRow b row))
          ≤ (violationRows b).sup
              (fun row => MvPolynomial.degreeOf i
                (failurePoly (clauseForRow b row))) :=
            MvPolynomial.degreeOf_sum_le i (violationRows b)
              (fun row => failurePoly (clauseForRow b row))
      _ ≤ 1 := Finset.sup_le fun row hrow =>
        failurePoly_degreeOf_le_one (clauseForRow b row) i
  have hdegP (i : ι) :
      MvPolynomial.degreeOf i (blockEquationPoly b) ≤ 1 := by
    unfold blockEquationPoly
    calc
      MvPolynomial.degreeOf i
          (MvPolynomial.C b.rhs + ∑ j ∈ b.support, MvPolynomial.X j)
          ≤ max (MvPolynomial.degreeOf i (MvPolynomial.C b.rhs))
              (MvPolynomial.degreeOf i (∑ j ∈ b.support, MvPolynomial.X j)) :=
            MvPolynomial.degreeOf_add_le i _ _
      _ ≤ 1 := by
        apply max_le
        · simp
        · calc
            MvPolynomial.degreeOf i (∑ j ∈ b.support, MvPolynomial.X j)
                ≤ b.support.sup (fun j => MvPolynomial.degreeOf i (MvPolynomial.X j)) :=
                  MvPolynomial.degreeOf_sum_le i b.support (fun j => MvPolynomial.X j)
            _ ≤ 1 := Finset.sup_le fun j hj => by
              rw [MvPolynomial.degreeOf_X]
              split_ifs <;> omega
  have hdegR (i : ι) : MvPolynomial.degreeOf i R ≤ 1 := by
    calc
      MvPolynomial.degreeOf i R ≤
          max (MvPolynomial.degreeOf i (fullViolationFailurePoly b))
            (MvPolynomial.degreeOf i (blockEquationPoly b)) := by
          simpa [R] using
            (MvPolynomial.degreeOf_sub_le i
              (fullViolationFailurePoly b) (blockEquationPoly b))
      _ ≤ 1 := max_le (hdegQ i) (hdegP i)
  have hcard : ({0, 1} : Finset F2).card = 2 := by norm_num
  have hzero : R = 0 :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset R (fun _ => {0, 1})
      (by
      intro i
      have hi := hdegR i
      rw [hcard]
      omega)
      (by
        intro x hx
        have hval : ∀ i, x i ∈ ({0, 1} : Finset F2) := hx
        have heval : MvPolynomial.eval x R = 0 := by
          simp [R, eval_fullViolationFailurePoly,
            fullViolationFailureSum_eq_parity_add_rhs,
            eval_blockEquationPoly]
        exact heval)
  apply sub_eq_zero.mp
  exact hzero

set_option maxHeartbeats 2000000 in
theorem eq_one_of_eval_eq_one_of_degreeOf_le_one {ι : Type*}
    [Fintype ι] (p : MvPolynomial ι F2)
    (hdegree : ∀ i, MvPolynomial.degreeOf i p ≤ 1)
    (heval : ∀ x : Assignment ι, MvPolynomial.eval x p = 1) :
    p = 1 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : ({0, 1} : Finset F2).card = 2 := by norm_num
  have hzero : p - 1 = 0 :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (p - 1) (fun _ => {0, 1})
      (by
        intro i
        have hi := hdegree i
        rw [hcard]
        have hc : MvPolynomial.degreeOf i (1 : MvPolynomial ι F2) = 0 := by simp
        have hsub := MvPolynomial.degreeOf_sub_le i p 1
        omega)
      (by
        intro x hx
        simp [MvPolynomial.eval_sub, heval x])
  exact sub_eq_zero.mp hzero


theorem fullViolationFailurePoly_degreeOf_le_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : XorBlock ι) (i : ι) :
    MvPolynomial.degreeOf i (fullViolationFailurePoly b) ≤ 1 := by
  rw [fullViolationFailurePoly]
  calc
    MvPolynomial.degreeOf i
        (∑ row ∈ violationRows b, failurePoly (clauseForRow b row))
        ≤ (violationRows b).sup
            (fun row => MvPolynomial.degreeOf i
              (failurePoly (clauseForRow b row))) :=
          MvPolynomial.degreeOf_sum_le i (violationRows b)
            (fun row => failurePoly (clauseForRow b row))
    _ ≤ 1 := Finset.sup_le fun row hrow =>
      failurePoly_degreeOf_le_one (clauseForRow b row) i




/-- If a single-block selected-clause sum is affine, then its row set is
empty or is the whole violating truth table. -/
theorem selectedBlock_affine_classification {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : XorBlock ι) (rows : Finset (Assignment ι))
    (hsel : rows ⊆ violationRows b) (constant : F2) (coeff : ι → F2)
    (hrep : ∀ x, selectedBlockFailureSum b rows x =
      blockAffine b constant coeff x) :
    rows = ∅ ∨ rows = violationRows b := by
  have hzero : ∀ x, blockParity b x = b.rhs →
      blockAffine b constant coeff x = 0 := by
    intro x hpar
    rw [← hrep x]
    exact selectedBlockFailureSum_zero_on_satisfying b rows hsel x hpar
  obtain hconst | hfull :=
    blockAffine_zero_on_hyperplane b constant coeff hzero
  · left
    ext row
    constructor
    · intro hr
      have hsum1 :
          selectedBlockFailureSum b rows row = 1 :=
        (selectedBlockFailureSum_eq_one_iff b rows
          (fun s hs => by
            have hv : s ∈ violationRows b := hsel hs
            have hv' : rowZeroOutsideSupport b s ∧ blockParity b s ≠ b.rhs := by
              simpa [violationRows] using hv
            exact hv'.1) row).2
          ⟨row, hr, fun _ _ => rfl⟩
      have hsum0 : selectedBlockFailureSum b rows row = 0 := by
        rw [hrep row]
        exact hconst row
      exact False.elim (zero_ne_one (hsum0.symm.trans hsum1))
    · intro hmem
      simp at hmem
  · right
    ext row
    constructor
    · intro hr
      exact hsel hr
    · intro hviol
      have hviol' : rowZeroOutsideSupport b row ∧
          blockParity b row ≠ b.rhs := by
        simpa [violationRows] using hviol
      have hsum1 : selectedBlockFailureSum b rows row = 1 := by
        rw [hrep row, hfull row]
        exact f2_add_one_of_ne hviol'.2
      obtain ⟨s, hs, hmatch⟩ :=
        (selectedBlockFailureSum_eq_one_iff b rows
          (fun s hs => by
            have hv : s ∈ violationRows b := hsel hs
            have hv' : rowZeroOutsideSupport b s ∧ blockParity b s ≠ b.rhs := by
              simpa [violationRows] using hv
            exact hv'.1) row).1 hsum1
      have hsEq : s = row :=
        (canonicalRow_unique b row s
          (by
            have hv : s ∈ violationRows b := hsel hs
            have hv' : rowZeroOutsideSupport b s ∧ blockParity b s ≠ b.rhs := by
              simpa [violationRows] using hv
            exact hv'.1)
          (fun i hi => (hmatch i hi).symm)).trans
          (canonicalRow_unique b row row hviol'.1 (fun _ _ => rfl)).symm
      rw [← hsEq]
      exact hs





/-- Split a source combination across an append, keeping coefficients attached
to occurrences rather than identifying duplicate source polynomials. -/
theorem sourceLinearCombination_append {ι : Type*}
    (p q : List (MvPolynomial ι F2))
    (coeff : Fin ((p ++ q).length) → F2) :
    sourceLinearCombination (p ++ q) coeff =
      sourceLinearCombination p
        (fun j => coeff (appendFinEquiv p q (Fin.castAdd q.length j))) +
      sourceLinearCombination q
        (fun j => coeff (appendFinEquiv p q (Fin.natAdd p.length j))) := by
  classical
  let e := appendFinEquiv p q
  unfold sourceLinearCombination
  calc
    (∑ j : Fin ((p ++ q).length),
        MvPolynomial.C (coeff j) * (p ++ q).get j) =
      ∑ j : Fin (p.length + q.length),
        MvPolynomial.C (coeff (e j)) * (p ++ q).get (e j) :=
      Fintype.sum_equiv e.symm
        (fun j => MvPolynomial.C (coeff j) * (p ++ q).get j)
        (fun j => MvPolynomial.C (coeff (e j)) * (p ++ q).get (e j))
        (by intro j; simp [e])
    _ = (∑ j : Fin p.length,
          MvPolynomial.C (coeff (e (Fin.castAdd q.length j))) *
            p.get j) +
        ∑ j : Fin q.length,
          MvPolynomial.C (coeff (e (Fin.natAdd p.length j))) *
            q.get j := by
      rw [Fin.sum_univ_add]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [List.get_eq_getElem]
        congr 1
        have hval :
            ((e (Fin.castAdd q.length j)).val) = j.val := by
          simp [e, appendFinEquiv, Fin.val_castAdd]
        simp [hval, List.getElem_append_left]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [List.get_eq_getElem]
        congr 1
        have hval :
            ((e (Fin.natAdd p.length j)).val) = p.length + j.val := by
          simp [e, appendFinEquiv, Fin.val_natAdd]
        simp [hval, List.getElem_append_right]
/-- Reindexing source combinations along an equality of occurrence lists. -/
theorem sourceLinearCombination_congr {ι : Type*}
    {p q : List (MvPolynomial ι F2)} (h : p = q)
    (coeff : Fin p.length → F2) :
    sourceLinearCombination p coeff =
      sourceLinearCombination q
        (fun j => coeff (Fin.cast (congrArg List.length h).symm j)) := by
  cases h
  rfl

/-- Split a flattened source combination at its first block occurrence while
transporting the original occurrence-indexed coefficients exactly. -/
theorem sourceLinearCombination_flatMap_cons {α ι : Type*}
    (f : α → List (MvPolynomial ι F2)) (a : α) (tail : List α)
    (coeff : Fin ((a :: tail).flatMap f).length → F2) :
    sourceLinearCombination ((a :: tail).flatMap f) coeff =
      sourceLinearCombination (f a)
        (fun j => coeff (Fin.cast
          (congrArg List.length (List.flatMap_cons (f := f) (x := a) (xs := tail))).symm
          (appendFinEquiv (f a) (tail.flatMap f)
            (Fin.castAdd (tail.flatMap f).length j)))) +
      sourceLinearCombination (tail.flatMap f)
        (fun j => coeff (Fin.cast
          (congrArg List.length (List.flatMap_cons (f := f) (x := a) (xs := tail))).symm
          (appendFinEquiv (f a) (tail.flatMap f)
            (Fin.natAdd (f a).length j)))) := by
  let hflat : (a :: tail).flatMap f = f a ++ tail.flatMap f :=
    List.flatMap_cons
  let hlen := congrArg List.length hflat
  let c' : Fin ((f a ++ tail.flatMap f).length) → F2 :=
    fun j => coeff (Fin.cast hlen.symm j)
  calc
    sourceLinearCombination ((a :: tail).flatMap f) coeff =
        sourceLinearCombination (f a ++ tail.flatMap f) c' :=
      sourceLinearCombination_congr hflat coeff
    _ = sourceLinearCombination (f a)
          (fun j => c' (appendFinEquiv (f a) (tail.flatMap f)
            (Fin.castAdd (tail.flatMap f).length j))) +
        sourceLinearCombination (tail.flatMap f)
          (fun j => c' (appendFinEquiv (f a) (tail.flatMap f)
            (Fin.natAdd (f a).length j))) :=
      sourceLinearCombination_append (f a) (tail.flatMap f) c'

noncomputable def blockSourcePolys {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) (b : κ) :
    List (MvPolynomial ι F2) :=
  (S.selectedRows b).toList.map
    (fun row => failurePoly (clauseForRow (S.blocks b) row))

/-- The actual clause source list is the flatMap of its per-block segments. -/
theorem selectedClauseSourceList_eq_flatMap {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) :
    (selectedClauseList S).map failurePoly =
      Finset.univ.toList.flatMap (blockSourcePolys S) := by
  classical
  unfold selectedClauseList blockSourcePolys
  rw [List.map_flatMap]
  apply congrArg (fun g : κ → List (MvPolynomial ι F2) =>
    Finset.univ.toList.flatMap g)
  funext b
  simp

/-- The clause and Boolean parts of the actual IPS source list are the
occurrence-preserving append decomposition. -/
theorem ipsSourceCombination_split {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ)
    (coeff : Fin (ipsSources (selectedClauseList S)).length → F2) :
    sourceLinearCombination (ipsSources (selectedClauseList S)) coeff =
      sourceLinearCombination ((selectedClauseList S).map failurePoly)
          (fun j => coeff (appendFinEquiv
            ((selectedClauseList S).map failurePoly)
            (Finset.univ.toList.map booleanGenerator)
            (Fin.castAdd (Finset.univ.toList.map booleanGenerator).length j)) ) +
        sourceLinearCombination (Finset.univ.toList.map booleanGenerator)
          (fun j => coeff (appendFinEquiv
            ((selectedClauseList S).map failurePoly)
            (Finset.univ.toList.map booleanGenerator)
            (Fin.natAdd ((selectedClauseList S).map failurePoly).length j))) := by
  unfold ipsSources
  exact sourceLinearCombination_append
    ((selectedClauseList S).map failurePoly)
    (Finset.univ.toList.map booleanGenerator) coeff




/-- Coefficient extraction commutes with a constant-multiplier source
combination. This is a source-polynomial statement, before Boolean evaluation. -/
theorem coeff_sourceLinearCombination {ι : Type*}
    (sources : List (MvPolynomial ι F2))
    (coeff : Fin sources.length → F2) (m : ι →₀ ℕ) :
    MvPolynomial.coeff m (sourceLinearCombination sources coeff) =
      ∑ j : Fin sources.length,
        coeff j * MvPolynomial.coeff m (sources.get j) := by
  rw [sourceLinearCombination, MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_C_mul]

/-- A squarefree source has zero coefficient on every pure square monomial. -/
theorem coeff_failurePoly_single_two_eq_zero {ι : Type*} [DecidableEq ι]
    (c : Clause ι) (i : ι) :
    MvPolynomial.coeff (Finsupp.single i 2) (failurePoly c) = 0 := by
  by_contra h
  have hm : Finsupp.single i 2 ∈ (failurePoly c).support := by
    simpa [Finsupp.mem_support_iff] using h
  have hsquare := failurePoly_squarefree c hm i
  simp at hsquare

/-- Each Boolean generator contributes to exactly its own pure-square
coefficient. -/
theorem coeff_booleanGenerator_single_two {ι : Type*} [DecidableEq ι]
    (i j : ι) :
    MvPolynomial.coeff (Finsupp.single i 2) (booleanGenerator j) =
      if i = j then 1 else 0 := by
  simp [booleanGenerator, sub_eq_add_neg, MvPolynomial.coeff_X_pow,
    MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, eq_comm]
/-- A clause-only source combination has no pure-square coefficients. -/
theorem coeff_clauseSourceCombination_single_two_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] (cs : List (Clause ι))
    (coeff : Fin (cs.map failurePoly).length → F2) (i : ι) :
    MvPolynomial.coeff (Finsupp.single i 2)
      (sourceLinearCombination (cs.map failurePoly) coeff) = 0 := by
  rw [coeff_sourceLinearCombination]
  apply Finset.sum_eq_zero
  intro j hj
  simp [List.get_eq_getElem, coeff_failurePoly_single_two_eq_zero]
/-- Coefficients vanish when the target monomial is not supported by a
source's variables. -/
theorem coeff_failurePoly_zero_of_support_not_subset {ι : Type*}
    [DecidableEq ι] (c : Clause ι) (m : ι →₀ ℕ)
    (hnot : ¬ m.support ⊆ c.support) :
    MvPolynomial.coeff m (failurePoly c) = 0 := by
  by_contra h
  have hm : m ∈ (failurePoly c).support := by
    simpa [Finsupp.mem_support_iff] using h
  have hsub := (MvPolynomial.support_subset_vars_of_mem_support hm).trans
    (failurePoly_vars_subset_support c)
  exact hnot hsub

/-- The same support exclusion persists in any constant source combination. -/
theorem coeff_sourceLinearCombination_zero_of_terms {ι : Type*}
    (sources : List (MvPolynomial ι F2))
    (coeff : Fin sources.length → F2) (m : ι →₀ ℕ)
    (hzero : ∀ j, MvPolynomial.coeff m (sources.get j) = 0) :
    MvPolynomial.coeff m (sourceLinearCombination sources coeff) = 0 := by
  rw [coeff_sourceLinearCombination]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hzero j]
  simp

/-- A block segment has no coefficient on monomials not supported by that
block. -/
theorem coeff_blockSourceCombination_zero_of_support_not_subset
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) (b : κ)
    (coeff : Fin (blockSourcePolys S b).length → F2)
    (m : ι →₀ ℕ)
    (hnot : ¬ m.support ⊆ (S.blocks b).support) :
    MvPolynomial.coeff m (sourceLinearCombination (blockSourcePolys S b) coeff) = 0 := by
  apply coeff_sourceLinearCombination_zero_of_terms
  intro j
  have hbound : j.val < (S.selectedRows b).toList.length := by
    simpa [blockSourcePolys] using j.isLt
  let jv : Fin (S.selectedRows b).toList.length := ⟨j.val, hbound⟩
  let f := fun row => failurePoly (clauseForRow (S.blocks b) row)
  have hget :
      (blockSourcePolys S b).get j =
        failurePoly (clauseForRow (S.blocks b) ((S.selectedRows b).toList.get jv)) := by
    change ((S.selectedRows b).toList.map f).get j =
      f ((S.selectedRows b).toList.get jv)
    have hmap := List.getElem_map f (h := j.isLt)
    change (List.map f (S.selectedRows b).toList)[j.val] =
      f ((S.selectedRows b).toList[jv.val])
    exact hmap.trans (congrArg f (by rfl))
  rw [hget]
  apply coeff_failurePoly_zero_of_support_not_subset
  simpa [clauseForRow] using hnot

/-- A flatMap of block sources has zero high-support coefficient whenever no
listed block contains the monomial support. -/
theorem coeff_flatBlockSources_zero_of_support_not_subset
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ)
    (blocks : List κ)
    (coeff : Fin ((blocks.flatMap (blockSourcePolys S)).length) → F2)
    (m : ι →₀ ℕ)
    (hnot : ∀ b ∈ blocks, ¬ m.support ⊆ (S.blocks b).support) :
    MvPolynomial.coeff m
      (sourceLinearCombination (blocks.flatMap (blockSourcePolys S)) coeff) = 0 := by
  induction blocks with
  | nil =>
      change MvPolynomial.coeff m
        (sourceLinearCombination ([] : List (MvPolynomial ι F2)) coeff) = 0
      have hz : sourceLinearCombination ([] : List (MvPolynomial ι F2)) coeff = 0 := by
        unfold sourceLinearCombination
        apply Finset.sum_eq_zero
        intro j hj
        exact Fin.elim0 j
      simpa using congrArg (MvPolynomial.coeff m) hz
  | cons b tail ih =>
      let flatH := List.flatMap_cons (f := blockSourcePolys S) (x := b) (xs := tail)
      let headCoeff : Fin (blockSourcePolys S b).length → F2 := fun j =>
        coeff (Fin.cast (congrArg List.length flatH).symm
          (appendFinEquiv (blockSourcePolys S b) (tail.flatMap (blockSourcePolys S))
            (Fin.castAdd (tail.flatMap (blockSourcePolys S)).length j)))
      let tailCoeff : Fin (tail.flatMap (blockSourcePolys S)).length → F2 := fun j =>
        coeff (Fin.cast (congrArg List.length flatH).symm
          (appendFinEquiv (blockSourcePolys S b) (tail.flatMap (blockSourcePolys S))
            (Fin.natAdd (blockSourcePolys S b).length j)))
      rw [sourceLinearCombination_flatMap_cons]
      rw [MvPolynomial.coeff_add]
      have hhead := coeff_blockSourceCombination_zero_of_support_not_subset
        S b headCoeff m (hnot b (by simp))
      have htail := ih tailCoeff
        (by intro c hc; exact hnot c (by simp [hc]))
      rw [hhead, htail]
      simp


/-- If a polynomial is squarefree and has no coefficient on monomials whose
support contains two variables, its formal total degree is at most one. -/
theorem totalDegree_le_one_of_squarefree_coeff {ι : Type*}
    [DecidableEq ι] (p : MvPolynomial ι F2)
    (hsquarefree : ∀ m ∈ p.support, ∀ i, m i ≤ 1)
    (hhigh : ∀ m, 2 ≤ m.support.card → MvPolynomial.coeff m p = 0) :
    p.totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hcard : m.support.card ≤ 1 := by
    by_contra h
    have hlarge : 2 ≤ m.support.card := by omega
    have hc := hhigh m hlarge
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  change (∑ i ∈ m.support, m i) ≤ 1
  calc
    (∑ i ∈ m.support, m i) ≤ ∑ i ∈ m.support, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      exact hsquarefree m hm i
    _ = m.support.card := by simp
    _ ≤ 1 := hcard


/-- One occurrence's coefficient vector in the occurrence-preserving
decomposition of a flatMap block-source list. -/
structure BlockSourceSegment {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) where
  index : κ
  coeff : Fin (blockSourcePolys S index).length → F2

/-- The selected local row represented by one source-vector occurrence. -/
noncomputable def blockSegmentRowAt {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) (b : κ)
    (j : Fin (blockSourcePolys S b).length) : Assignment ι :=
  (S.selectedRows b).toList.get
    (Fin.cast (List.length_map
      (fun row => failurePoly (clauseForRow (S.blocks b) row))) j)


theorem blockSegmentRowAt_injective {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) (b : κ) :
    Function.Injective (blockSegmentRowAt S b) := by
  intro j k heq
  have hidx := (Finset.nodup_toList (S.selectedRows b)).injective_get heq
  exact Fin.cast_injective
    (List.length_map (fun row => failurePoly (clauseForRow (S.blocks b) row))) hidx


/-- Rows whose local source multiplier is one; canonical row representatives
make this exactly a subset of local clauses, with no duplicate row count. -/
noncomputable def blockSegmentEffectiveRows {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (b : κ)
    (coeff : Fin (blockSourcePolys S b).length → F2) : Finset (Assignment ι) :=
  (Finset.univ.filter (fun j => coeff j = 1)).image (blockSegmentRowAt S b)


theorem blockSegmentEffectiveRows_subset_selectedRows {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (b : κ)
    (coeff : Fin (blockSourcePolys S b).length → F2) :
    blockSegmentEffectiveRows S b coeff ⊆ S.selectedRows b := by
  intro row hrow
  rcases Finset.mem_image.mp hrow with ⟨j, hj, rfl⟩
  have hj' : blockSegmentRowAt S b j ∈ (S.selectedRows b).toList :=
    List.get_mem (S.selectedRows b).toList
      (Fin.cast (List.length_map
        (fun row => failurePoly (clauseForRow (S.blocks b) row))) j)
  exact Finset.mem_toList.mp hj'


theorem blockSegmentEffectiveRows_subset_violationRows {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (b : κ)
    (coeff : Fin (blockSourcePolys S b).length → F2) :
    blockSegmentEffectiveRows S b coeff ⊆ violationRows (S.blocks b) := by
  intro row hrow
  rcases Finset.mem_image.mp hrow with ⟨j, hj, rfl⟩
  have hj' : blockSegmentRowAt S b j ∈ (S.selectedRows b).toList :=
    List.get_mem (S.selectedRows b).toList
      (Fin.cast (List.length_map
        (fun row => failurePoly (clauseForRow (S.blocks b) row))) j)
  have hj'' : blockSegmentRowAt S b j ∈ S.selectedRows b :=
    Finset.mem_toList.mp hj'
  exact S.selected_legal b hj''


theorem blockSegment_eval_eq_effectiveRows {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (b : κ)
    (coeff : Fin (blockSourcePolys S b).length → F2) (x : Assignment ι) :
    MvPolynomial.eval x (sourceLinearCombination (blockSourcePolys S b) coeff) =
      selectedBlockFailureSum (S.blocks b)
        (blockSegmentEffectiveRows S b coeff) x := by
  classical
  let rows := (S.selectedRows b).toList
  let p := fun j : Fin (blockSourcePolys S b).length =>
    failure (clauseForRow (S.blocks b) (blockSegmentRowAt S b j)) x
  have hget (j : Fin (blockSourcePolys S b).length) :
      (blockSourcePolys S b).get j =
        failurePoly (clauseForRow (S.blocks b) (blockSegmentRowAt S b j)) := by
    let f := fun row => failurePoly (clauseForRow (S.blocks b) row)
    change ((S.selectedRows b).toList.map f).get j =
      f ((S.selectedRows b).toList.get
        (Fin.cast (List.length_map f) j))
    have hbound : j.val < (S.selectedRows b).toList.length := by
      simpa [blockSourcePolys] using j.isLt
    have hmap := List.getElem_map f (h := j.isLt)
    change ((S.selectedRows b).toList.map f)[j.val]'j.isLt =
      f ((S.selectedRows b).toList[j.val]'hbound)
    exact hmap
  have heval :
      MvPolynomial.eval x (sourceLinearCombination (blockSourcePolys S b) coeff) =
        ∑ j : Fin (blockSourcePolys S b).length, coeff j * p j := by
    unfold sourceLinearCombination
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hget]
    simp [p, eval_failurePoly, MvPolynomial.eval_C, MvPolynomial.eval_mul]
  have hfilter :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (blockSourcePolys S b).length =>
          coeff j = 1), p j) =
        ∑ j : Fin (blockSourcePolys S b).length, coeff j * p j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    rcases f2_cases (coeff j) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hinj : Set.InjOn (blockSegmentRowAt S b) ↑
      (Finset.univ.filter (fun j : Fin (blockSourcePolys S b).length =>
        coeff j = 1)) := by
    intro j hj k hk hEq
    exact blockSegmentRowAt_injective S b hEq
  have himage :
      (∑ row ∈ blockSegmentEffectiveRows S b coeff,
        failure (clauseForRow (S.blocks b) row) x) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (blockSourcePolys S b).length =>
          coeff j = 1), p j := by
    unfold blockSegmentEffectiveRows
    exact Finset.sum_image hinj
  rw [heval, ← hfilter, ← himage]
  rfl

/-- The affine classification applies to the effective rows selected by a
segment's F₂ occurrence coefficients. -/
theorem blockSegment_affine_classification {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (b : κ)
    (coeff : Fin (blockSourcePolys S b).length → F2)
    (constant : F2) (linear : ι → F2)
    (hrep : ∀ x : Assignment ι,
      MvPolynomial.eval x
        (sourceLinearCombination (blockSourcePolys S b) coeff) =
        blockAffine (S.blocks b) constant linear x) :
    blockSegmentEffectiveRows S b coeff = ∅ ∨
      blockSegmentEffectiveRows S b coeff = violationRows (S.blocks b) := by
  apply selectedBlock_affine_classification (S.blocks b)
    (blockSegmentEffectiveRows S b coeff)
    (blockSegmentEffectiveRows_subset_violationRows S b coeff)
    constant linear
  intro x
  rw [← blockSegment_eval_eq_effectiveRows S b coeff x]
  exact hrep x




/-- Recursively split a flatMap source coefficient vector into one vector per
block occurrence, retaining distinct occurrences even when source polynomials
are equal. -/
noncomputable def flatBlockSegments {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) :
    (blocks : List κ) →
      (Fin ((blocks.flatMap (blockSourcePolys S)).length) → F2) →
        List (BlockSourceSegment S)
  | [], _ => []
  | b :: tail, coeff =>
      let flatH := List.flatMap_cons
        (f := blockSourcePolys S) (x := b) (xs := tail)
      let headCoeff : Fin (blockSourcePolys S b).length → F2 := fun j =>
        coeff (Fin.cast (congrArg List.length flatH).symm
          (appendFinEquiv (blockSourcePolys S b) (tail.flatMap (blockSourcePolys S))
            (Fin.castAdd (tail.flatMap (blockSourcePolys S)).length j)))
      let tailCoeff : Fin (tail.flatMap (blockSourcePolys S)).length → F2 := fun j =>
        coeff (Fin.cast (congrArg List.length flatH).symm
          (appendFinEquiv (blockSourcePolys S b) (tail.flatMap (blockSourcePolys S))
            (Fin.natAdd (blockSourcePolys S b).length j)))
      ⟨b, headCoeff⟩ :: flatBlockSegments S tail tailCoeff


/-- The flattened source combination is the sum of its occurrence-indexed
per-block combinations. -/
theorem sourceLinearCombination_eq_flatBlockSegments_sum {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (blocks : List κ)
    (coeff : Fin ((blocks.flatMap (blockSourcePolys S)).length) → F2) :
    sourceLinearCombination (blocks.flatMap (blockSourcePolys S)) coeff =
      ((flatBlockSegments S blocks coeff).map fun seg =>
        sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff).sum := by
  revert coeff
  induction blocks with
  | nil =>
      intro coeff
      have hzero : sourceLinearCombination ([] : List (MvPolynomial ι F2)) coeff = 0 := by
        unfold sourceLinearCombination
        apply Finset.sum_eq_zero
        intro j hj
        exact Fin.elim0 j
      change sourceLinearCombination ([] : List (MvPolynomial ι F2)) coeff = 0
      exact hzero
  | cons b tail ih =>
      intro coeff
      let flatH := List.flatMap_cons
        (f := blockSourcePolys S) (x := b) (xs := tail)
      let headCoeff : Fin (blockSourcePolys S b).length → F2 := fun j =>
        coeff (Fin.cast (congrArg List.length flatH).symm
          (appendFinEquiv (blockSourcePolys S b) (tail.flatMap (blockSourcePolys S))
            (Fin.castAdd (tail.flatMap (blockSourcePolys S)).length j)))
      let tailCoeff : Fin (tail.flatMap (blockSourcePolys S)).length → F2 := fun j =>
        coeff (Fin.cast (congrArg List.length flatH).symm
          (appendFinEquiv (blockSourcePolys S b) (tail.flatMap (blockSourcePolys S))
            (Fin.natAdd (blockSourcePolys S b).length j)))
      rw [sourceLinearCombination_flatMap_cons]
      change sourceLinearCombination (blockSourcePolys S b) headCoeff +
          sourceLinearCombination (tail.flatMap (blockSourcePolys S)) tailCoeff =
        ((flatBlockSegments S (b :: tail) coeff).map fun seg =>
          sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff).sum
      simp only [flatBlockSegments, List.map_cons, List.sum_cons]
      rw [ih tailCoeff]


/-- For a high-support monomial, every per-block segment has zero coefficient
whenever the flattened source combination does. Pairwise-one overlap prevents
a second block from contributing to a monomial supported in the head block. -/
theorem coeff_flatBlockSegments_zero_of_total_zero {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (blocks : List κ)
    (hnodup : blocks.Nodup)
    (coeff : Fin ((blocks.flatMap (blockSourcePolys S)).length) → F2)
    (m : ι →₀ ℕ) (hlarge : 2 ≤ m.support.card)
    (hzero : MvPolynomial.coeff m
      (sourceLinearCombination (blocks.flatMap (blockSourcePolys S)) coeff) = 0) :
    ∀ seg ∈ flatBlockSegments S blocks coeff,
      MvPolynomial.coeff m
        (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff) = 0 := by
  revert coeff hnodup hzero
  induction blocks with
  | nil =>
      intro hnodup coeff hzero seg hmem
      simp [flatBlockSegments] at hmem
  | cons b tail ih =>
      intro hnodup coeff hzero
      have hnodup' := List.nodup_cons.mp hnodup
      let flatH := List.flatMap_cons
        (f := blockSourcePolys S) (x := b) (xs := tail)
      let headCoeff : Fin (blockSourcePolys S b).length → F2 := fun j =>
        coeff (Fin.cast (congrArg List.length flatH).symm
          (appendFinEquiv (blockSourcePolys S b) (tail.flatMap (blockSourcePolys S))
            (Fin.castAdd (tail.flatMap (blockSourcePolys S)).length j)))
      let tailCoeff : Fin (tail.flatMap (blockSourcePolys S)).length → F2 := fun j =>
        coeff (Fin.cast (congrArg List.length flatH).symm
          (appendFinEquiv (blockSourcePolys S b) (tail.flatMap (blockSourcePolys S))
            (Fin.natAdd (blockSourcePolys S b).length j)))
      have hsplit := sourceLinearCombination_flatMap_cons
        (blockSourcePolys S) b tail coeff
      have hsum : MvPolynomial.coeff m
          (sourceLinearCombination (blockSourcePolys S b) headCoeff +
            sourceLinearCombination (tail.flatMap (blockSourcePolys S)) tailCoeff) = 0 := by
        rw [← hsplit]
        exact hzero
      rw [MvPolynomial.coeff_add] at hsum
      have htailNo : m.support ⊆ (S.blocks b).support →
          ∀ c ∈ tail, ¬m.support ⊆ (S.blocks c).support := by
        intro hb c hc hsub
        have hcb : b ≠ c := by
          intro heq
          subst c
          exact hnodup'.1 hc
        exact no_shared_high_support (fun d => (S.blocks d).support)
          S.pairwise_supports hcb hb hsub hlarge
      have hheadzero :
          MvPolynomial.coeff m
            (sourceLinearCombination (blockSourcePolys S b) headCoeff) = 0 := by
        by_cases hb : m.support ⊆ (S.blocks b).support
        · have htailzero := coeff_flatBlockSources_zero_of_support_not_subset
            S tail tailCoeff m (htailNo hb)
          rw [htailzero, add_zero] at hsum
          exact hsum
        · exact coeff_blockSourceCombination_zero_of_support_not_subset
            S b headCoeff m hb
      have htailtotal :
          MvPolynomial.coeff m
            (sourceLinearCombination (tail.flatMap (blockSourcePolys S)) tailCoeff) = 0 := by
        rw [hheadzero, zero_add] at hsum
        exact hsum
      intro seg hmem
      simp [flatBlockSegments, headCoeff, tailCoeff, flatH] at hmem
      rcases hmem with hseg | htailmem
      · cases hseg
        exact hheadzero
      · exact ih hnodup'.2 tailCoeff htailtotal seg htailmem


/-- A constant-multiplier combination remains squarefree when every source
polynomial is squarefree. -/
theorem sourceLinearCombination_squarefree {ι : Type*} [DecidableEq ι]
    (sources : List (MvPolynomial ι F2))
    (coeff : Fin sources.length → F2)
    (hsquarefree : ∀ j m, m ∈ (sources.get j).support → ∀ i, m i ≤ 1) :
    ∀ m ∈ (sourceLinearCombination sources coeff).support, ∀ i, m i ≤ 1 := by
  intro m hm i
  have hcoeff : MvPolynomial.coeff m (sourceLinearCombination sources coeff) ≠ 0 :=
    (MvPolynomial.mem_support_iff.mp hm)
  rw [coeff_sourceLinearCombination] at hcoeff
  have hsome : ∃ j : Fin sources.length,
      coeff j * MvPolynomial.coeff m (sources.get j) ≠ 0 := by
    by_contra h
    have hterms : ∀ j : Fin sources.length,
        coeff j * MvPolynomial.coeff m (sources.get j) = 0 := by
      intro j
      by_contra hj
      exact h ⟨j, hj⟩
    have hsum : (∑ j : Fin sources.length,
        coeff j * MvPolynomial.coeff m (sources.get j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact hterms j
    exact hcoeff hsum
  obtain ⟨j, hj⟩ := hsome
  have hsource : MvPolynomial.coeff m (sources.get j) ≠ 0 := by
    intro hzero
    apply hj
    rw [hzero]
    simp
  have hmSource : m ∈ (sources.get j).support :=
    MvPolynomial.mem_support_iff.mpr hsource
  exact hsquarefree j m hmSource i


/-- Every source in a block segment is supported on its block variables. -/
theorem blockSourceCombination_vars_subset {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (b : κ)
    (coeff : Fin (blockSourcePolys S b).length → F2) :
    (sourceLinearCombination (blockSourcePolys S b) coeff).vars ⊆
      (S.blocks b).support := by
  rw [sourceLinearCombination]
  apply Finset.Subset.trans (MvPolynomial.vars_sum_subset _ _)
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨j, hj, hij⟩
  have hterm :=
    MvPolynomial.vars_mul
      (MvPolynomial.C (coeff j)) ((blockSourcePolys S b).get j)
  have hsource :
      ((blockSourcePolys S b).get j).vars ⊆ (S.blocks b).support := by
    have hmem : (blockSourcePolys S b).get j ∈ blockSourcePolys S b :=
      List.get_mem (blockSourcePolys S b) j
    have hmem' :
        (blockSourcePolys S b).get j ∈
          (S.selectedRows b).toList.map
            (fun row => failurePoly (clauseForRow (S.blocks b) row)) := by
      simpa [blockSourcePolys] using hmem
    obtain ⟨row, hrow, hpoly⟩ := List.mem_map.mp hmem'
    rw [← hpoly]
    simpa [clauseForRow] using
      failurePoly_vars_subset_support (clauseForRow (S.blocks b) row)
  have hsub : (MvPolynomial.C (coeff j)).vars ∪
      ((blockSourcePolys S b).get j).vars ⊆ (S.blocks b).support := by
    simp only [MvPolynomial.vars_C, Finset.empty_union]
    exact hsource
  exact hsub (hterm hij)


/-- Every block segment cut from a degree-one identity has formal total
degree at most one: high-degree coefficients cannot cancel between blocks. -/
theorem flatBlockSegments_totalDegree_le_one {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ) (blocks : List κ)
    (hnodup : blocks.Nodup)
    (coeff : Fin ((blocks.flatMap (blockSourcePolys S)).length) → F2)
    (hidentity : sourceLinearCombination
      (blocks.flatMap (blockSourcePolys S)) coeff = 1)
    (seg : BlockSourceSegment S) (hseg : seg ∈ flatBlockSegments S blocks coeff) :
    (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff).totalDegree ≤ 1 := by
  apply totalDegree_le_one_of_squarefree_coeff
  · exact sourceLinearCombination_squarefree (blockSourcePolys S seg.index)
      seg.coeff (by
        intro j m hm i
        have hrow : (blockSourcePolys S seg.index).get j ∈ blockSourcePolys S seg.index :=
          List.get_mem (blockSourcePolys S seg.index) j
        have hrow' :
            (blockSourcePolys S seg.index).get j ∈
              (S.selectedRows seg.index).toList.map
                (fun row => failurePoly (clauseForRow (S.blocks seg.index) row)) := by
          simpa [blockSourcePolys] using hrow
        obtain ⟨row, hrow, hpoly⟩ := List.mem_map.mp hrow'
        have hmrow : m ∈ (failurePoly (clauseForRow (S.blocks seg.index) row)).support := by
          simpa [hpoly] using hm
        exact failurePoly_squarefree (clauseForRow (S.blocks seg.index) row) hmrow i)
  · intro m hlarge
    have hmne : m ≠ 0 := by
      intro hm
      subst m
      simp at hlarge
    have hzero : MvPolynomial.coeff m
        (sourceLinearCombination
          (blocks.flatMap (blockSourcePolys S)) coeff) = 0 := by
      have hcoeff := congrArg (MvPolynomial.coeff m) hidentity
      have hmne' : (0 : ι →₀ ℕ) ≠ m := fun heq => hmne heq.symm
      simp [MvPolynomial.coeff_one, hmne'] at hcoeff
      exact hcoeff
    exact coeff_flatBlockSegments_zero_of_total_zero S blocks hnodup
      coeff m hlarge hzero seg hseg


/-- Coefficients of the Boolean-source part are indexed by their variable
occurrences in the finite universe list. -/
theorem coeff_booleanSourceCombination_single_two {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (coeff : Fin (Finset.univ.toList.map (booleanGenerator (ι := ι))).length → F2)
    (i : ι) :
    MvPolynomial.coeff (Finsupp.single i 2)
      (sourceLinearCombination (Finset.univ.toList.map booleanGenerator) coeff) =
        ∑ j : Fin (Finset.univ.toList.map (booleanGenerator (ι := ι))).length,
          coeff j * if i = (Finset.univ.toList)[j] then 1 else 0 := by
  rw [coeff_sourceLinearCombination]
  apply Finset.sum_congr rfl
  intro j hj
  simp [List.get_eq_getElem, coeff_booleanGenerator_single_two]
/-- The pure-square coefficient of a source list of Boolean generators is
the coefficient attached to the matching variable occurrence. -/
theorem coeff_booleanListCombination_single_two {ι : Type*}
    [DecidableEq ι] (vars : List ι)
    (coeff : Fin (vars.map (booleanGenerator (ι := ι))).length → F2)
    (i : ι) :
    MvPolynomial.coeff (Finsupp.single i 2)
      (sourceLinearCombination (vars.map booleanGenerator) coeff) =
        ∑ j : Fin (vars.map (booleanGenerator (ι := ι))).length,
          coeff j *
            if i = vars.get (Fin.cast (List.length_map booleanGenerator) j)
            then 1 else 0 := by
  rw [coeff_sourceLinearCombination]
  apply Finset.sum_congr rfl
  intro j hj
  have hget :
      (vars.map booleanGenerator).get j =
        booleanGenerator (vars.get (Fin.cast (List.length_map booleanGenerator) j)) := by
    simp [List.get_eq_getElem]
  rw [hget, coeff_booleanGenerator_single_two]

/-- For a duplicate-free variable list, the pure-square coefficients recover
each occurrence coefficient of the Boolean generators. -/
theorem booleanListCoefficients_eq_zero {ι : Type*} [DecidableEq ι]
    (vars : List ι) (hnodup : vars.Nodup)
    (coeff : Fin (vars.map (booleanGenerator (ι := ι))).length → F2)
    (hzero : ∀ i, MvPolynomial.coeff (Finsupp.single i 2)
      (sourceLinearCombination (vars.map booleanGenerator) coeff) = 0) :
    ∀ j, coeff j = 0 := by
  intro j
  let jv : Fin vars.length := Fin.cast (List.length_map booleanGenerator) j
  have hformula :=
    coeff_booleanListCombination_single_two vars coeff (vars.get jv)
  rw [hzero (vars.get jv)] at hformula
  have hsum :
      (∑ k : Fin (vars.map (booleanGenerator (ι := ι))).length,
        coeff k *
          if vars.get jv =
            vars.get (Fin.cast (List.length_map booleanGenerator) k)
          then 1 else 0) = coeff j := by
    rw [Finset.sum_eq_single j]
    · simp [jv]
    · intro k hk hkj
      have hvar :
          vars.get (Fin.cast (List.length_map booleanGenerator) k) ≠
            vars.get jv := by
        intro heq
        have hidx :=
          hnodup.injective_get heq
        apply hkj
        apply Fin.ext
        have hval := congrArg Fin.val hidx
        simpa [jv] using hval
      have hfalse :
          ¬ vars.get jv =
            vars.get (Fin.cast (List.length_map booleanGenerator) k) := by
        intro heq
        exact hvar heq.symm
      rw [if_neg hfalse]
      simp
    · intro hmem
      simp at hmem
  rw [hsum] at hformula
  exact hformula.symm
/-- In a degree-one source identity for the exact source vector, every
Boolean-generator multiplier vanishes: pure-square coefficients isolate
those generators, and every clause source is squarefree. -/
theorem degreeOneCertificate_booleanMultipliers_zero {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ)
    (coeff : Fin (ipsSources (selectedClauseList S)).length → F2)
    (hcert : sourceLinearCombination (ipsSources (selectedClauseList S)) coeff = 1) :
    ∀ j : Fin (Finset.univ.toList.map (booleanGenerator (ι := ι))).length,
      coeff (appendFinEquiv ((selectedClauseList S).map failurePoly)
        (Finset.univ.toList.map booleanGenerator)
        (Fin.natAdd ((selectedClauseList S).map failurePoly).length j)) = 0 := by
  let clauses := (selectedClauseList S).map failurePoly
  let booleans : List (MvPolynomial ι F2) :=
    (Finset.univ.toList : List ι).map (booleanGenerator (ι := ι))
  let bcoeff : Fin booleans.length → F2 := fun j =>
    coeff (appendFinEquiv clauses booleans (Fin.natAdd clauses.length j))
  have hsum : sourceLinearCombination clauses
        (fun j => coeff (appendFinEquiv clauses booleans
          (Fin.castAdd booleans.length j))) +
      sourceLinearCombination booleans bcoeff = 1 := by
    simpa [clauses, booleans, bcoeff] using
      (ipsSourceCombination_split S coeff).symm.trans hcert
  have hboolSquare (i : ι) :
      MvPolynomial.coeff (Finsupp.single i 2)
        (sourceLinearCombination booleans bcoeff) = 0 := by
    have hm : Finsupp.single i 2 ≠ (0 : ι →₀ ℕ) := by
      intro heq
      have := congrArg (fun m : ι →₀ ℕ => m i) heq
      simp at this
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i 2)) hsum
    have hcla := coeff_clauseSourceCombination_single_two_zero
      (selectedClauseList S)
      (fun j => coeff (appendFinEquiv clauses booleans
        (Fin.castAdd booleans.length j))) i
    have hcla' : MvPolynomial.coeff (Finsupp.single i 2)
        (sourceLinearCombination clauses
          (fun j => coeff (appendFinEquiv clauses booleans
            (Fin.castAdd booleans.length j))) ) = 0 := by
      simpa [clauses] using hcla
    have hm' : (0 : ι →₀ ℕ) ≠ Finsupp.single i 2 := hm.symm
    simp [MvPolynomial.coeff_add, hcla', MvPolynomial.coeff_one, hm'] at hcoeff
    exact hcoeff
  have hall := booleanListCoefficients_eq_zero
    (Finset.univ.toList) (Finset.nodup_toList _) bcoeff hboolSquare
  intro j
  simpa [bcoeff, clauses, booleans] using hall j
/-- Removing the now-zero Boolean part leaves an exact identity among
the clause-failure sources. -/
theorem degreeOneCertificate_clausePart_eq_one {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ)
    (coeff : Fin (ipsSources (selectedClauseList S)).length → F2)
    (hcert : sourceLinearCombination (ipsSources (selectedClauseList S)) coeff = 1) :
    sourceLinearCombination ((selectedClauseList S).map failurePoly)
      (fun j => coeff (appendFinEquiv ((selectedClauseList S).map failurePoly)
        (Finset.univ.toList.map booleanGenerator)
        (Fin.castAdd (Finset.univ.toList.map booleanGenerator).length j))) = 1 := by
  let clauses := (selectedClauseList S).map failurePoly
  let booleans : List (MvPolynomial ι F2) :=
    (Finset.univ.toList : List ι).map (booleanGenerator (ι := ι))
  let bcoeff : Fin booleans.length → F2 := fun j =>
    coeff (appendFinEquiv clauses booleans (Fin.natAdd clauses.length j))
  have hsplit : sourceLinearCombination clauses
        (fun j => coeff (appendFinEquiv clauses booleans
          (Fin.castAdd booleans.length j))) +
      sourceLinearCombination booleans bcoeff = 1 := by
    simpa [clauses, booleans, bcoeff] using
      (ipsSourceCombination_split S coeff).symm.trans hcert
  have hbzero := degreeOneCertificate_booleanMultipliers_zero S coeff hcert
  have hcoeffzero : ∀ j : Fin booleans.length, bcoeff j = 0 := by
    intro j
    simpa [bcoeff, clauses, booleans] using hbzero j
  have hbool : sourceLinearCombination booleans bcoeff = 0 := by
    simp [sourceLinearCombination, hcoeffzero]
  simpa [clauses, hbool] using hsplit





/-- The unique affine polynomial with the same constant and coordinate
coefficients as a polynomial of formal total degree at most one. -/
theorem eq_affinePolynomial_of_totalDegree_le_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι F2)
    (hdegree : p.totalDegree ≤ 1) :
    p = MvPolynomial.C (MvPolynomial.coeff 0 p) +
      ∑ i : ι, MvPolynomial.C (MvPolynomial.coeff (Finsupp.single i 1) p) *
        MvPolynomial.X i := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm0 : m = 0
  · subst m
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C, MvPolynomial.coeff_X, Finsupp.single_eq_zero]
  · by_cases hm1 : ∃ i, m = Finsupp.single i 1
    · obtain ⟨i, rfl⟩ := hm1
      simp [MvPolynomial.coeff_add, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, eq_comm]
    · have hlarge : 2 ≤ m.sum (fun _ e => e) := by
        by_contra h
        have hsmall : m.sum (fun _ e => e) ≤ 1 := by omega
        by_cases hsum0 : m.sum (fun _ e => e) = 0
        · have hmzero : m = 0 := by
            by_contra hmzero
            obtain ⟨i, hi⟩ := (Finsupp.support_nonempty_iff).2 hmzero
            have hmi : m i ≠ 0 := (Finsupp.mem_support_iff).1 hi
            have hle : m i ≤ m.sum (fun _ e => e) := by
              change m i ≤ ∑ j ∈ m.support, m j
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            omega
          exact hm0 hmzero
        · have hsum1 : m.sum (fun _ e => e) = 1 := by omega
          obtain ⟨i, hsingle⟩ := (Finsupp.sum_eq_one_iff m).1 hsum1
          exact hm1 ⟨i, hsingle⟩
      have hcoeff : MvPolynomial.coeff m p = 0 := by
        by_contra hc
        have hmem : m ∈ p.support := (MvPolynomial.mem_support_iff).2 hc
        have hle := MvPolynomial.le_totalDegree hmem
        omega
      have hm0' : (0 : ι →₀ ℕ) ≠ m := fun heq => hm0 heq.symm
      have hneSingle : ∀ i, Finsupp.single i 1 ≠ m := by
        intro i heq
        exact hm1 ⟨i, heq.symm⟩
      simp [MvPolynomial.coeff_add, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X, hm0', hneSingle, hcoeff]

/-- Boolean evaluation of a formal total-degree-one polynomial is an affine
function on the Boolean cube, with coefficients read from its formal terms. -/
theorem eval_eq_affine_of_totalDegree_le_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι F2)
    (hdegree : p.totalDegree ≤ 1) (x : Assignment ι) :
    MvPolynomial.eval x p =
      MvPolynomial.coeff 0 p +
        ∑ i : ι, MvPolynomial.coeff (Finsupp.single i 1) p * x i := by
  calc
    MvPolynomial.eval x p =
        MvPolynomial.eval x
          (MvPolynomial.C (MvPolynomial.coeff 0 p) +
            ∑ i : ι,
              MvPolynomial.C (MvPolynomial.coeff (Finsupp.single i 1) p) *
                MvPolynomial.X i) :=
      congrArg (MvPolynomial.eval x)
        (eq_affinePolynomial_of_totalDegree_le_one p hdegree)
    _ = _ := by simp [MvPolynomial.eval_X, MvPolynomial.eval_C]


/-- If a degree-one polynomial uses only block variables, its Boolean
evaluation has the block-affine form used by the local classification. -/
theorem eval_eq_blockAffine_of_totalDegree_le_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : XorBlock ι)
    (p : MvPolynomial ι F2) (hdegree : p.totalDegree ≤ 1)
    (hvars : p.vars ⊆ b.support) (x : Assignment ι) :
    MvPolynomial.eval x p =
      blockAffine b (MvPolynomial.coeff 0 p)
        (fun i => MvPolynomial.coeff (Finsupp.single i 1) p) x := by
  rw [eval_eq_affine_of_totalDegree_le_one p hdegree x, blockAffine]
  have hzero : ∀ i ∉ b.support,
      MvPolynomial.coeff (Finsupp.single i 1) p * x i = 0 := by
    intro i hi
    have hcoef : MvPolynomial.coeff (Finsupp.single i 1) p = 0 := by
      by_contra hc
      have hm : Finsupp.single i 1 ∈ p.support :=
        (MvPolynomial.mem_support_iff).2 hc
      have hsub := MvPolynomial.support_subset_vars_of_mem_support hm
      have hsingle : i ∈ (Finsupp.single i 1).support := by simp
      exact hi (hvars (hsub hsingle))
    simp [hcoef]
  have hsum :
      (∑ i : ι, MvPolynomial.coeff (Finsupp.single i 1) p * x i) =
        ∑ i ∈ b.support, MvPolynomial.coeff (Finsupp.single i 1) p * x i := by
    have h := Finset.sum_subset (Finset.subset_univ b.support)
      (fun i hi hnot => hzero i hnot)
    simpa using h.symm
  rw [hsum]


/-- The standard merged-variable IPS semantics is equivalent to the exact
constant-multiplier source combination used by the coefficient arguments. -/
theorem degreeOneIPS_iff_constantSourceCombination {ι : Type*}
    [Fintype ι] [DecidableEq ι] (sources : List (MvPolynomial ι F2)) :
    HasDegreeOneSourceZeroRefutation sources ↔
      HasConstantSourceCombination sources := by
  classical
  constructor
  · rintro ⟨p, hdegree, hzero, hone⟩
    have hexp := eq_affinePolynomial_of_totalDegree_le_one p hdegree
    let c₀ := MvPolynomial.coeff 0 p
    let c := fun z : ι ⊕ Fin sources.length =>
      MvPolynomial.coeff (Finsupp.single z 1) p
    have hz : (MvPolynomial.C c₀ : MvPolynomial ι F2) +
        ∑ i : ι, MvPolynomial.C (c (Sum.inl i)) * MvPolynomial.X i = 0 := by
      have hzero' := hzero
      rw [hexp] at hzero'
      simpa [ipsVariablesAtZero, c₀, c, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_sum,
        Fintype.sum_sum_type] using hzero'
    have hc₀ : c₀ = 0 := by
      have h := congrArg (MvPolynomial.coeff (0 : ι →₀ ℕ)) hz
      simpa [MvPolynomial.coeff_add, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X] using h
    have hc : ∀ i : ι, c (Sum.inl i) = 0 := by
      intro i
      have h := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) hz
      have hzeroIndex : (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 := by
        intro heq
        have hi := congrArg (fun m : ι →₀ ℕ => m i) heq
        simpa using hi
      have h' :
          (if (0 : ι →₀ ℕ) = Finsupp.single i 1 then c₀ else 0) +
            c (Sum.inl i) = 0 := by
        simpa [MvPolynomial.coeff_add, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
          MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] using h
      simpa [hzeroIndex] using h'
    let coeff : Fin sources.length → F2 := fun j => c (Sum.inr j)
    have hpoly : sourceLinearCombination sources coeff = 1 := by
      have hone' := hone
      rw [hexp] at hone'
      have hzeroX : ∀ i : ι, c (Sum.inl i) = 0 := hc
      simpa [sourceLinearCombination, ipsVariablesAtSources, coeff, c, c₀,
        hc₀, MvPolynomial.eval₂_add, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_sum, Fintype.sum_sum_type,
        hzeroX, MvPolynomial.smul_eq_C_mul] using hone'
    exact ⟨coeff, hpoly⟩
  · rintro ⟨coeff, hcert⟩
    let p : MvPolynomial (ι ⊕ Fin sources.length) F2 :=
      ∑ j : Fin sources.length,
        MvPolynomial.C (coeff j) * MvPolynomial.X (Sum.inr j)
    have hpdegree : p.totalDegree ≤ 1 := by
      dsimp [p]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro j hj
      calc
        (MvPolynomial.C (coeff j) * MvPolynomial.X (Sum.inr j)).totalDegree
            ≤ (MvPolynomial.C (coeff j)).totalDegree +
              (MvPolynomial.X (Sum.inr j)).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
        _ = 1 := by simp
    refine ⟨p, hpdegree, ?_, ?_⟩
    · simp [p, ipsVariablesAtZero, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X]
    · simpa [p, sourceLinearCombination, ipsVariablesAtSources,
        MvPolynomial.eval₂_sum, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        MvPolynomial.smul_eq_C_mul] using hcert


/-- The requested P06-06 equivalence over the exact source list and complete
block equations. -/
def p0606Target {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) : Prop :=
  HasDegreeOneSourceZeroRefutation (ipsSources (selectedClauseList S)) ↔
    completeBlocksInconsistent S


/-- A source-degree-one refutation can only exist when some complete block is
violated at every assignment. -/
theorem degreeOneRefutation_implies_completeBlocksInconsistent {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ)
    (href : HasConstantSourceCombination (ipsSources (selectedClauseList S))) :
    completeBlocksInconsistent S := by
  classical
  obtain ⟨coeff, hcert⟩ := href
  have hclause := degreeOneCertificate_clausePart_eq_one S coeff hcert
  let hsource := selectedClauseSourceList_eq_flatMap S
  let flatCoeff : Fin ((Finset.univ.toList.flatMap (blockSourcePolys S)).length) → F2 :=
    fun j => (fun j =>
      coeff (appendFinEquiv ((selectedClauseList S).map failurePoly)
        (Finset.univ.toList.map booleanGenerator)
        (Fin.castAdd (Finset.univ.toList.map booleanGenerator).length j)))
        (Fin.cast (congrArg List.length hsource).symm j)
  have hflatId : sourceLinearCombination
      (Finset.univ.toList.flatMap (blockSourcePolys S)) flatCoeff = 1 := by
    have hcongr := sourceLinearCombination_congr hsource
      (fun j => coeff (appendFinEquiv ((selectedClauseList S).map failurePoly)
        (Finset.univ.toList.map booleanGenerator)
        (Fin.castAdd (Finset.univ.toList.map booleanGenerator).length j)))
    exact hcongr.symm.trans hclause
  intro x
  by_contra hnot
  push_neg at hnot
  let hsat := hnot
  let blocks : List κ := Finset.univ.toList
  have hnodup : blocks.Nodup := Finset.nodup_toList _
  let segments := flatBlockSegments S blocks flatCoeff
  have hsumPoly := sourceLinearCombination_eq_flatBlockSegments_sum
    S blocks flatCoeff
  have hsegmentZero : ∀ seg ∈ segments,
      MvPolynomial.eval x
        (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff) = 0 := by
    intro seg hseg
    have hdegree := flatBlockSegments_totalDegree_le_one
      S blocks hnodup flatCoeff hflatId seg hseg
    have hvars := blockSourceCombination_vars_subset S seg.index seg.coeff
    have hrep : ∀ y : Assignment ι,
        MvPolynomial.eval y
          (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff) =
          blockAffine (S.blocks seg.index)
            (MvPolynomial.coeff 0
              (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff))
            (fun i => MvPolynomial.coeff (Finsupp.single i 1)
              (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff)) y := by
      intro y
      exact eval_eq_blockAffine_of_totalDegree_le_one (S.blocks seg.index)
        (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff)
        hdegree hvars y
    rcases blockSegment_affine_classification S seg.index seg.coeff
      (MvPolynomial.coeff 0
        (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff))
      (fun i => MvPolynomial.coeff (Finsupp.single i 1)
        (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff))
      hrep with hempty | hfull
    · rw [blockSegment_eval_eq_effectiveRows]
      simp [selectedBlockFailureSum, hempty]
    · have hsel : S.selectedRows seg.index ⊆ violationRows (S.blocks seg.index) :=
        S.selected_legal seg.index
      have heffSel := blockSegmentEffectiveRows_subset_selectedRows
        S seg.index seg.coeff
      have hcompleteRows :
          S.selectedRows seg.index = violationRows (S.blocks seg.index) :=
        Finset.Subset.antisymm hsel (by
          intro row hrow
          have hrowEff : row ∈ blockSegmentEffectiveRows S seg.index seg.coeff := by
            simpa [hfull] using hrow
          exact heffSel hrowEff)
      have hcomplete : isCompleteBlock S seg.index := by
        simpa [isCompleteBlock, IsCompleteSelection] using hcompleteRows
      have hpar := hsat seg.index hcomplete
      rw [blockSegment_eval_eq_effectiveRows]
      exact selectedBlockFailureSum_zero_on_satisfying
        (S.blocks seg.index) (blockSegmentEffectiveRows S seg.index seg.coeff)
        (blockSegmentEffectiveRows_subset_violationRows S seg.index seg.coeff)
        x hpar
  have hsumZero :
      (segments.map fun seg =>
        MvPolynomial.eval x
          (sourceLinearCombination (blockSourcePolys S seg.index) seg.coeff)).sum = 0 := by
    apply List.sum_eq_zero
    intro value hvalue
    rcases List.mem_map.mp hvalue with ⟨seg, hseg, rfl⟩
    exact hsegmentZero seg hseg
  have hone := congrArg (MvPolynomial.eval x) hflatId
  rw [hsumPoly] at hone
  rw [map_list_sum] at hone
  simp only [List.map_map, Function.comp_def] at hone
  rw [hsumZero] at hone
  have hone' : (1 : F2) = 0 := by simpa using hone
  exact one_ne_zero hone'

set_option maxHeartbeats 2000000 in
theorem completeBlocksInconsistent_implies_degreeOneRefutation
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : PartialXorSystem ι κ)
    (hinconsistent : completeBlocksInconsistent S) :
    HasConstantSourceCombination (ipsSources (selectedClauseList S)) := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨weight, hweightZero, hweight⟩ :=
    completeBlocks_dual_linear_combination S hinconsistent
  let P : MvPolynomial ι F2 :=
    ∑ b : κ, MvPolynomial.C (weight b) *
      fullViolationFailurePoly (S.blocks b)
  have hPeval (x : Assignment ι) : MvPolynomial.eval x P = 1 := by
    calc
      MvPolynomial.eval x P =
          ∑ b : κ, weight b *
            MvPolynomial.eval x (fullViolationFailurePoly (S.blocks b)) := by
              simp [P, MvPolynomial.eval_sum, MvPolynomial.eval_C, MvPolynomial.eval_mul]
      _ = ∑ b : κ, weight b *
            (blockParity (S.blocks b) x + (S.blocks b).rhs) := by
              apply Finset.sum_congr rfl
              intro b hb
              rw [eval_fullViolationFailurePoly,
                fullViolationFailureSum_eq_parity_add_rhs]
      _ = 1 := hweight x
  have hPdegree (i : ι) : MvPolynomial.degreeOf i P ≤ 1 := by
    dsimp [P]
    calc
      MvPolynomial.degreeOf i
          (∑ b : κ, MvPolynomial.C (weight b) *
            fullViolationFailurePoly (S.blocks b))
          ≤ Finset.univ.sup
              (fun b => MvPolynomial.degreeOf i
                (MvPolynomial.C (weight b) *
                  fullViolationFailurePoly (S.blocks b))) := by
              simpa using
                (MvPolynomial.degreeOf_sum_le i Finset.univ
                  (fun b => MvPolynomial.C (weight b) *
                    fullViolationFailurePoly (S.blocks b)))
      _ ≤ 1 := Finset.sup_le fun b hb => by
        calc
          MvPolynomial.degreeOf i
              (MvPolynomial.C (weight b) *
                fullViolationFailurePoly (S.blocks b))
              ≤ MvPolynomial.degreeOf i (fullViolationFailurePoly (S.blocks b)) :=
                MvPolynomial.degreeOf_C_mul_le
                  (fullViolationFailurePoly (S.blocks b)) i (weight b)
          _ ≤ 1 := fullViolationFailurePoly_degreeOf_le_one
            (S.blocks b) i
  have hPone : P = 1 :=
    eq_one_of_eval_eq_one_of_degreeOf_le_one P hPdegree hPeval
  let sources := ipsSources (selectedClauseList S)
  let V : Submodule F2 (MvPolynomial ι F2) :=
    Submodule.span F2
      (Set.range fun j : Fin sources.length => sources.get j)
  have hsourceMem (b : κ) (row : Assignment ι)
      (hb : isCompleteBlock S b) (hrow : row ∈ violationRows (S.blocks b)) :
      failurePoly (clauseForRow (S.blocks b) row) ∈ V := by
    have hrows : S.selectedRows b = violationRows (S.blocks b) := by
      simpa [isCompleteBlock, IsCompleteSelection] using hb
    have hselected : row ∈ S.selectedRows b := by
      rw [hrows]
      exact hrow
    have hclause : clauseForRow (S.blocks b) row ∈ selectedClauseList S := by
      unfold selectedClauseList
      apply List.mem_flatMap.mpr
      refine ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), ?_⟩
      apply List.mem_map.mpr
      exact ⟨row, Finset.mem_toList.mpr hselected, rfl⟩
    have hsource : failurePoly (clauseForRow (S.blocks b) row) ∈ sources := by
      change failurePoly (clauseForRow (S.blocks b) row) ∈
        (selectedClauseList S).map failurePoly ++
          Finset.univ.toList.map booleanGenerator
      apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨clauseForRow (S.blocks b) row, hclause, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hsource
    exact Submodule.subset_span ⟨j, by simpa [sources] using hj⟩
  have hblockMem (b : κ) (hb : isCompleteBlock S b) :
      fullViolationFailurePoly (S.blocks b) ∈ V := by
    rw [fullViolationFailurePoly]
    apply Submodule.sum_mem
    intro row hrow
    exact hsourceMem b row hb hrow
  have hPmem : P ∈ V := by
    dsimp [P]
    apply Submodule.sum_mem
    intro b hb
    by_cases hcomplete : isCompleteBlock S b
    · simpa [MvPolynomial.C_mul'] using
        (Submodule.smul_mem V (weight b) (hblockMem b hcomplete))
    · rw [hweightZero b hcomplete]
      simp
  have honeMem : (1 : MvPolynomial ι F2) ∈ V := by
    rw [← hPone]
    exact hPmem
  obtain ⟨coeff, hcoeff⟩ :=
    (Submodule.mem_span_range_iff_exists_fun F2
      (v := fun j : Fin sources.length => sources.get j)
      (x := (1 : MvPolynomial ι F2))).1 honeMem
  refine ⟨coeff, ?_⟩
  simpa [sourceLinearCombination, MvPolynomial.smul_eq_C_mul] using hcoeff


/-- The exact P06-06 equivalence over the declared IPS source list. -/
theorem p0606_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) :
    p0606Target S := by
  constructor
  · intro hcert
    exact degreeOneRefutation_implies_completeBlocksInconsistent S
      ((degreeOneIPS_iff_constantSourceCombination
        (ipsSources (selectedClauseList S))).1 hcert)
  · intro hinc
    exact (degreeOneIPS_iff_constantSourceCombination
      (ipsSources (selectedClauseList S))).2
        (completeBlocksInconsistent_implies_degreeOneRefutation S hinc)


/-- Soundness of the source-zero identity at a common zero of all sources. -/
theorem sourceZero_excludes_common_zero {ι : Type*}
    (sources : List (MvPolynomial ι F2))
    (hcert : HasConstantSourceCombination sources)
    (x : Assignment ι)
    (hzero : ∀ j : Fin sources.length,
      MvPolynomial.eval x (sources.get j) = 0) : False := by
  obtain ⟨coeff, hc⟩ := hcert
  have hEval :
      (∑ j : Fin sources.length, coeff j * MvPolynomial.eval x (sources.get j)) = 1 := by
    simpa [sourceLinearCombination] using congrArg (MvPolynomial.eval x) hc
  have hsum :
      (∑ j : Fin sources.length, coeff j * MvPolynomial.eval x (sources.get j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j]
    simp
  rw [hsum] at hEval
  exact zero_ne_one hEval




#print axioms fullViolationFailureSum_eq_parity_add_rhs
#print axioms blockSegment_affine_classification
#print axioms flatBlockSegments_totalDegree_le_one
#print axioms degreeOneRefutation_implies_completeBlocksInconsistent
#print axioms completeBlocks_dual_linear_combination
#print axioms fullViolationFailurePoly_eq_blockEquationPoly
#print axioms eq_one_of_eval_eq_one_of_degreeOf_le_one
#print axioms completeBlocksInconsistent_implies_degreeOneRefutation
#print axioms p0606_iff
#print axioms degreeOneIPS_iff_constantSourceCombination

end XorPartial

open Definitions.Def_P06PartialXor

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : P06PartialXor ι κ) :
    HasDegreeOneSourceZeroRefutation (ipsSources (selectedClauseList S)) ↔
      completeBlocksInconsistent S :=
  XorPartial.p0606_iff S

#print axioms solution
