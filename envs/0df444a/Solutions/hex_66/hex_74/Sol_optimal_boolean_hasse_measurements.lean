-- Prove2me | solution 1 for optimal_boolean_hasse_measurements
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:24:26.660375+00:00
-- url     : https://prove2.me/submissions/43b06f07-022d-4f6c-91b7-6542d0cfdbc1

import Definitions.hex_1d.hex_13.Def_B66P0615
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring
open BooleanHasse Polynomial
private noncomputable def newton (K : Type) [Field K] (d : ℕ) : K[X] := X^((d+1)/2)*(X-C 1)^(d/2)
private noncomputable def shiftPoly (K : Type) [Field K] (a : ℕ) : K[X] := X+C ((a%2:ℕ):K)
private theorem degreeBound {K : Type} [Field K] (d : ℕ) : (newton K d).natDegree≤d := by
  have hc : (newton K d).natDegree≤(d+1)/2+d/2 := by
    unfold newton; apply natDegree_mul_le_of_le
    · exact (natDegree_X_pow _).le
    · exact (natDegree_pow_le ..).trans (by rw [natDegree_X_sub_C]; simp)
  omega
private theorem outOfDegree {K : Type} [Field K] {d j : ℕ} (lt : d<j) : (newton K d).coeff j=0 :=
  coeff_eq_zero_of_natDegree_lt ((degreeBound d).trans_lt lt)
private theorem atomNewton {K : Type} [Field K] (a d : ℕ) :
    ∑ j : Fin (d+1), (newton K d).coeff j.val*atom K a j.val = ((newton K d).comp (shiftPoly K a)).coeff (a/2) := by
  classical
  let p := newton K d; let y := shiftPoly K a
  have eq : p = ∑ j : Fin (d+1), C (p.coeff j.val)*X^j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j)*X^j)]; conv_lhs => rw [←p.sum_C_mul_X_pow_eq]
    unfold Polynomial.sum
    apply Finset.sum_subset
    · intro j hj; exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp j hj).trans (degreeBound (K:=K) d)))
    · intro j hj hs; simp [notMem_support_iff.mp hs]
  have E := congrArg (fun v : K[X] => (v.comp y).coeff (a/2)) eq
  simpa [p,y,atom,shiftPoly,sum_comp,C_mul_comp,X_pow_comp,coeff_sum,coeff_C_mul] using E.symm
private theorem zeroOrDiag {K : Type} [Field K] (a d : ℕ) :
    (a<d → ((newton K d).comp (shiftPoly K a)).coeff (a/2)=0) ∧
    (a=d → ((newton K d).comp (shiftPoly K a)).coeff (a/2)≠0) := by
  have alt : a%2=0 ∨ a%2=1 := by omega
  rcases alt with h|h
  · have eq : shiftPoly K a=X := by simp [shiftPoly,h]
    simp only [eq,comp_X,newton,coeff_X_pow_mul']
    constructor
    · intro lt; rw [if_neg (by omega)]
    · rintro rfl; have E : (a+1)/2=a/2 := by omega
      simp [E,coeff_zero_eq_eval_zero,eval_pow,eval_sub]
  · have eq : shiftPoly K a=X+1 := by simp [shiftPoly,h]
    have P : ((newton K d).comp (shiftPoly K a))=X^(d/2)*(X+1)^((d+1)/2) := by
      rw [eq,newton,mul_comp,X_pow_comp,pow_comp,sub_comp,X_comp,C_comp,C_1,add_sub_cancel_right,mul_comm]
    rw [P,coeff_X_pow_mul']; constructor
    · intro lt; rw [if_neg (by omega)]
    · rintro rfl; simp [coeff_zero_eq_eval_zero,eval_pow]
private noncomputable def column {ι K : Type} [Fintype ι] [Field K] {A : Finset (ι → ℕ)} (γ : A) (δ : A) : K :=
  ∏ i,(newton K (γ.1 i)).coeff (δ.1 i)
private theorem productMeasure {ι K : Type} [Fintype ι] [Field K] {A : Finset (ι → ℕ)} (lowered : lower A) (a γ : A) :
    measure A a (column γ) = ∏ i, ((newton K (γ.1 i)).comp (shiftPoly K (a.1 i))).coeff (a.1 i/2) := by
  classical
  let ins : (∀ i, Fin (γ.1 i+1)) → A := fun x => ⟨fun i => (x i).val,lowered _ γ.2 _ (fun i => Nat.le_of_lt_succ (x i).isLt)⟩
  have inj : Function.Injective ins := by intro x y h; funext i; exact Fin.ext (congrFun (congrArg Subtype.val h) i)
  let B := Finset.univ.image ins
  simp_rw [←atomNewton,Fintype.prod_sum]
  let P := fun δ : A => ∏ i,(newton K (γ.1 i)).coeff (δ.1 i)*atom K (a.1 i) (δ.1 i)
  calc
    measure A a (column γ) = ∑ δ : A,P δ := by
      change (∑ δ : A,(∏ i,(newton K (γ.1 i)).coeff (δ.1 i))*(∏ i,atom K (a.1 i) (δ.1 i)))=∑ δ : A,P δ
      simp only [P,Finset.prod_mul_distrib]
    _ = ∑ δ∈B,P δ := ?_
    _ = ∑ z : (∀ i, Fin (γ.1 i+1)), ∏ i,(newton K (γ.1 i)).coeff (z i).val*atom K (a.1 i) (z i).val :=
      Finset.sum_image (f:=P) (fun x _ y _ e => inj e)
  symm; apply Finset.sum_subset (Finset.subset_univ B); intro δ _ off
  have bad : ∃ i,γ.1 i<δ.1 i := by
    by_contra! pass; apply off
    exact Finset.mem_image.mpr ⟨fun i => ⟨δ.1 i,Nat.lt_succ_of_le (pass i)⟩,Finset.mem_univ _,Subtype.ext rfl⟩
  obtain ⟨i,lt⟩ := bad
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [outOfDegree lt,zero_mul])
private noncomputable def readAll {ι K : Type} [Fintype ι] [Field K] (A : Finset (ι → ℕ)) : (A → K) →ₗ[K] (A → K) := LinearMap.pi (measure A)
private noncomputable def changeBasis {ι K : Type} [Fintype ι] [Field K] (A : Finset (ι → ℕ)) : (A → K) →ₗ[K] (A → K) where
  toFun c δ := ∑ γ : A,c γ*column γ δ
  map_add' f g := by ext δ; simp [add_mul,Finset.sum_add_distrib]
  map_smul' t f := by ext δ; simp [Finset.mul_sum,mul_assoc]
private theorem upper {ι K : Type} [Fintype ι] [Field K] (A : Finset (ι → ℕ)) (lowered : lower A) :
    Function.Injective (readAll (K:=K) A) ∧ Function.Surjective (readAll (K:=K) A) := by
  classical
  let L := (readAll (K:=K) A).comp (changeBasis A)
  have core : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp; apply (LinearMap.ker_eq_bot').mpr
    intro c h; by_contra nonzero
    let S := Finset.univ.filter (fun γ : A => c γ≠0)
    have sn : S.Nonempty := by
      obtain ⟨a,ha⟩ : ∃ a,c a≠0 := by by_contra! g; exact nonzero (funext g)
      exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    let score := fun γ : A => ∑ i,γ.1 i
    obtain ⟨a,ha,least⟩ := Finset.exists_min_image S score sn
    have ca : c a≠0 := (Finset.mem_filter.mp ha).2
    have h0 := congrFun h a
    have cb : changeBasis A c=∑ γ : A,c γ • column γ := by ext δ; simp [changeBasis,Finset.sum_apply]
    change measure A a (changeBasis A c)=0 at h0
    rw [cb,map_sum] at h0
    simp only [map_smul,smul_eq_mul] at h0
    rw [Finset.sum_eq_single a] at h0
    · apply (mul_ne_zero ca ?_) h0
      rw [productMeasure lowered]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => (zeroOrDiag (a.1 i) (a.1 i)).2 rfl)
    · intro γ _ ne; by_cases cz : c γ=0
      · simp [cz]
      have g : ∃ i,a.1 i<γ.1 i := by
        by_contra! ord
        have le := least γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cz⟩)
        obtain ⟨i,hi⟩ : ∃ i,γ.1 i≠a.1 i := by by_contra! e; exact ne (Subtype.ext (funext e))
        have lt : score γ < score a := Finset.sum_lt_sum (fun i _ => ord i) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (ord i) hi⟩
        omega
      obtain ⟨i,lt⟩ := g
      rw [productMeasure lowered,Finset.prod_eq_zero (Finset.mem_univ i) ((zeroOrDiag _ _).1 lt),mul_zero]
    · simp
  have sur : Function.Surjective L := LinearMap.injective_iff_surjective.mp core
  have hsur : Function.Surjective (readAll (K:=K) A) := fun x => by obtain ⟨c,hc⟩ := sur x; exact ⟨changeBasis A c,hc⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hsur,hsur⟩
private def zeroPath {K V : Type} [Field K] [AddCommGroup V] [Module K V] {q : ℕ} : Query K V q → V →ₗ[K] (Fin q → K)
  | .done _ => 0
  | .ask f k => LinearMap.pi (Fin.cons f (fun i => LinearMap.proj i ∘ₗ zeroPath (k 0)))
private theorem sameRun {K V : Type} [Field K] [AddCommGroup V] [Module K V] {q : ℕ} (T : Query K V q) (v : V)
    (h : zeroPath T v=0) : T.run v=T.run 0 := by
  induction T with
  | done => rfl
  | ask f k ih =>
    have fst : f v=0 := by simpa [zeroPath] using congrFun h 0
    have tail : zeroPath (k 0) v=0 := by ext i; simpa [zeroPath] using congrFun h i.succ
    simpa [Query.run,fst] using ih 0 tail
theorem solution {ι K : Type} [Fintype ι] [Field K] (A : Finset (ι → ℕ)) (H : BooleanHasse.lower A) :
    Function.Bijective (fun c : A → K => (fun a : A => BooleanHasse.measure A a c)) ∧
    (∀ q<A.card, ∀ T : BooleanHasse.Query K (A → K) q, ∃ c≠0, T.run c=T.run 0) := by
  classical
  refine ⟨upper A H,?_⟩
  intro q lt T
  have no : ¬Function.Injective (zeroPath T) := by
    intro injective; have le := LinearMap.finrank_le_finrank_of_injective injective; simp at le; omega
  have ker : ∃ c, c≠0 ∧ zeroPath T c=0 := by
    by_contra! zero; apply no; apply (LinearMap.ker_eq_bot).mp
    exact (LinearMap.ker_eq_bot').mpr fun c eq => by by_contra ne; exact zero c ne eq
  obtain ⟨c,ne,hc⟩ := ker
  exact ⟨c,ne,sameRun T c hc⟩
