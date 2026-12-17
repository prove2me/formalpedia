-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P13.fockRearrangementMean
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T10:40:31.730643+00:00
-- url     : https://prove2.me/submissions/ec5177fa-c4cc-4d70-a69a-e4d56b008a3a

import Definitions.hex_cc.hex_65.Def_QAlgorithms_Papers_Independent_Next46_P13

noncomputable section
open Filter InnerProductSpace
open scoped ENNReal Topology ComplexConjugate
open QAlgorithms.Papers.Independent.Next46.P13
namespace Rearrange
open Module Module.End
open scoped InnerProductSpace
lemma eigenbasis (A : B.FockOperator) (ha : A.toLinearMap.IsSymmetric) (hc : IsCompactOperator A) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ B.Fock) (r : ι → ℂ),
      ∀ i, A (b i) = r i • b i := by
  classical
  let E := fun μ : ℂ => eigenspace A.toLinearMap μ
  have inst (μ : ℂ) : CompleteSpace (E μ) := (A.isClosed_eigenspace μ).completeSpace_coe
  choose s b hb using fun μ : ℂ => exists_hilbertBasis ℂ (E μ)
  let I := Σ μ, s μ
  let v : I → B.Fock := fun i => b i.1 i.2
  have hv : Orthonormal ℂ v := by
    constructor
    · rintro ⟨μ,i⟩
      exact (b μ).orthonormal.norm_eq_one i
    · rintro ⟨μ,i⟩ ⟨ν,j⟩ h
      by_cases he : μ = ν
      · subst ν
        exact (b μ).orthonormal.inner_eq_zero (show i ≠ j from fun h' => h (by rw [h']))
      exact ha.orthogonalFamily_eigenspaces he (b μ i) (b ν j)
  have hd : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hx' := (Submodule.mem_orthogonal' _ x).mp hx
    let L := innerSL ℂ x
    have kle : (⨆ μ, E μ) ≤ LinearMap.ker L.toLinearMap := by
      apply iSup_le
      intro μ y hy
      let z : E μ := ⟨y,hy⟩
      have hs := (L.comp (E μ).subtypeL).hasSum ((b μ).hasSum_repr z)
      change L y = 0
      apply hs.unique
      refine (hasSum_zero (α:=ℂ) (β:=s μ)).congr_fun ?_
      intro i
      rw [map_smul]
      change _ • inner ℂ x (v ⟨μ,i⟩) = 0
      rw [hx' _ (Submodule.subset_span (Set.mem_range_self _)), smul_zero]
    have h : x ∈ (⨆ μ, E μ)ᗮ :=
      (Submodule.mem_orthogonal' _ _).mpr (fun y hy => kle hy)
    have he : (⨆ μ, E μ)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc ha
    rwa [he] at h
  refine ⟨I,HilbertBasis.mkOfOrthogonalEqBot hv hd,fun i => i.1,?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  intro i
  exact mem_eigenspace_iff.mp (b i.1 i.2).property

lemma compact (X : B.FockOperator) (hX : B.IsDensity X) : IsCompactOperator X := by
  obtain ⟨u,v,_,h⟩ := hX.1
  apply isCompactOperator_of_tendsto h
  filter_upwards with s
  change IsCompactOperator (⇑(∑ i ∈ s, rankOne ℂ (u i) (v i) : B.FockOperator))
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    refine IsCompactOperator.add ?_ ih
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (v i))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (u i))

lemma eig (X : B.FockOperator) (hX : B.IsDensity X) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ B.Fock) (r : ι → ℝ),
      (∀ i, 0 ≤ r i) ∧ ∀ i, X (b i) = (r i : ℂ) • b i := by
  have hs : X.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (X x) y = inner ℂ x (X y)
    rw [← ContinuousLinearMap.adjoint_inner_right,hX.2.1]
  obtain ⟨ι,b,r,h⟩ := eigenbasis X hs (compact X hX)
  have he (i : ι) : inner ℂ (b i) (X (b i)) = r i := by
    rw [h,inner_smul_right,inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 i),mul_one]
  refine ⟨ι,b,fun i => (r i).re,fun i => by change 0 ≤ (r i).re; rw [← he]; exact hX.2.2.1 _,fun i => ?_⟩
  have hc : conj (r i) = r i := by
    rw [← he,inner_conj_symm]
    exact hs _ _
  rw [h,← Complex.conj_eq_iff_re.mp hc]

end Rearrange
end

noncomputable section
open Filter InnerProductSpace
open scoped ENNReal Topology ComplexConjugate
open QAlgorithms.Papers.Independent.Next46.P13
namespace Rearrange
lemma unique_matrix (S T : B.FockOperator) (e : ∀ i, S (B.fockKet i) = T (B.fockKet i)) :
    S = T := by
  ext x : 1
  have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  refine (S.hasSum h).unique ?_
  convert T.hasSum h using 1
  funext i
  have he : lp.single 2 i (x i) = (x i) • B.fockKet i := by
    rw [B.fockKet,← lp.single_smul,smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul,e]

lemma eval_series {A : ℕ → B.FockOperator} {T : B.FockOperator} (h : HasSum A T) (x : B.Fock) :
    HasSum (fun i => A i x) (T x) := by
  let L : B.FockOperator →L[ℂ] B.Fock := ContinuousLinearMap.apply ℂ B.Fock x
  have hs := L.hasSum h
  exact hs

lemma realize (w : ℕ → ℝ) (pos : ∀ i, 0 ≤ w i) (hw : HasSum w 1) :
    let K := fun i j => if i = j then (w j : ℂ) else 0
    B.HasFockMatrix (B.operatorOfMatrix K) K ∧ B.IsDensity (B.operatorOfMatrix K) := by
  intro K
  let u (i : ℕ) := (w i : ℂ) • B.fockKet i
  let A (i : ℕ) := rankOne ℂ (u i) (B.fockKet i)
  have nu (i : ℕ) : ‖u i‖ * ‖B.fockKet i‖ = w i := by
    unfold u; rw [norm_smul]; simp [B.fockKet,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2), abs_of_nonneg (pos i)]
  have nu' : Summable (fun i => ‖u i‖ * ‖B.fockKet i‖) := by simp_rw [nu]; exact hw.summable
  have sm : Summable A := by
    apply Summable.of_norm
    simpa only [A,norm_rankOne] using nu'
  let T : B.FockOperator := ∑' i, A i
  have hT : HasSum A T := sm.hasSum
  have ht (x : B.Fock) : HasSum (fun i => A i x) (T x) :=
    eval_series hT x
  have ket (i : ℕ) : T (B.fockKet i) = u i := by
    rw [← (ht (B.fockKet i)).tsum_eq, tsum_eq_single i]
    · simp [A,rankOne_apply,B.fockKet]
    intro j h
    simp [A,rankOne_apply,B.fockKet,lp.inner_single_left,RCLike.inner_apply,lp.single_apply,h]
  have mat : B.HasFockMatrix T K := by
    intro i j
    rw [ket]
    change (w j : ℂ) * (B.fockKet j) i = _
    by_cases h : i = j
    · subst i; simp [K,B.fockKet]
    · simp [K,h,B.fockKet,lp.single_apply]
  have th : (B.operatorOfMatrix K) = T := by
    have H : ∃ S, B.HasFockMatrix S K := ⟨T,mat⟩
    unfold B.operatorOfMatrix
    rw [dif_pos H]
    apply unique_matrix
    intro i
    apply Subtype.ext; funext j
    exact (H.choose_spec j i).trans (mat j i).symm
  rw [th]
  have sum (x y : B.Fock) :
      HasSum (fun i => (w i : ℂ) * (y i) * conj (x i)) (inner ℂ x (T y)) := by
    refine ((innerSL ℂ x).hasSum (ht y)).congr_fun ?_
    intro i
    simp [A,rankOne_apply,u,B.fockKet,lp.inner_single_left,
      lp.inner_single_right,RCLike.inner_apply]; ring
  have diag : HasSum (fun i => T (B.fockKet i) i) 1 := by
    have hw' : HasSum (fun i => (w i : ℂ)) 1 := by simpa using Complex.hasSum_ofReal.mpr hw
    refine hw'.congr_fun ?_
    intro i
    rw [mat i i]; simp [K]
  refine ⟨mat,⟨u,B.fockKet,nu',hT⟩,?_,?_,diag.summable,diag.tsum_eq⟩
  · symm
    apply (ContinuousLinearMap.eq_adjoint_iff T T).mpr
    intro x y
    rw [← inner_conj_symm (𝕜:=ℂ) (T x) y, ← (sum y x).tsum_eq, ← (sum x y).tsum_eq,
      Complex.conj_tsum]
    apply tsum_congr
    intro i
    simp; ring
  intro x
  rw [← (sum x x).tsum_eq, Complex.re_tsum (sum x x).summable]
  apply tsum_nonneg
  intro i
  rw [mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonneg (pos i) (Complex.normSq_nonneg _)

end Rearrange
end

noncomputable section
open Filter InnerProductSpace
open scoped ENNReal Topology ComplexConjugate
open QAlgorithms.Papers.Independent.Next46.P13
namespace Rearrange
variable {ι : Type} (b : HilbertBasis ι ℂ B.Fock) (r : ι → ℝ)
def prob (i : ι) (j : ℕ) := ‖b i j‖ ^ 2
lemma ket_inner (j : ℕ) (x : B.Fock) : inner ℂ (B.fockKet j) x = x j := by
  simp [B.fockKet,lp.inner_single_left,RCLike.inner_apply]
lemma ket_norm (j : ℕ) : ‖B.fockKet j‖ = 1 := by
  simp [B.fockKet,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]
include b in
lemma inf : Infinite ι := by
  classical
  by_contra! h
  let := Fintype.ofFinite ι
  let : Module.Finite ℂ B.Fock := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  have hn : Orthonormal ℂ B.fockKet := by
    refine ⟨ket_norm, fun i j h => ?_⟩
    simp only [ket_inner]
    simp [B.fockKet,lp.single_apply,h]
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) hn.linearIndependent.finite

lemma prob_row (i : ι) : HasSum (prob b i) 1 := by
  unfold prob
  simpa only [prob,ENNReal.toReal_ofNat,Real.rpow_two,b.orthonormal.1 i,one_pow] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b i)

lemma prob_col (j : ℕ) : HasSum (fun i => prob b i j) 1 := by
  have h : HasSum (fun i => ‖inner ℂ (b i) (B.fockKet j)‖^2) 1 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,HilbertBasis.repr_apply_apply,
      LinearIsometryEquiv.norm_map,ket_norm,one_pow] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr (B.fockKet j))
  exact h.congr_fun fun i => by rw [norm_inner_symm,ket_inner]; rfl

def mass (X : B.FockOperator) (j : ℕ) := (X (B.fockKet j) j).re
lemma mass_total (X : B.FockOperator) (h : B.IsDensity X) : HasSum (mass X) 1 :=
  Complex.hasSum_re (h.2.2.2.1.hasSum_iff.mpr h.2.2.2.2)
lemma mass_pos (X : B.FockOperator) (h : B.IsDensity X) (j : ℕ) : 0 ≤ mass X j := by
  simpa only [ket_inner,mass] using h.2.2.1 (B.fockKet j)

lemma diag (X : B.FockOperator) (he : ∀ i, X (b i) = (r i : ℂ) • b i) (j : ℕ) :
    HasSum (fun i => r i * prob b i j) (mass X j) := by
  have h := (innerSL ℂ (B.fockKet j)).hasSum (X.hasSum (b.hasSum_repr (B.fockKet j)))
  change HasSum _ (inner ℂ (B.fockKet j) (X (B.fockKet j))) at h
  rw [ket_inner] at h
  refine (Complex.hasSum_re h).congr_fun ?_
  intro i
  symm
  change (inner ℂ (B.fockKet j) (X (b.repr (B.fockKet j) i • b i))).re = _
  rw [b.repr_apply_apply,map_smul,he,inner_smul_right,inner_smul_right,← inner_conj_symm (𝕜:=ℂ) (b i) (B.fockKet j),ket_inner]
  rw [mul_left_comm,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]; rfl

include b in
lemma total (X : B.FockOperator) (hX : B.IsDensity X) (pos : ∀ i, 0 ≤ r i)
    (he : ∀ i, X (b i) = (r i : ℂ) • b i) : HasSum r 1 := by
  have eq (j : ℕ) : ENNReal.ofReal (mass X j) =
      ∑' i, ENNReal.ofReal (r i) * ENNReal.ofReal (prob b i j) := by
    rw [← (diag b r X he j).tsum_eq,ENNReal.ofReal_tsum_of_nonneg (f:=fun i => r i * prob b i j)
      (fun i => mul_nonneg (pos i) (sq_nonneg _)) (diag b r X he j).summable]
    exact tsum_congr fun i => ENNReal.ofReal_mul (pos i)
  have hs : (∑' i, ENNReal.ofReal (r i)) = 1 := by
    have t := ENNReal.ofReal_tsum_of_nonneg (mass_pos X hX) (mass_total X hX).summable
    rw [(mass_total X hX).tsum_eq,ENNReal.ofReal_one] at t
    simp_rw [eq] at t
    rw [ENNReal.tsum_comm] at t
    rw [t]
    apply tsum_congr
    intro i
    rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg (f:=prob b i) (fun _ => sq_nonneg _)
      (prob_row b i).summable,(prob_row b i).tsum_eq,ENNReal.ofReal_one,mul_one]
  have sm := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hs.le)
  simp_rw [ENNReal.toReal_ofReal (pos _)] at sm
  rw [← ENNReal.ofReal_tsum_of_nonneg pos sm] at hs
  exact sm.hasSum_iff.mpr (by simpa [ENNReal.toReal_ofReal (tsum_nonneg pos)] using congrArg ENNReal.toReal hs)

end Rearrange
end

noncomputable section
open Filter InnerProductSpace
open scoped ENNReal Topology ComplexConjugate
open QAlgorithms.Papers.Independent.Next46.P13
namespace Rearrange
variable {ι : Type} (r : ι → ℝ)
lemma largest [Infinite ι] (pos : ∀ i, 0 ≤ r i) (h : HasSum r 1) (s : Finset ι) :
    ∃ j ∉ s, ∀ i ∉ s, r i ≤ r j := by
  classical
  by_cases ht : ∃ i ∉ s, 0 < r i
  · obtain ⟨i,hi,hp⟩ := ht
    have hf : Set.Finite {a | r i ≤ r a} := by
      simpa [Filter.mem_cofinite,Set.compl_ofPred] using
        (h.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hp))
    let t := hf.toFinset \ s
    have hi' : i ∈ t := by simp [t,hi]
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image t r ⟨i,hi'⟩
    refine ⟨j,(Finset.mem_sdiff.mp hj).2,fun a ha => ?_⟩
    rcases le_total (r a) (r i) with hl|hl
    · exact hl.trans (hm i hi')
    exact hm a (by simp [t,ha,hl])
  · obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset s
    push Not at ht
    exact ⟨j,hj,fun a ha => (ht a ha).trans (pos j)⟩

lemma fan (s : Finset ι) (a : ℝ) (hi : ∀ i ∈ s, a ≤ r i) (ho : ∀ i ∉ s, r i ≤ a)
    (c : ι → ℝ) (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) (hc : HasSum c (s.card : ℝ))
    (y : ℝ) (hy : HasSum (fun i => r i * c i) y) : y ≤ ∑ i ∈ s, r i := by
  classical
  have ht := hy.sub (hc.mul_left a)
  have ub : y - a * (s.card : ℝ) ≤ ∑ i ∈ s, (r i - a) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop s] with t hs
    change ∑ i ∈ t, (r i*c i - a*c i) ≤ _
    rw [← Finset.sum_sdiff hs]
    refine le_trans (b:=0 + ∑ i ∈ s, (r i - a)) (add_le_add (Finset.sum_nonpos ?_) (Finset.sum_le_sum ?_)) (zero_add _).le
    · intro i h
      rw [← sub_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ho i (Finset.mem_sdiff.mp h).2)) (h0 i)
    · intro i h
      rw [← sub_mul]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (hi i h)) (h1 i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm a] at ub
  linarith

end Rearrange
end

noncomputable section
open Filter InnerProductSpace
open scoped ENNReal Topology ComplexConjugate
open QAlgorithms.Papers.Independent.Next46.P13
namespace Rearrange
variable {ι : Type} (b : HilbertBasis ι ℂ B.Fock) (r : ι → ℝ) (X : B.FockOperator)
lemma kill (s : Finset ι) (k : ℕ) (hc : s.card = k+1) (v : Fin k → B.Fock) :
    ∃ x : B.Fock, x ≠ 0 ∧ (∀ i, inner ℂ (v i) x = 0) ∧ ∀ i ∉ s, b.repr x i = 0 := by
  classical
  let L : (s → ℂ) →ₗ[ℂ] B.Fock := ∑ j : s,
    (LinearMap.proj j : (s → ℂ) →ₗ[ℂ] ℂ).smulRight (b j)
  have eval (c : s → ℂ) (i : ι) :
      b.repr (L c) i = if h : i ∈ s then c ⟨i,h⟩ else 0 := by
    rw [b.repr_apply_apply]
    simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,inner_sum,
      inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    split
    next h =>
      rw [Finset.sum_eq_single (⟨i,h⟩ : s)]
      · simp
      · intro j _ hj; simp [show i ≠ (j:ι) from fun e => hj (Subtype.ext e.symm)]
      · simp
    next h =>
      apply Finset.sum_eq_zero
      intro j _
      simp [show i ≠ (j:ι) from fun e => h (e.symm ▸ j.property)]
  let M : (s → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.pi fun i => (innerSL ℂ (v i)).toLinearMap.comp L
  have h : ¬ Function.Injective M := by
    intro hm
    have hd := LinearMap.finrank_le_finrank_of_injective hm
    simp [hc] at hd
  unfold Function.Injective at h
  push Not at h
  obtain ⟨a,c,he,ha⟩ := h
  have hz : M (a-c) = 0 := by rw [map_sub,he,sub_self]
  refine ⟨L (a-c),?_,fun i => congrFun hz i,fun i hi => by rw [eval,dif_neg hi]⟩
  intro eq
  apply ha
  funext i
  have hi := eval (a-c) i
  rw [eq,map_zero,dif_pos i.property] at hi
  exact sub_eq_zero.mp hi.symm

lemma minmax (pos : ∀ i, 0 ≤ r i) (he : ∀ i, X (b i) = (r i : ℂ) • b i)
    (hX : B.IsDensity X) (s : Finset ι) (k : ℕ) (hc : s.card = k) (j : ι) (hj : j ∉ s)
    (hi : ∀ i ∈ s, r j ≤ r i) (ho : ∀ i ∉ s, r i ≤ r j) :
    C.eigenvalue X k = r j := by
  classical
  have coord (x : B.Fock) (i : ι) : ‖b.repr (X x) i‖ = r i * ‖b.repr x i‖ := by
    rw [b.repr_apply_apply,← hX.2.1,ContinuousLinearMap.adjoint_inner_right,he,
      inner_smul_left,norm_mul,RCLike.norm_conj,Complex.norm_of_nonneg (pos i),b.repr_apply_apply]
  let S := {a : ℝ | ∃ u v : Fin k → B.Fock, a = ‖X - ∑ i, rankOne ℂ (u i) (v i)‖}
  let e := Fintype.equivFinOfCardEq (show Fintype.card s = k by simpa)
  let D := ∑ i ∈ s, rankOne ℂ (X (b i)) (b i)
  have mem : ‖X - D‖ ∈ S := by
    refine ⟨fun i => X (b (e.symm i)), fun i => b (e.symm i), ?_⟩
    rw [Equiv.sum_comp e.symm (fun i : s => rankOne ℂ (X (b i)) (b i))]
    change ‖X - D‖ = ‖X - ∑ i ∈ s.attach, rankOne ℂ (X (b i)) (b i)‖
    rw [Finset.sum_attach s (fun i => rankOne ℂ (X (b i)) (b i))]
  change sInf S = r j
  have lo : r j ∈ lowerBounds S := by
    rintro _ ⟨u,v,rfl⟩
    obtain ⟨x,hx,hv,hs⟩ := kill b (insert j s) k (by rw [Finset.card_insert_of_notMem hj,hc]) v
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
    apply le_trans _ ((X - ∑ i, rankOne ℂ (u i) (v i)).le_opNorm x)
    rw [sub_apply,sum_apply]
    simp only [rankOne_apply,hv,zero_smul,Finset.sum_const_zero,sub_zero]
    rw [← b.repr.norm_map x,← b.repr.norm_map (X x),← Real.norm_of_nonneg (pos j),← norm_smul]
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖r j • b.repr x i‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (pos j),coord]
    by_cases h : i ∈ insert j s
    · exact mul_le_mul_of_nonneg_right ((Finset.mem_insert.mp h).elim (fun e => e ▸ le_rfl) (hi i)) (norm_nonneg _)
    · simp [hs i h]
  refine le_antisymm ((csInf_le ⟨r j,lo⟩ mem).trans ?_) (le_csInf ⟨_,mem⟩ lo)
  apply ContinuousLinearMap.opNorm_le_bound _ (pos j)
  intro x
  rw [← b.repr.norm_map x,← b.repr.norm_map ((X-D) x),← Real.norm_of_nonneg (pos j),← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro i
  change _ ≤ ‖r j • b.repr x i‖
  rw [norm_smul,Real.norm_of_nonneg (pos j)]
  have eq : D x = ∑ l ∈ s, (b.repr x l) • X (b l) := by simp [D,sum_apply,rankOne_apply,b.repr_apply_apply]
  rw [sub_apply,eq,map_sub,map_sum,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_sum,Finset.sum_apply]
  have zero (l : ι) (hl : l ≠ i) : b.repr (b.repr x l • X (b l)) i = 0 := by
    rw [b.repr_apply_apply,inner_smul_right,he,inner_smul_right,b.orthonormal.inner_eq_zero hl.symm,mul_zero,mul_zero]
  by_cases h : i ∈ s
  · rw [Finset.sum_eq_single i (fun l _ h => zero l h) (by simp [h])]
    have hc' : b.repr (X x) i = b.repr (b.repr x i • X (b i)) i := by
      rw [b.repr_apply_apply,← hX.2.1,ContinuousLinearMap.adjoint_inner_right,hX.2.1,he,inner_smul_left, b.repr_apply_apply,inner_smul_right,inner_smul_right,inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 i),mul_one,Complex.conj_ofReal,mul_comm,b.repr_apply_apply]
    rw [hc',sub_self,norm_zero]; exact mul_nonneg (pos j) (norm_nonneg _)
  rw [Finset.sum_eq_zero (fun l hl => zero l (by rintro rfl; contradiction)),sub_zero,coord]
  exact mul_le_mul_of_nonneg_right (ho i h) (norm_nonneg _)

end Rearrange
end

noncomputable section
open Filter InnerProductSpace
open scoped ENNReal Topology ComplexConjugate
open QAlgorithms.Papers.Independent.Next46.P13
namespace Rearrange
variable {ι : Type} (b : HilbertBasis ι ℂ B.Fock) (r : ι → ℝ) (X : B.FockOperator)
include b in
lemma topSum (pos : ∀ i, 0 ≤ r i) (he : ∀ i, X (b i) = (r i : ℂ) • b i)
    (hX : B.IsDensity X) (k : ℕ) :
    ∃ s : Finset ι, s.card = k ∧ (∀ i ∈ s, ∀ j ∉ s, r j ≤ r i) ∧
      (∑ i ∈ s, r i) = ∑ j ∈ Finset.range k, C.eigenvalue X j := by
  classical
  have : Infinite ι := inf b
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨s,hc,hi,hs⟩ := ih
    obtain ⟨j,hj,ho⟩ := largest r pos (total b r X hX pos he) s
    refine ⟨insert j s,by rw [Finset.card_insert_of_notMem hj,hc],?_,?_⟩
    · intro i h l hl
      have hls : l ∉ s := fun m => hl (Finset.mem_insert_of_mem m)
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ho l hls
      exact hi i h l hls
    · rw [Finset.sum_insert hj,hs,Finset.sum_range_succ,
        minmax b r X pos he hX s k hc j hj (fun i h => hi i h j hj) ho,add_comm]

lemma major (hX : B.IsDensity X) (k : ℕ) :
    0 ≤ C.eigenvalue X k ∧ (∑ j ∈ Finset.range k, mass X j) ≤
      (∑ j ∈ Finset.range k, C.eigenvalue X j) ∧ (∑ j ∈ Finset.range k, C.eigenvalue X j) ≤ 1 := by
  classical
  obtain ⟨ι,b,r,pos,he⟩ := eig X hX
  have : Infinite ι := inf b
  have t := total b r X hX pos he
  obtain ⟨s,hc,hi,hs⟩ := topSum b r X pos he hX k
  obtain ⟨j,hj,ho⟩ := largest r pos t s
  rw [← hs]
  have hle (i) (h : i ∈ s) := hi i h j hj
  refine ⟨(minmax b r X pos he hX s k hc j hj hle ho).symm ▸ pos j,?_,?_⟩
  · let c := fun i => ∑ a ∈ Finset.range k, prob b i a
    refine fan r s (r j) hle ho c (fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_ _ ?_
    · intro i
      exact ((prob_row b i).summable.sum_le_tsum _ (fun a _ => sq_nonneg _)).trans (prob_row b i).tsum_eq.le
    · simpa [hc,c] using hasSum_sum (s:=Finset.range k) (f:=fun j i => prob b i j)
        (a:=fun _ => (1:ℝ)) (fun a _ => prob_col b a)
    · simpa only [c,Finset.mul_sum] using hasSum_sum (s:=Finset.range k)
        (f:=fun j i => r i * prob b i j) (a:=mass X) (fun a _ => diag b r X he a)
  · exact (t.summable.sum_le_tsum _ (fun i _ => pos i)).trans t.tsum_eq.le

lemma normalized (hX : B.IsDensity X) : HasSum (C.eigenvalue X) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => (major X hX i).1) 1).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (mass_total X hX).tendsto_sum_nat
    tendsto_const_nhds (fun k => (major X hX k).2.1) (fun k => (major X hX k).2.2)

end Rearrange
end

noncomputable section
open Filter InnerProductSpace
open scoped ENNReal Topology ComplexConjugate
open QAlgorithms.Papers.Independent.Next46.P13
namespace Rearrange
lemma tails (w : ℕ → ℝ) (pos : ∀ i, 0 ≤ w i) (h : HasSum w 1) :
    (∑' i : ℕ, (i : ℝ≥0∞) * ENNReal.ofReal (w i)) =
      ∑' k : ℕ, ENNReal.ofReal (1 - ∑ i ∈ Finset.range (k+1), w i) := by
  have eq (i : ℕ) : (i : ℝ≥0∞) * ENNReal.ofReal (w i) =
      ∑' k : ℕ, ENNReal.ofReal (if k < i then w i else 0) := by
    rw [tsum_eq_sum (s:=Finset.range i) (fun k hk => by simp [Finset.mem_range.mpr.mt hk])]
    rw [Finset.sum_congr rfl (g:=fun _ => ENNReal.ofReal (w i)) (fun k hk =>
      by rw [if_pos (Finset.mem_range.mp hk)]),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  simp_rw [eq]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro k
  have hl : HasSum (fun i => if i < k+1 then w i else 0) (∑ i ∈ Finset.range (k+1), w i) := by
    have hx : HasSum (fun i => if i < k+1 then w i else 0)
        (∑ i ∈ Finset.range (k+1), if i < k+1 then w i else 0) :=
      hasSum_sum_of_ne_finset_zero fun i hi => if_neg (Finset.mem_range.mpr.mt hi)
    rwa [Finset.sum_congr rfl (g:=w) (fun i hi => if_pos (Finset.mem_range.mp hi))] at hx
  have ht : HasSum (fun i => if k < i then w i else 0) (1 - ∑ i ∈ Finset.range (k+1), w i) := by
    refine (h.sub hl).congr_fun fun i => ?_
    by_cases hi : k < i
    · simp [hi,show ¬ i < k+1 by omega]
    · simp [hi,show i < k+1 by omega]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f:=fun i => if k < i then w i else 0)
    (fun i => by split; exact pos i; exact le_rfl) ht.summable,ht.tsum_eq]

end Rearrange
end

open QAlgorithms.Papers.Independent.Next46.P13
open Rearrange
theorem solution (X : B.FockOperator) (hX : B.IsDensity X) :
    B.HasFockMatrix (passive X) (fun m n => if m = n then (C.eigenvalue X n : ℂ) else 0) ∧
      B.IsDensity (passive X) ∧ photonMeanExtended (passive X) ≤ photonMeanExtended X := by
  have pos (i : ℕ) := (major X hX i).1
  have hm := normalized X hX
  obtain ⟨mat,hd⟩ := realize (C.eigenvalue X) pos hm
  refine ⟨mat,hd,?_⟩
  have eq (i : ℕ) : mass (passive X) i = C.eigenvalue X i := by
    change (B.operatorOfMatrix _ (B.fockKet i) i).re = _
    rw [mat i i]; simp
  rw [show photonMeanExtended (passive X) = _ from tails (mass (passive X))
    (mass_pos _ hd) (mass_total _ hd),
    show photonMeanExtended X = _ from tails (mass X) (mass_pos _ hX) (mass_total _ hX)]
  apply ENNReal.tsum_le_tsum
  intro k
  simp_rw [eq]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (major X hX (k+1)).2.1 _)
