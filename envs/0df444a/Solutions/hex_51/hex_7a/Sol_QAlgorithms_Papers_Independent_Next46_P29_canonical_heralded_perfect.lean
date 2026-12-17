-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P29.canonical_heralded_perfect
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T12:40:05.463504+00:00
-- url     : https://prove2.me/submissions/f40ee70e-2070-48e3-8bb3-34e017692f51

import Definitions.hex_b9.hex_53.Def_QAlgorithms_Papers_Independent_Next46_P29
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace TokenProof
open QAlgorithms.Papers.Independent.Information100.P56 (IsIrreducible)
open QAlgorithms.Papers.Independent.Information100.P63 (mixed)
variable {G : Type*} [Group G] [TopologicalSpace G] {d e : ℕ}
lemma scalar (U : BasedUnitaryRep G d) (hi : IsIrreducible (asProjectiveRep U))
    (A : Matrix (Fin d) (Fin d) ℂ) (ha : ∀ g, repMatrix U g * A = A * repMatrix U g) :
    ∃ z : ℂ, A = z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have : Nonempty (Fin d) := ⟨⟨0,hi.1⟩⟩
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  have hv := hi.2 (Module.End.eigenspace (Matrix.toLin' A) z) (by
    intro g v h
    rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply] at h ⊢
    change A *ᵥ (repMatrix U g *ᵥ v) = z • (repMatrix U g *ᵥ v)
    rw [Matrix.mulVec_mulVec,← ha,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul])
  refine ⟨z,Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  have ht : v ∈ Module.End.eigenspace (Matrix.toLin' A) z := by
    rw [hv.resolve_left hz]; trivial
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp ht

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
def avg (U : BasedUnitaryRep G d) (V : BasedUnitaryRep G e)
    (A : Matrix (Fin d) (Fin e) ℂ) := ∫ g, repMatrix U g * A * (repMatrix V g)ᴴ ∂mu

lemma intg (U : BasedUnitaryRep G d) (V : BasedUnitaryRep G e)
    (A : Matrix (Fin d) (Fin e) ℂ) :
    Integrable (fun g => repMatrix U g * A * (repMatrix V g)ᴴ) mu := by
  exact ((U.continuous_matrix.matrix_mul continuous_const).matrix_mul
    V.continuous_matrix.matrix_conjTranspose).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mult (U : BasedUnitaryRep G d) (g h : G) :
    repMatrix U (g*h) = repMatrix U g * repMatrix U h := by
  unfold repMatrix; rw [map_mul]; rfl
lemma intertwine (U : BasedUnitaryRep G d) (V : BasedUnitaryRep G e)
    (A : Matrix (Fin d) (Fin e) ℂ) (g : G) :
    repMatrix U g * avg mu U V A = avg mu U V A * repMatrix V g := by
  let L : Matrix (Fin d) (Fin e) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin e) ℂ :=
    { toFun := fun Y => repMatrix U g * Y * (repMatrix V g)ᴴ
      map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  have eq : repMatrix U g * avg mu U V A * (repMatrix V g)ᴴ = avg mu U V A := by
    change L.toContinuousLinearMap (avg mu U V A) = _
    unfold avg
    rw [← L.toContinuousLinearMap.integral_comp_comm (intg mu U V A)]
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ:=mu) (fun h => repMatrix U h * A * (repMatrix V h)ᴴ) g)
    apply integral_congr_ae
    filter_upwards with h
    change repMatrix U g * (repMatrix U h * A * (repMatrix V h)ᴴ) * (repMatrix V g)ᴴ = _
    simp only [mult,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have ht := congrArg (fun Y => Y * repMatrix V g) eq
  simpa only [Matrix.mul_assoc,show (repMatrix V g)ᴴ * repMatrix V g = 1 from (V.hom g).property.1,
    Matrix.mul_one] using ht
lemma diag (U : BasedUnitaryRep G d) (hi : IsIrreducible (asProjectiveRep U))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    avg mu U U A = (A.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨z,hz⟩ := scalar U hi _ (intertwine mu U U A)
  have h : (avg mu U U A).trace = A.trace := by
    let L := (Matrix.traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap
    change L (avg mu U U A) = _
    unfold avg
    rw [← L.integral_comp_comm (intg mu U U A)]
    have eq (g : G) : L (repMatrix U g * A * (repMatrix U g)ᴴ) = A.trace := by
      change Matrix.trace (repMatrix U g * A * (repMatrix U g)ᴴ) = A.trace
      rw [Matrix.trace_mul_cycle,show (repMatrix U g)ᴴ * repMatrix U g = 1 from (U.hom g).property.1,Matrix.one_mul]
    simp_rw [eq]
    simp
  rw [hz,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul] at h
  rw [hz,← (eq_div_iff (show (d:ℂ) ≠ 0 by exact_mod_cast hi.1.ne')).mpr h]

lemma entry {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {f : G → Matrix ι κ ℂ}
    (hf : Integrable f mu) (i : ι) (j : κ) :
    (∫ g, f g ∂mu) i j = ∫ g, f g i j ∂mu :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm hf).symm
lemma coeff (U : BasedUnitaryRep G d) (V : BasedUnitaryRep G e)
    (i j : Fin d) (k l : Fin e) :
    (∫ g, repMatrix U g i j * conj (repMatrix V g k l) ∂mu) =
    avg mu U V (Matrix.single j l 1) i k := by
  rw [avg,entry mu (intg mu U V _)]
  apply integral_congr_ae
  filter_upwards with g
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

lemma row (C : CanonicalToken G) (q : Fin C.count) (i j : Fin (C.dim q)) (g : G) :
    tokenOrbit C g ⟨q,i,j⟩ =
      (Real.sqrt ((C.dim q : ℝ) / tokenDimension C) : ℂ) * repMatrix (C.rep q) g i j := by
  classical
  change ((tokenLeft C g) *ᵥ (canonicalKet C)) ⟨q,i,j⟩ = _
  rw [tokenLeft,Matrix.sum_mulVec,Finset.sum_apply,Finset.sum_eq_single q]
  · rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type]
    simp [canonicalKet,mul_comm]
  · intro b _ hb
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Ne.symm hb]
  · simp

lemma token (C : CanonicalToken G) (a b : TokenIndex C) :
    (∫ g, tokenOrbit C g a * conj (tokenOrbit C g b) ∂mu) =
    ((tokenDimension C : ℂ)⁻¹ • (1 : Matrix (TokenIndex C) (TokenIndex C) ℂ)) a b := by
  classical
  obtain ⟨q,i,j⟩ := a
  obtain ⟨p,k,l⟩ := b
  let w (u : Fin C.count) : ℂ := Real.sqrt ((C.dim u : ℝ) / tokenDimension C)
  have eq (g : G) : tokenOrbit C g ⟨q,i,j⟩ * conj (tokenOrbit C g ⟨p,k,l⟩) =
      (w q*w p) * (repMatrix (C.rep q) g i j * conj (repMatrix (C.rep p) g k l)) := by
    rw [row,row,map_mul,Complex.conj_ofReal]
    unfold w; ring
  simp_rw [eq]
  rw [integral_const_mul,coeff]
  by_cases h : q = p
  · subst p
    rw [diag mu _ (C.irreducible q)]
    have tr : (Matrix.single j l (1 : ℂ)).trace = if j = l then 1 else 0 := by
      simp [Matrix.trace,Matrix.diag,Matrix.single_apply,ite_and,eq_comm]
    have hw : w q * w q = (C.dim q : ℂ) / tokenDimension C := by
      unfold w
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    rw [hw,tr]
    have hd : (C.dim q : ℂ) ≠ 0 := by exact_mod_cast (C.dim_pos q).ne'
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [Matrix.one_apply,hi,hj,hd] <;> field_simp
  · rw [C.inequivalent q p h _ (intertwine mu _ _ _)]
    simp [Matrix.one_apply,h]
lemma mixed_block (C : CanonicalToken G) (U : BasedUnitaryRep G d) (g : G)
    (a b : TokenIndex C × Fin d) :
    (orbitKraus C U g * (mixed (O:=Fin d) : Matrix (Fin d) (Fin d) ℂ) * (orbitKraus C U g)ᴴ) a b =
      (tokenOrbit C g a.1 * conj (tokenOrbit C g b.1)) * (mixed (O:=Fin d) : Matrix (Fin d) (Fin d) ℂ) a.2 b.2 := by
  have he : repMatrix U g * (repMatrix U g)ᴴ = 1 := (U.hom g).property.2
  have hx := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M a.2 b.2) he
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at hx
  rw [mixed,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_apply,
    Matrix.mul_apply,Matrix.smul_apply,← hx]
  simp only [orbitKraus,Matrix.conjTranspose_apply,star_mul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [starRingEnd_apply]
  ring

lemma cont (C : CanonicalToken G) (U : BasedUnitaryRep G d) :
    Continuous (orbitKraus C U) := by
  apply continuous_matrix
  rintro ⟨⟨q,i,j⟩,x⟩ y
  simp only [orbitKraus,row]
  have h (k : ℕ) (V : BasedUnitaryRep G k) (s t : Fin k) :
      Continuous fun g => repMatrix V g s t :=
    ((Matrix.entryLinearMap ℂ ℂ s t).continuous_of_finiteDimensional).comp V.continuous_matrix
  exact (continuous_const.mul (h _ _ _ _)).mul (h _ _ _ _)
end TokenProof
namespace TokenProof
open QAlgorithms.Papers.Independent.Information100.P56 (IsIrreducible)
open QAlgorithms.Papers.Independent.Information100.P63 (mixed)
variable {G : Type*} [Group G] [TopologicalSpace G] {s : ℕ}
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
variable (C : CanonicalToken G) (U : BasedUnitaryRep G s)
def Z (t : G) := (tokenLeft C t).kronecker (repMatrix U t)
lemma left_orbit (t g : G) (a : TokenIndex C) :
    ((tokenLeft C t) *ᵥ tokenOrbit C g) a = tokenOrbit C (t*g) a := by
  classical
  obtain ⟨q,i,j⟩ := a
  rw [tokenLeft,Matrix.sum_mulVec,Finset.sum_apply,Finset.sum_eq_single q]
  · rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type]
    simp only [row,mult,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  · intro b _ hb
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Ne.symm hb]
  · simp
lemma shift (t g : G) :
    Z C U t * orbitKraus C U g = orbitKraus C U (t*g) := by
  ext ⟨a,i⟩ j
  simp only [Z,orbitKraus,Matrix.mul_apply,Matrix.kronecker, Matrix.kroneckerMap_apply,Fintype.sum_prod_type]
  rw [← left_orbit,mult,Matrix.mul_apply,Matrix.mulVec,dotProduct,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring
def overlap (t g : G) := ∑ a, conj (tokenOrbit C g a) * tokenOrbit C (t*g) a
lemma overlap_eq (t g : G) : overlap C t g =
    ∑ q, (Real.sqrt ((C.dim q : ℝ) / tokenDimension C) : ℂ)^2 * (repMatrix (C.rep q) t).trace := by
  unfold overlap
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  let V := C.rep q
  have e : repMatrix V g * (repMatrix V g)ᴴ = 1 := (V.hom g).property.2
  rw [Fintype.sum_prod_type, Matrix.trace,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (repMatrix V (t*g) * (repMatrix V g)ᴴ) i i = repMatrix V t i i := by
    rw [mult,Matrix.mul_assoc,e,Matrix.mul_one]
  change _ = _ * repMatrix V t i i
  rw [← hi,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [row,map_mul,Complex.conj_ofReal,Matrix.conjTranspose_apply,V]
  simp only [starRingEnd_apply]
  ring

variable {C U} (J : JointDecomposition C U)
def W (p : Fin J.count) (t : G) :=
  (repMatrix (J.rep p) t).kronecker (1 : Matrix (Fin (J.mult p)) (Fin (J.mult p)) ℂ)
lemma cc {d : ℕ} (V : BasedUnitaryRep G d) (i j : Fin d) :
    Continuous fun g => repMatrix V g i j :=
  ((Matrix.entryLinearMap ℂ ℂ i j).continuous_of_finiteDimensional).comp V.continuous_matrix
lemma cw (p : Fin J.count) : Continuous (W J p) := by
  apply continuous_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  exact (cc _ i j).mul continuous_const
end TokenProof
end

noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator

open QAlgorithms
open QAlgorithms.Papers.Independent.Next46.P29

open QAlgorithms.Papers.Independent.Information100.P56 (IsIrreducible)

open QAlgorithms.Papers.Independent.Information100.P63 (mixed)

open QAlgorithms.Papers.Independent.Information100.P34 (dephasing)

open QAlgorithms.Papers.Independent.Information100.P71 (IsSubchannel)

attribute [local instance] Classical.decEq Classical.propDecidable

section GeneralResults

variable {G : Type*} [Group G] [TopologicalSpace G] [hTop : IsTopologicalGroup G]
  [hCompact : CompactSpace G] [hT2 : T2Space G] [MeasurableSpace G] [hBorel : BorelSpace G]
  (mu : Measure G) [hHaar : Measure.IsHaarMeasure mu] [hProb : IsProbabilityMeasure mu]

include hTop hCompact hT2 hBorel hHaar hProb

theorem mixed_preserves (hLie : HasLieStructure G)
    (C : CanonicalToken G) {s : ℕ} (hs : 0 < s) (U : BasedUnitaryRep G s) :
    canonicalEncoding mu C U (mixed (O := Fin s)) =
      ((tokenDimension C : ℂ)⁻¹ • (1 : Matrix (TokenIndex C) (TokenIndex C) ℂ)).kronecker
        (mixed (O := Fin s)) := by
  have h := TokenProof.cont C U
  have hi : Integrable (fun g => orbitKraus C U g * (mixed (O:=Fin s) : Matrix (Fin s) (Fin s) ℂ) * (orbitKraus C U g)ᴴ) mu :=
    ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext a b : 1
  rw [canonicalEncoding,TokenProof.entry mu hi]
  simp_rw [TokenProof.mixed_block]
  rw [integral_mul_const,TokenProof.token]
  rfl

end GeneralResults
end
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace TokenProof
variable {G : Type*} [Group G] [TopologicalSpace G] {s : ℕ}
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
variable {C : CanonicalToken G} {U : BasedUnitaryRep G s} (J : JointDecomposition C U)
lemma dual (p : Fin J.count) (g : G) :
    (J.basis p)ᴴ * Z C U g = W J p g * (J.basis p)ᴴ := by
  suffices ∀ q, (J.basis p)ᴴ * Z C U g * J.basis q = W J p g * (J.basis p)ᴴ * J.basis q by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin J.count))) rfl fun q _ =>
      congrArg (fun X => X * (J.basis q)ᴴ) (this q)
    simpa only [Matrix.mul_assoc,← Matrix.mul_sum,J.exhaustive,Matrix.mul_one] using h
  intro q
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Z,J.intertwines,← Matrix.mul_assoc]
  by_cases hp : p=q
  · subst q; rw [J.orthonormal,Matrix.one_mul,Matrix.mul_one]; rfl
  · rw [J.orthogonal p q hp,Matrix.zero_mul,Matrix.mul_zero]
lemma atOne (C : CanonicalToken G) (U : BasedUnitaryRep G s) (X : Matrix (Fin s) (Fin s) ℂ) :
    orbitKraus C U 1 * X * (orbitKraus C U 1)ᴴ = (pureDensity (canonicalKet C)).kronecker X := by
  have he {d : ℕ} (V : BasedUnitaryRep G d) : repMatrix V 1 = 1 := by
    rw [repMatrix,map_one]; rfl
  have ha (a : TokenIndex C) : tokenOrbit C 1 a = canonicalKet C a := by
    obtain ⟨p,i,j⟩ := a
    rw [row,he]
    simp [canonicalKet,Matrix.one_apply]
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [Matrix.mul_apply,orbitKraus,he,ha,Matrix.one_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,pureDensity,apply_ite (starRingEnd ℂ)]
  <;> ring
def cut (p q : Fin J.count) (a : Fin (J.mult p)) (b : Fin (J.mult q)) :
    Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ →ₗ[ℂ] Matrix (Fin (J.dim p)) (Fin (J.dim q)) ℂ :=
  { toFun := fun Y => Matrix.of fun i j => ((J.basis p)ᴴ * Y * J.basis q) (i,a) (j,b)
    map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]; rfl
    map_smul' := by intros; simp; rfl }
lemma compress (p q : Fin J.count) (a : Fin (J.mult p)) (b : Fin (J.mult q))
    (rho : Matrix (Fin s) (Fin s) ℂ) :
    cut J p q a b (canonicalEncoding mu C U rho) =
    avg mu (J.rep p) (J.rep q) (cut J p q a b ((pureDensity (canonicalKet C)).kronecker rho)) := by
  have h := cont C U
  have hf : Integrable (fun g => orbitKraus C U g * rho * (orbitKraus C U g)ᴴ) mu :=
    ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (cut J p q a b).toContinuousLinearMap (canonicalEncoding mu C U rho) = _
  rw [canonicalEncoding,← (cut J p q a b).toContinuousLinearMap.integral_comp_comm hf,avg]
  apply integral_congr_ae
  filter_upwards with g
  have eq (r) : (J.basis r)ᴴ * orbitKraus C U g = W J r g * ((J.basis r)ᴴ * orbitKraus C U 1) := by
    rw [← Matrix.mul_assoc,← dual,Matrix.mul_assoc,shift,mul_one]
  have eq' := congrArg Matrix.conjTranspose (eq q)
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at eq'
  ext i j
  change ((J.basis p)ᴴ * (orbitKraus C U g * rho * (orbitKraus C U g)ᴴ) * J.basis q) (i,a) (j,b) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eq,Matrix.mul_assoc _ (orbitKraus C U g)ᴴ,eq']
  let A := (J.basis p)ᴴ * (pureDensity (canonicalKet C)).kronecker rho * J.basis q
  have key : W J p g * ((J.basis p)ᴴ * orbitKraus C U 1) * rho *
       ((orbitKraus C U 1)ᴴ * J.basis q * (W J q g)ᴴ) = W J p g * A * (W J q g)ᴴ := by
    unfold A
    rw [← atOne C U]
    simp only [Matrix.mul_assoc]
  rw [key]
  change _ = (repMatrix (J.rep p) g * (Matrix.of fun i j => A (i,a) (j,b)) * (repMatrix (J.rep q) g)ᴴ) i j
  simp [Matrix.mul_apply,W,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type,apply_ite (starRingEnd ℂ)]
lemma off (p q : Fin J.count) (hp : p ≠ q) (rho : Matrix (Fin s) (Fin s) ℂ) :
    (J.basis p)ᴴ * canonicalEncoding mu C U rho * J.basis q = 0 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change cut J p q a b (canonicalEncoding mu C U rho) i j = 0
  rw [compress,J.inequivalent p q hp _ (intertwine mu _ _ _)]
  rfl
lemma onBlock (p : Fin J.count) (rho : Matrix (Fin s) (Fin s) ℂ) :
    (J.basis p)ᴴ * canonicalEncoding mu C U rho * J.basis p =
    (((J.dim p : ℂ)⁻¹ • (1 : Matrix (Fin (J.dim p)) (Fin (J.dim p)) ℂ)).kronecker
          (relationalEncoding J p rho)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change cut J p p a b (canonicalEncoding mu C U rho) i j = _
  rw [compress,diag mu _ (J.irreducible p)]
  simp only [Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  change (relationalEncoding J p rho a b / _) * _ = _
  ring
theorem encoded (rho : Matrix (Fin s) (Fin s) ℂ) : canonicalEncoding mu C U rho =
      ∑ q, J.basis q *
        (((J.dim q : ℂ)⁻¹ • (1 : Matrix (Fin (J.dim q)) (Fin (J.dim q)) ℂ)).kronecker
          (relationalEncoding J q rho)) * (J.basis q)ᴴ := by
  let Y := canonicalEncoding mu C U rho
  calc
    _ = (∑ p, J.basis p * (J.basis p)ᴴ) * Y * (∑ q, J.basis q * (J.basis q)ᴴ) := by
      rw [J.exhaustive,Matrix.one_mul,Matrix.mul_one]
    _ = _ := by
      rw [Matrix.sum_mul,Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_sum,Finset.sum_eq_single p]
      · rw [← onBlock mu J p rho]
        simp only [Y,Matrix.mul_assoc]
      · intro q _ hq
        have e := congrArg (fun X => J.basis p * X * (J.basis q)ᴴ) (off mu J p q (Ne.symm hq) rho)
        simpa only [Y,Matrix.mul_assoc,Matrix.zero_mul,Matrix.mul_zero] using e
      · simp
theorem extracted (p : Fin J.count) (rho : Matrix (Fin s) (Fin s) ℂ) :
    sectorBlock J p (canonicalEncoding mu C U rho) = relationalEncoding J p rho := by
  rw [sectorBlock,onBlock]
  ext a b
  have hp : (J.dim p : ℂ) ≠ 0 := by exact_mod_cast (J.dim_pos p).ne'
  simp [traceLeft,Matrix.kronecker,Matrix.kroneckerMap_apply,← mul_assoc,hp]
end TokenProof
end
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace TokenProof
open QAlgorithms.Papers.Independent.Information100.P63 (mixed)
variable {G : Type*} [Group G] [TopologicalSpace G] {s : ℕ}
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
variable {C : CanonicalToken G} {U : BasedUnitaryRep G s} (J : JointDecomposition C U)
lemma positive (C : CanonicalToken G) : (tokenDimension C : ℂ) ≠ 0 := by
  have : Nonempty (Fin C.count) := ⟨⟨0,C.count_pos⟩⟩
  have h : 0 < tokenDimension C := Finset.sum_pos (fun q _ => pow_pos (C.dim_pos q) _) Finset.univ_nonempty
  exact_mod_cast h.ne'
def raw (p : Fin J.count) : Matrix (Fin (J.dim p) × Fin s) (Fin (J.mult p)) ℂ :=
  Matrix.of fun a b => ((orbitKraus C U 1)ᴴ * J.basis p) a.2 (a.1,b)
lemma raw_eq (p : Fin J.count) : relationalIsometry J p =
    (Real.sqrt ((tokenDimension C : ℝ) / J.dim p) : ℂ) • raw J p := by
  have he : repMatrix U 1 = 1 := by rw [repMatrix,map_one]; rfl
  have ha (a : TokenIndex C) : tokenOrbit C 1 a = canonicalKet C a := by
    obtain ⟨r,i,j⟩ := a
    rw [row,show repMatrix (C.rep r) 1 = 1 by rw [repMatrix,map_one]; rfl]
    simp [canonicalKet,Matrix.one_apply]
  ext ⟨i,x⟩ b
  simp [relationalIsometry,raw,Matrix.mul_apply,Fintype.sum_prod_type,orbitKraus,he,ha,Matrix.one_apply,
    apply_ite (starRingEnd ℂ),mul_comm]
lemma reshape {d m : ℕ} (N : Matrix (Fin s) (Fin d × Fin m) ℂ)
    (rho : Matrix (Fin s) (Fin s) ℂ) :
    let R : Matrix (Fin d × Fin s) (Fin m) ℂ := Matrix.of fun a b => N a.2 (a.1,b)
    traceLeft (Nᴴ * rho * N) = Rᴴ * ((1 : Matrix (Fin d) (Fin d) ℂ).kronecker rho) * R := by
  intro R
  ext a b
  simp [traceLeft,Matrix.mul_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,R]
lemma formula (p : Fin J.count) (rho : Matrix (Fin s) (Fin s) ℂ) :
    relationalEncoding J p rho = ((J.dim p : ℂ) / tokenDimension C) •
          ((relationalIsometry J p)ᴴ *
            ((1 : Matrix (Fin (J.dim p)) (Fin (J.dim p)) ℂ).kronecker rho) *
              relationalIsometry J p) := by
  have h : (J.dim p : ℂ) ≠ 0 := by exact_mod_cast (J.dim_pos p).ne'
  have h' := positive C
  let r : ℂ := Real.sqrt ((tokenDimension C : ℝ) / J.dim p)
  have eq : ((J.dim p : ℂ) / tokenDimension C) * (r*r) = 1 := by
    unfold r
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
    push_cast
    field_simp
  rw [raw_eq,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_smul]
  have er : star r = r := Complex.conj_ofReal _
  rw [er,mul_assoc,eq,one_smul]
  let M := (orbitKraus C U 1)ᴴ * J.basis p
  have key : (J.basis p)ᴴ * (pureDensity (canonicalKet C)).kronecker rho * J.basis p = Mᴴ * rho * M := by
    rw [← atOne C U]
    simp only [M,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [relationalEncoding,key]
  exact reshape M rho
include mu in
lemma iso (hLie : HasLieStructure G) (hs : 0 < s) (p : Fin J.count) :
    (relationalIsometry J p)ᴴ * relationalIsometry J p = 1 := by
  have h := extracted mu J p (mixed (O:=Fin s))
  rw [mixed_preserves mu hLie C hs U,formula,sectorBlock,mixed,Fintype.card_fin,Matrix.kronecker,
    Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.one_kronecker_one,
    Matrix.kronecker,Matrix.kronecker_smul,Matrix.one_kronecker_one] at h
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,J.orthonormal] at h
  have aux (x y : ℂ) : traceLeft (x • y • (1 : Matrix (Fin (J.dim p) × Fin (J.mult p))
      (Fin (J.dim p) × Fin (J.mult p)) ℂ)) =
      ((J.dim p:ℂ)*x*y) • (1 : Matrix (Fin (J.mult p)) (Fin (J.mult p)) ℂ) := by
    ext i j
    by_cases e : i=j <;> simp [traceLeft,Matrix.one_apply,e] <;> ring
  rw [aux,smul_smul,div_eq_mul_inv] at h
  have hd : (J.dim p : ℂ) ≠ 0 := by exact_mod_cast (J.dim_pos p).ne'
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  exact (smul_right_injective _ (mul_ne_zero (mul_ne_zero hd (inv_ne_zero (positive C))) (inv_ne_zero hn))) h.symm
end TokenProof
end
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace TokenProof
open QAlgorithms.Papers.Independent.Information100.P63 (mixed)
variable {G : Type*} [Group G] [TopologicalSpace G] {s : ℕ}
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
variable {C : CanonicalToken G} {U : BasedUnitaryRep G s} (J : JointDecomposition C U)
def unitBlock (p : Fin J.count) (i j : Fin (J.dim p)) :=
  (Matrix.single i j (1:ℂ)).kronecker (1 : Matrix (Fin (J.mult p)) (Fin (J.mult p)) ℂ)
lemma coeff_block (q : Fin J.count) (i j : Fin (J.dim q)) (p : Fin J.count) :
    (∫ t, conj (repMatrix (J.rep q) t i j) • W J p t ∂mu) =
      if e : q=p then (J.dim p : ℂ)⁻¹ • unitBlock J p (e ▸ i) (e ▸ j) else 0 := by
  have hint : Integrable (fun t => conj (repMatrix (J.rep q) t i j) • W J p t) mu :=
    ((cc (J.rep q) i j).star.smul (cw J p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [entry mu hint]
  simp only [Matrix.smul_apply,smul_eq_mul,W,Matrix.kronecker,Matrix.kroneckerMap_apply,← mul_assoc]
  simp_rw [mul_comm (conj _) (repMatrix _ _ _ _)]
  rw [integral_mul_const,coeff]
  by_cases h : q=p
  · subst p
    rw [diag mu _ (J.irreducible q)]
    have tr : (Matrix.single b j (1:ℂ)).trace = if b=j then 1 else 0 := by
      simp [Matrix.trace,Matrix.diag,Matrix.single_apply,ite_and,eq_comm]
    rw [tr]
    by_cases ha : a=i <;> by_cases hb : b=j <;>
      simp [unitBlock,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.single_apply,Matrix.one_apply,ha,hb,Ne.symm,eq_comm]
  · rw [J.inequivalent p q (Ne.symm h) _ (intertwine mu _ _ _)]
    simp [h]
def contract {α β : Type} [Fintype β] (A : Matrix α β ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ :=
  { toFun := fun X => A * X * Aᴴ
    map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intros; simp }
def T (p : Fin J.count) := (orbitKraus C U 1)ᴴ * J.basis p
lemma spectrum (q : Fin J.count) (i j : Fin (J.dim q)) :
    (∫ t, conj (repMatrix (J.rep q) t i j) •
      ((orbitKraus C U 1)ᴴ * Z C U t * orbitKraus C U 1) ∂mu) =
    (J.dim q : ℂ)⁻¹ • (T J q * unitBlock J q i j * (T J q)ᴴ) := by
  let L := fun p => (contract (T J p)).toContinuousLinearMap
  have f (t : G) : conj (repMatrix (J.rep q) t i j) •
      ((orbitKraus C U 1)ᴴ * Z C U t * orbitKraus C U 1) =
      ∑ p, L p (conj (repMatrix (J.rep q) t i j) • W J p t) := by
    have e : Z C U t = ∑ p, J.basis p * W J p t * (J.basis p)ᴴ := by
      calc
        _ = Z C U t * ∑ p, J.basis p * (J.basis p)ᴴ := by rw [J.exhaustive,Matrix.mul_one]
        _ = _ := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Matrix.mul_assoc,Z,J.intertwines]; rfl
    rw [e,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul]
    congr 1
    change _ = T J p * W J p t * (T J p)ᴴ
    simp only [T,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have h (p) : Integrable (fun t => conj (repMatrix (J.rep q) t i j) • W J p t) mu :=
    ((cc (J.rep q) i j).star.smul (cw J p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [f]
  rw [integral_finsetSum Finset.univ (fun p _ => (L p).integrable_comp (h p))]
  simp_rw [fun p => (L p).integral_comp_comm (h p),coeff_block mu J q i j]
  rw [Finset.sum_eq_single q]
  · rw [dif_pos rfl,map_smul]; rfl
  · intro b _ hb; rw [dif_neg (Ne.symm hb),map_zero]
  · simp
lemma link (C : CanonicalToken G) (U : BasedUnitaryRep G s) (t : G) :
    (tokenDimension C:ℂ) • ((orbitKraus C U 1)ᴴ * Z C U t * orbitKraus C U 1) =
    (∑ r, (C.dim r:ℂ) * (repMatrix (C.rep r) t).trace) • repMatrix U t := by
  have eq (g : G) : (orbitKraus C U g)ᴴ * orbitKraus C U (t*g) =
      overlap C t g • ((repMatrix U g)ᴴ * repMatrix U (t*g)) := by
    ext i j
    simp only [orbitKraus,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Matrix.smul_apply,smul_eq_mul,overlap,star_mul,starRingEnd_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [Matrix.mul_assoc,shift,eq,show repMatrix U 1 = 1 by rw [repMatrix,map_one]; rfl,
    Matrix.conjTranspose_one,Matrix.one_mul,mul_one,smul_smul,overlap_eq,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
  push_cast
  have hn := positive C
  field_simp
def piece (q : Fin J.count) (r : Fin C.count) (t : G) :=
  (repMatrix (C.rep r) t).trace •
      (Matrix.kronecker (Matrix.of fun a b => conj (repMatrix (J.rep q) t a b)) (repMatrix U t))
lemma piece_cont (q : Fin J.count) (r : Fin C.count) : Continuous (piece J q r) := by
  apply continuous_matrix
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (continuous_finsetSum _ fun a _ => cc (C.rep r) a a).mul
    ((cc (J.rep q) i j).star.mul (cc U x y))
set_option maxHeartbeats 800000 in
lemma reciprocity (q : Fin J.count) (i j : Fin (J.dim q)) (x y : Fin s) :
    reciprocalProjector mu J q (i,x) (j,y) =
    ((tokenDimension C:ℂ) / J.dim q) * (T J q * unitBlock J q i j * (T J q)ᴴ) x y := by
  have hf : Integrable (fun t => conj (repMatrix (J.rep q) t i j) •
      ((orbitKraus C U 1)ᴴ * Z C U t * orbitKraus C U 1)) mu := by
    simp_rw [Matrix.mul_assoc,shift,mul_one]
    exact ((cc (J.rep q) i j).star.smul (continuous_const.matrix_mul (cont C U))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi (r) : Integrable (piece J q r) mu :=
    (piece_cont J q r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : reciprocalProjector mu J q = ∫ t, ∑ r, (C.dim r : ℂ) • piece J q r t ∂mu := by
    rw [integral_finsetSum]
    · simp_rw [integral_smul]; rfl
    · exact fun r _ => (hi r).smul (C.dim r : ℂ)
  have hsum : Integrable (fun t => ∑ r, (C.dim r : ℂ) • piece J q r t) mu :=
    integrable_finsetSum _ (fun r _ => (hi r).smul (C.dim r : ℂ))
  rw [e,entry mu hsum,div_eq_mul_inv,mul_assoc,← smul_eq_mul ((J.dim q:ℂ)⁻¹),← Matrix.smul_apply,← spectrum mu J q i j,
    entry mu hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [Matrix.smul_apply,smul_eq_mul,mul_left_comm,← smul_eq_mul (tokenDimension C:ℂ),
    ← Matrix.smul_apply,link,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [piece,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.of_apply]
  ring
lemma projector (q : Fin J.count) :
    relationalIsometry J q * (relationalIsometry J q)ᴴ = reciprocalProjector mu J q := by
  rw [raw_eq,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he (z : ℝ) : (z : ℂ) * star (z : ℂ) = ↑(z*z) := by simp
  rw [he,Real.mul_self_sqrt (by positivity)]
  push_cast
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [reciprocity,Matrix.smul_apply,smul_eq_mul]
  congr 1
  have eq (N : Matrix (Fin s) (Fin (J.dim q) × Fin (J.mult q)) ℂ) :
      let R : Matrix (Fin (J.dim q) × Fin s) (Fin (J.mult q)) ℂ :=
        Matrix.of fun a b => N a.2 (a.1,b)
      (R * Rᴴ) (i,x) (j,y) = (N * unitBlock J q i j * Nᴴ) x y := by
    intro R
    simp [Matrix.mul_apply,unitBlock,R,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.single_apply,
      Matrix.one_apply,Fintype.sum_prod_type,ite_and]
  exact eq (T J q)
end TokenProof
end
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace TokenProof
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
def slice (V : Matrix (D × B) A ℂ) (i : D) : Matrix B A ℂ := Matrix.of fun x a => V (i,x) a
lemma slices (V : Matrix (D × B) A ℂ) (X : Matrix A A ℂ) :
    traceLeft (V * X * Vᴴ) = krausApply (slice V) X := by
  ext i j
  simp [traceLeft,krausApply,slice,Matrix.sum_apply,Matrix.mul_apply]
lemma corr (V : Matrix (D × B) A ℂ) :
    (∑ i, (slice V i)ᴴ * slice V i) = Vᴴ * V := by
  ext i j
  simp [slice,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
lemma slice_channel [DecidableEq A] (V : Matrix (D × B) A ℂ) (h : Vᴴ * V = 1) :
    IsChannel (ι:=A) (κ:=B) (fun X => traceLeft (V * X * Vᴴ)) := by
  let e := (Fintype.equivFin D).symm
  refine ⟨_,fun i => slice V (e i),?_,fun X => ?_⟩
  · unfold IsKrausFamily
    exact (Equiv.sum_comp e (fun i => (slice V i)ᴴ * slice V i)).trans ((corr V).trans h)
  · refine (slices V X).trans ?_
    exact (Equiv.sum_comp e (fun i => slice V i * X * (slice V i)ᴴ)).symm
lemma trLeft (X : Matrix (D × B) (D × B) ℂ) :
    (traceLeft X).trace = X.trace := by
  simp only [Matrix.trace,Matrix.diag,traceLeft,Matrix.of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
lemma ampl (V : Matrix B A ℂ) {r : ℕ} (X : Matrix (Fin r × A) (Fin r × A) ℂ) (h : X.PosSemidef) :
    (idTensorSuperop (conjSuperop V) X).PosSemidef := by
  let W := (1 : Matrix (Fin r) (Fin r) ℂ).kronecker V
  have e : idTensorSuperop (conjSuperop V) X = W * X * Wᴴ := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [idTensorSuperop,conjSuperop,W,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,apply_ite (starRingEnd ℂ)]
  rw [e]
  exact h.mul_mul_conjTranspose_same W
lemma cpSum {K : Type} [Fintype K] (F : K → Superop A B)
    {r : ℕ} (X : Matrix (Fin r × A) (Fin r × A) ℂ)
    (h : ∀ i, (idTensorSuperop (F i) X).PosSemidef) :
    (idTensorSuperop (fun Y => ∑ i, F i Y) X).PosSemidef := by
  have e : idTensorSuperop (fun Y => ∑ i, F i Y) X = ∑ i, idTensorSuperop (F i) X := by
    ext a b
    simp [idTensorSuperop,Matrix.sum_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ (fun i _ => h i)
lemma cpSlice (V : Matrix (D × B) A ℂ) {r : ℕ} (X : Matrix (Fin r × A) (Fin r × A) ℂ)
    (h : X.PosSemidef) :
    (idTensorSuperop (fun Y => traceLeft (V * Y * Vᴴ)) X).PosSemidef := by
  simp_rw [slices]
  exact cpSum (fun i => conjSuperop (slice V i)) X (fun i => ampl _ X h)
lemma tl_add (X Y : Matrix (D × B) (D × B) ℂ) : traceLeft (X+Y) = traceLeft X + traceLeft Y := by
  ext i j; simp [traceLeft,Finset.sum_add_distrib]
lemma tl_smul (z : ℂ) (X : Matrix (D × B) (D × B) ℂ) : traceLeft (z • X) = z • traceLeft X := by
  ext i j; simp [traceLeft,Finset.mul_sum]
end TokenProof
end
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace TokenProof
open QAlgorithms.Papers.Independent.Information100.P63 (mixed)
variable {G : Type*} [Group G] [TopologicalSpace G] {s : ℕ}
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
variable {C : CanonicalToken G} {U : BasedUnitaryRep G s} (J : JointDecomposition C U)
open QAlgorithms.Papers.Independent.Information100.P71 (IsSubchannel)
def branch (q : Fin J.count) : Superop (TokenIndex C × Fin s) (Fin s) :=
  fun X => relationalRecovery J q (sectorBlock J q X)
lemma cpComp {A B D : Type} (F : Superop A B) (H : Superop B D) {r : ℕ}
    (X : Matrix (Fin r × A) (Fin r × A) ℂ) :
    idTensorSuperop (fun Y => H (F Y)) X = idTensorSuperop H (idTensorSuperop F X) := by
  ext i j
  simp only [idTensorSuperop,Matrix.of_apply]
  rfl
lemma cpBranch (q : Fin J.count) {r : ℕ} {X : Matrix (Fin r × (TokenIndex C × Fin s)) _ ℂ}
    (h : X.PosSemidef) : (idTensorSuperop (branch J q) X).PosSemidef := by
  have e := cpSlice (J.basis q)ᴴ X h
  rw [Matrix.conjTranspose_conjTranspose] at e
  unfold branch
  rw [cpComp (sectorBlock J q) (relationalRecovery J q)]
  exact cpSlice (relationalIsometry J q) _ e
lemma sumBranch (Y : Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ) :
    ∑ q, (sectorBlock J q Y).trace = Y.trace := by
  simp_rw [sectorBlock,trLeft]
  have e (q) : ((J.basis q)ᴴ * Y * J.basis q).trace = (J.basis q * (J.basis q)ᴴ * Y).trace := Matrix.trace_mul_cycle _ _ _
  simp_rw [e]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,J.exhaustive,Matrix.one_mul]
lemma bound (hLie : HasLieStructure G) (hs : 0 < s) :
    IsSubchannel (relationalAccepted mu J) := by
  classical
  let L : Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ →ₗ[ℂ] Matrix (Fin s) (Fin s) ℂ :=
    { toFun := relationalAccepted mu J
      map_add' := by
        intro X Y
        simp only [relationalAccepted,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        split <;> simp [relationalRecovery,sectorBlock,Matrix.mul_add,Matrix.add_mul,tl_add]
      map_smul' := by
        intro z X
        simp only [relationalAccepted,RingHom.id_apply,Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split <;> simp [relationalRecovery,sectorBlock,tl_smul] }
  refine ⟨L,fun _ => rfl,?_,?_⟩
  · intro r X h
    refine cpSum (fun q Y => if reciprocalProjector mu J q = 1 then branch J q Y else 0) X ?_
    intro q
    by_cases e : reciprocalProjector mu J q = 1
    · simp only [if_pos e]
      exact cpBranch J q h
    · simp only [if_neg e]
      exact Matrix.PosSemidef.zero
  · intro X h
    rw [relationalAccepted,Matrix.trace_sum,← sumBranch J X,Complex.re_sum,Complex.re_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    split
    · rw [relationalRecovery,trLeft,Matrix.trace_mul_cycle,iso mu J hLie hs,Matrix.one_mul]
    · rw [Matrix.trace_zero,Complex.zero_re,sectorBlock,trLeft]
      exact (h.conjTranspose_mul_mul_same (J.basis q)).trace_nonneg.1

lemma ident (q : Fin J.count) (h : reciprocalProjector mu J q = 1) (X : Matrix (Fin s) (Fin s) ℂ) :
    relationalRecovery J q (relationalEncoding J q X) =
          ((J.dim q : ℂ) ^ 2 / tokenDimension C) • X := by
  have e := (projector mu J q).trans h
  rw [formula,relationalRecovery,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.one_mul,Matrix.mul_assoc,e,Matrix.mul_one,tl_smul]
  have aux : traceLeft ((1 : Matrix (Fin (J.dim q)) (Fin (J.dim q)) ℂ).kronecker X) =
      (J.dim q:ℂ) • X := by
    ext a b
    simp [traceLeft,Matrix.kronecker,Matrix.kroneckerMap_apply]
  rw [aux,smul_smul]
  congr 1; ring
lemma success (X : Matrix (Fin s) (Fin s) ℂ) :
    relationalAccepted mu J (canonicalEncoding mu C U X) = (relationalSuccess mu J : ℂ) • X := by
  rw [relationalAccepted,relationalSuccess,Complex.ofReal_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  split
  · rename_i h
    rw [extracted,ident mu J q h]
    push_cast; rfl
  · simp
end TokenProof
end
noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator

open QAlgorithms
open QAlgorithms.Papers.Independent.Next46.P29

open QAlgorithms.Papers.Independent.Information100.P56 (IsIrreducible)

open QAlgorithms.Papers.Independent.Information100.P63 (mixed)

open QAlgorithms.Papers.Independent.Information100.P34 (dephasing)

open QAlgorithms.Papers.Independent.Information100.P71 (IsSubchannel)

attribute [local instance] Classical.decEq Classical.propDecidable

section GeneralResults

variable {G : Type*} [Group G] [TopologicalSpace G] [hTop : IsTopologicalGroup G]
  [hCompact : CompactSpace G] [hT2 : T2Space G] [MeasurableSpace G] [hBorel : BorelSpace G]
  (mu : Measure G) [hHaar : Measure.IsHaarMeasure mu] [hProb : IsProbabilityMeasure mu]

include hTop hCompact hT2 hBorel hHaar hProb

theorem solution (hLie : HasLieStructure G)
    (C : CanonicalToken G) {s : ℕ} (hs : 0 < s) (U : BasedUnitaryRep G s)
    (hIrrep : IsIrreducible (asProjectiveRep U)) (J : JointDecomposition C U) :
    IsSubchannel (relationalAccepted mu J) ∧
    0 ≤ relationalSuccess mu J ∧ relationalSuccess mu J ≤ 1 ∧
    ∀ rho, IsDensityMatrix rho →
      relationalAccepted mu J (canonicalEncoding mu C U rho) =
        (relationalSuccess mu J : ℂ) • rho ∧
      (relationalAccepted mu J (canonicalEncoding mu C U rho)).trace.re =
        relationalSuccess mu J := by
  have hb := TokenProof.bound mu J hLie hs
  have ht (X : Matrix (Fin s) (Fin s) ℂ) (h : X.trace = 1) :
      (relationalAccepted mu J (canonicalEncoding mu C U X)).trace.re = relationalSuccess mu J := by
    rw [TokenProof.success,Matrix.trace_smul,h,smul_eq_mul,mul_one,Complex.ofReal_re]
  refine ⟨hb,Finset.sum_nonneg (fun q _ => ?_),?_,fun X h => ⟨TokenProof.success mu J X,ht X h.2⟩⟩
  · split <;> positivity
  · have sn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have dn := TokenProof.positive C
    have hcard : Fintype.card (TokenIndex C) = tokenDimension C := by
      simp [TokenIndex,tokenDimension,Fintype.card_sigma,sq]
    let X : Matrix (Fin s) (Fin s) ℂ := mixed (O:=Fin s)
    have tr : X.trace = 1 := by simp [X,mixed,Matrix.trace_smul,sn]
    have he : canonicalEncoding mu C U X = (tokenDimension C : ℂ)⁻¹ •
        (s : ℂ)⁻¹ • (1 : Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ) := by
      unfold X
      rw [mixed_preserves mu hLie C hs U,mixed,Fintype.card_fin,Matrix.kronecker,
        Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.one_kronecker_one]
    have pos : (canonicalEncoding mu C U X).PosSemidef := by
      rw [he]
      apply Matrix.PosSemidef.smul
      · apply Matrix.PosSemidef.smul Matrix.PosSemidef.one
        exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    obtain ⟨L,_,_,hle⟩ := hb
    have z := hle _ pos
    rw [ht X tr,he,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,Fintype.card_prod,
      hcard,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at z
    have ez : (tokenDimension C : ℂ)⁻¹ * ((s : ℂ)⁻¹ * ((tokenDimension C * s : ℕ) : ℂ)) = 1 := by
      push_cast; field_simp
    rwa [ez,Complex.one_re] at z

end GeneralResults
end
