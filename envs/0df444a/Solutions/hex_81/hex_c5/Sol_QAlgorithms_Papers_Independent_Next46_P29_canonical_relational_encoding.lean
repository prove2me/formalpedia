-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P29.canonical_relational_encoding
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T12:46:34.268786+00:00
-- url     : https://prove2.me/submissions/85e233cb-5798-43b3-ab62-3c394e422d7a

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
def R (C : CanonicalToken G) (s : ℕ) (h : G) :=
  (tokenRight C h).kronecker (1 : Matrix (Fin s) (Fin s) ℂ)
lemma inc (C : CanonicalToken G) (p : Fin C.count) :
    (tokenInclusion C p)ᴴ * tokenInclusion C p = 1 := by
  ext i j
  simp [Matrix.mul_apply,tokenInclusion,Matrix.one_apply,apply_ite (starRingEnd ℂ),eq_comm]
lemma disj (C : CanonicalToken G) (p q : Fin C.count) (hn : p ≠ q) :
    (tokenInclusion C p)ᴴ * tokenInclusion C q = 0 := by
  ext i j
  simp [Matrix.mul_apply,tokenInclusion,apply_ite (starRingEnd ℂ),hn,Ne.symm hn]
lemma comm (C : CanonicalToken G) (g h : G) : tokenLeft C g * tokenRight C h =
    tokenRight C h * tokenLeft C g := by
  rw [tokenLeft,tokenRight,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tokenInclusion C p)ᴴ,← Matrix.mul_assoc (tokenInclusion C q)ᴴ]
  by_cases hp : p=q
  · subst q
    rw [inc,Matrix.one_mul,Matrix.one_mul]
    have k (A B : Matrix (Fin (C.dim p)) (Fin (C.dim p)) ℂ) :
        A.kronecker (1 : Matrix (Fin (C.dim p)) (Fin (C.dim p)) ℂ) *
          (1 : Matrix (Fin (C.dim p)) (Fin (C.dim p)) ℂ).kronecker B =
        (1 : Matrix (Fin (C.dim p)) (Fin (C.dim p)) ℂ).kronecker B *
          A.kronecker (1 : Matrix (Fin (C.dim p)) (Fin (C.dim p)) ℂ) := by
      simp only [Matrix.kronecker,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    congr 1
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc _ _ (tokenInclusion C p)ᴴ]
    exact congrArg (fun M => M * (tokenInclusion C p)ᴴ) (k (repMatrix (C.rep p) g) (Matrix.of fun a b => conj (repMatrix (C.rep p) h a b)))
  · rw [disj C p q hp,disj C q p (Ne.symm hp)]
    simp
lemma Rcomm (C : CanonicalToken G) (U : BasedUnitaryRep G s) (g h : G) :
    Z C U g * R C s h = R C s h * Z C U g := by
  simp only [Z,R,Matrix.kronecker,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,comm]
def matrixAt (p q : Fin J.count) (h : G) := (J.basis p)ᴴ * R C s h * J.basis q
lemma fixed (p q : Fin J.count) (a : Fin (J.mult p)) (b : Fin (J.mult q)) (h g : G) :
    repMatrix (J.rep p) g * (cut J p q a b (R C s h)) =
    cut J p q a b (R C s h) * repMatrix (J.rep q) g := by
  have h1 : W J p g * matrixAt J p q h = matrixAt J p q h * W J q g := by
    rw [matrixAt,← Matrix.mul_assoc,← Matrix.mul_assoc,← dual,Matrix.mul_assoc _ (Z C U g),
      Rcomm,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    rw [Z,J.intertwines,Matrix.mul_assoc (J.basis p)ᴴ]; rfl
  ext i j
  have e := congrArg (fun M => M (i,a) (j,b)) h1
  simp [W,Matrix.mul_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type] at e
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact e
lemma restricted (p : Fin J.count) (h : G) :
    matrixAt J p p h = (1 : Matrix (Fin (J.dim p)) (Fin (J.dim p)) ℂ).kronecker
      (sectorRight J p h) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  obtain ⟨z,hz⟩ := scalar _ (J.irreducible p) _ (fixed J p p a b h)
  have hd : (J.dim p:ℂ) ≠ 0 := by exact_mod_cast (J.dim_pos p).ne'
  change cut J p p a b (R C s h) i j = (1 : Matrix (Fin (J.dim p)) _ ℂ) i j *
    ((J.dim p:ℂ)⁻¹ * (cut J p p a b (R C s h)).trace)
  rw [hz,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  field_simp
lemma rightB (p : Fin J.count) (h : G) : R C s h * J.basis p =
    J.basis p * ((1 : Matrix (Fin (J.dim p)) (Fin (J.dim p)) ℂ).kronecker (sectorRight J p h)) := by
  rw [← restricted]
  calc
    _ = (∑ q, J.basis q * (J.basis q)ᴴ) * (R C s h * J.basis p) := by rw [J.exhaustive,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.sum_mul,Finset.sum_eq_single p]
      · simp only [matrixAt,Matrix.mul_assoc]
      · intro q _ hq
        have e : matrixAt J q p h = 0 := by
          ext ⟨i,a⟩ ⟨j,b⟩
          exact congrArg (fun M => M i j) (J.inequivalent q p hq _ (fixed J q p a b h))
        rw [Matrix.mul_assoc,← Matrix.mul_assoc (J.basis q)ᴴ]
        rw [matrixAt] at e
        rw [e,Matrix.mul_zero]
      · simp
lemma actR (C : CanonicalToken G) (h : G) (a : TokenIndex C) :
    ((tokenRight C h)ᴴ *ᵥ tokenOrbit C 1) a = tokenOrbit C h a := by
  classical
  obtain ⟨q,i,j⟩ := a
  rw [tokenRight,Matrix.conjTranspose_sum,Matrix.sum_mulVec,Finset.sum_apply,Finset.sum_eq_single q]
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type]
    simp [row,show repMatrix (C.rep q) 1 = 1 by rw [repMatrix,map_one]; rfl,Matrix.one_apply,mul_comm]
    simp [Matrix.kroneckerMap,Matrix.one_apply,apply_ite (starRingEnd ℂ)]
  · intro b _ hb
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,tokenInclusion,Ne.symm hb]
  · simp
lemma rightK (C : CanonicalToken G) (U : BasedUnitaryRep G s) (h : G) :
    (R C s h)ᴴ * orbitKraus C U 1 * repMatrix U h = orbitKraus C U h := by
  ext ⟨a,i⟩ j
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply,R,orbitKraus,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,show repMatrix U 1 = 1 by rw [repMatrix,map_one]; rfl,
    apply_ite (starRingEnd ℂ)]
  rw [← actR C h a,Matrix.mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc,mul_comm,mul_left_comm]
def conjRep {d : ℕ} (V : BasedUnitaryRep G d) (h : G) :=
    Matrix.of fun a b => conj (repMatrix V h a b)
lemma cov (p : Fin J.count) (h : G) :
    relationalIsometry J p * sectorRight J p h =
      (conjRep (J.rep p) h).kronecker (repMatrix U h) * relationalIsometry J p := by
  have e : T J p * ((1 : Matrix (Fin (J.dim p)) _ ℂ).kronecker (sectorRight J p h)) =
      repMatrix U h * (T J p * (W J p h)ᴴ) := by
    have hu : repMatrix U h * (repMatrix U h)ᴴ = 1 := (U.hom h).property.2
    have eq := congrArg Matrix.conjTranspose (rightK C U h)
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at eq
    have e' := congrArg Matrix.conjTranspose (dual J p h)
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at e'
    have key : orbitKraus C U h = Z C U h * orbitKraus C U 1 := by rw [shift,mul_one]
    rw [T,Matrix.mul_assoc,← rightB,← Matrix.mul_assoc,Matrix.mul_assoc _ (J.basis p),
      ← e',← Matrix.mul_assoc (orbitKraus C U 1)ᴴ,← Matrix.conjTranspose_mul,← key,
      ← eq,← Matrix.mul_assoc (repMatrix U h),← Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [raw_eq,Matrix.smul_mul,Matrix.mul_smul]
  congr 1
  ext ⟨i,x⟩ b
  have ee := congrArg (fun M => M x (i,b)) e
  simp [Matrix.mul_apply,W,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type,
    apply_ite (starRingEnd ℂ)] at ee
  change (Matrix.of (fun (a : Fin (J.dim p) × Fin s) b => T J p a.2 (a.1,b)) * sectorRight J p h) (i,x) b =
    ((conjRep (J.rep p) h).kronecker (repMatrix U h) *
      Matrix.of (fun (a : Fin (J.dim p) × Fin s) b => T J p a.2 (a.1,b))) (i,x) b
  simp [Matrix.mul_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,Fintype.sum_prod_type,conjRep]
  rw [ee,Finset.sum_comm]
  simp [Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
end TokenProof
end
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Next46.P29
open scoped Matrix ComplexConjugate ComplexOrder Manifold ContDiff Matrix.Norms.L2Operator
namespace TokenProof
variable {s d m n : ℕ}
lemma zeros (A : Fin n → Matrix Unit (Fin d × Unit) ℂ)
    (h : ∑ k, A k * (A k)ᴴ = 0) (k : Fin n) : A k = 0 := by
  have hh := congrArg Matrix.trace h
  rw [Matrix.trace_sum,Matrix.trace_zero] at hh
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => (Matrix.posSemidef_self_mul_conjTranspose (A i)).trace_nonneg)).mp hh k (Finset.mem_univ _))
lemma orth (E : Fin n → Matrix (Fin s) (Fin m) ℂ) (V : Matrix (Fin d × Fin s) (Fin m) ℂ)
    (c p : ℂ) (hc : c ≠ 0)
    (h : ∀ Y, IsDensityMatrix Y → krausApply E (c • (Vᴴ *
      ((1 : Matrix (Fin d) (Fin d) ℂ).kronecker Y) * V)) = p • Y)
    (X : Matrix (Fin s) Unit ℂ) (hx : X ≠ 0) (W : Matrix Unit (Fin s) ℂ) (hw : W * X = 0)
    (k : Fin n) :
    W * (E k * Vᴴ) * ((1 : Matrix (Fin d) (Fin d) ℂ).kronecker X) = 0 := by
  let mass := (X * Xᴴ).trace
  have hl : mass ≠ 0 := mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hx
  have hpos := Matrix.posSemidef_self_mul_conjTranspose X
  have hd : IsDensityMatrix (mass⁻¹ • (X * Xᴴ)) :=
    ⟨hpos.smul (inv_nonneg.mpr hpos.trace_nonneg),by
      rw [Matrix.trace_smul,smul_eq_mul]; exact inv_mul_cancel₀ hl⟩
  have z := congrArg (fun B => W * B * Wᴴ) (h _ hd)
  let A := fun i => W * (E i * Vᴴ) * ((1 : Matrix (Fin d) (Fin d) ℂ).kronecker X)
  have e (i) : A i * (A i)ᴴ =
      W * (E i * (Vᴴ * ((1 : Matrix (Fin d) (Fin d) ℂ).kronecker (X * Xᴴ)) * V) * (E i)ᴴ) * Wᴴ := by
    have a : ((1 : Matrix (Fin d) (Fin d) ℂ).kronecker X) *
        ((1 : Matrix (Fin d) (Fin d) ℂ).kronecker X)ᴴ =
        (1 : Matrix (Fin d) (Fin d) ℂ).kronecker (X * Xᴴ) := by
      simp only [Matrix.kronecker,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul,Matrix.mul_one]
    rw [← a]
    simp only [A,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  apply zeros A _ k
  simp_rw [e]
  apply smul_right_injective _ hc
  apply smul_right_injective _ (inv_ne_zero hl)
  simp only [krausApply,Matrix.kronecker,Matrix.kronecker_smul,Matrix.mul_smul,Matrix.smul_mul,
    ← Finset.smul_sum,Matrix.mul_sum,Matrix.sum_mul,← Matrix.mul_assoc W X,hw,Matrix.zero_mul,
    smul_zero] at z
  simpa only [Matrix.kronecker,smul_zero,smul_comm mass⁻¹ c] using z
lemma rigidity (hs : 0 < s) (F : Matrix (Fin s) (Fin d × Fin s) ℂ)
    (h : ∀ X : Matrix (Fin s) Unit ℂ, X ≠ 0 → ∀ W : Matrix Unit (Fin s) ℂ, W * X = 0 →
      W * F * ((1 : Matrix (Fin d) (Fin d) ℂ).kronecker X) = 0) :
    ∃ u : Fin d → ℂ, ∀ i a j, F i (a,j) = if i=j then u a else 0 := by
  let o : Fin s := ⟨0,hs⟩
  have offdiag (i j : Fin s) (a : Fin d) (hn : i ≠ j) : F i (a,j) = 0 := by
    have h0 : (Matrix.single j () (1:ℂ)) ≠ 0 := by
      intro e
      have z := congrArg (fun M => M j ()) e
      simp at z
    have hz := h _ h0 (Matrix.single () i 1) (by
      ext u v
      simp [Matrix.mul_apply,Matrix.single_apply,ite_and,hn])
    have z := congrArg (fun M => M () (a,())) hz
    simpa [Matrix.mul_apply,Matrix.single_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,
      Matrix.one_apply,Fintype.sum_prod_type,ite_and] using z
  refine ⟨fun a => F o (a,o),fun i a j => ?_⟩
  split
  · subst j
    let X : Matrix (Fin s) Unit ℂ := Matrix.of fun _ _ => 1
    have hn : X ≠ 0 := by
      intro eq
      have z := congrArg (fun M => M o ()) eq
      simp [X] at z
    have hz := h X hn (Matrix.single () i 1 - Matrix.single () o 1) (by
      ext u v
      simp [Matrix.sub_mul,Matrix.mul_apply,Matrix.single_apply,X,ite_and])
    have z := congrArg (fun M => M () (a,())) hz
    simp [Matrix.sub_mul,Matrix.mul_apply,Matrix.single_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,
      Matrix.one_apply,Fintype.sum_prod_type,ite_and,X] at z
    rw [Finset.sum_eq_single a _ (by simp)] at z
    swap
    · intro b _ hb; simp [hb]
    simp only [if_true,Finset.sum_sub_distrib] at z
    rw [Finset.sum_eq_single i _ (by simp),Finset.sum_eq_single o _ (by simp)] at z
    · exact sub_eq_zero.mp z
    · intro b _ hb; exact offdiag o b a (Ne.symm hb)
    · intro b _ hb; exact offdiag i b a (Ne.symm hb)
  · exact offdiag i j a (by assumption)
lemma forced (hs : 0 < s) (V : Matrix (Fin d × Fin s) (Fin m) ℂ)
    (c p : ℂ) (hc : c ≠ 0)
    (D : Superop (Fin m) (Fin s)) (hd : IsChannel D)
    (h : ∀ Y, IsDensityMatrix Y → D (c • (Vᴴ *
      ((1 : Matrix (Fin d) (Fin d) ℂ).kronecker Y) * V)) = p • Y) :
    ∃ M : Matrix (Fin d) (Fin d) ℂ, V * Vᴴ = M.kronecker (1 : Matrix (Fin s) (Fin s) ℂ) := by
  obtain ⟨l,E,he,hD⟩ := hd
  simp_rw [hD] at h
  choose u hu using fun k => rigidity hs (E k * Vᴴ) (fun X hx W hw => orth E V c p hc h X hx W hw k)
  refine ⟨Matrix.of fun a b => ∑ k, conj (u k a) * u k b,?_⟩
  have hh : V * Vᴴ = ∑ k, (E k * Vᴴ)ᴴ * (E k * Vᴴ) := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc]
    unfold IsKrausFamily at he
    simp_rw [Matrix.mul_assoc V _ (E _),← Matrix.sum_mul,← Matrix.mul_sum,he,Matrix.mul_one]
  rw [hh]
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,hu,Matrix.kronecker,
    Matrix.kroneckerMap_apply,Matrix.of_apply,Matrix.one_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [apply_ite (starRingEnd ℂ),ite_mul,eq_comm]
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
lemma inverse {d : ℕ} (V : BasedUnitaryRep G d) (g : G) :
    repMatrix V g⁻¹ = (repMatrix V g)ᴴ := by
  rw [repMatrix,map_inv]; rfl
def joint (p : Fin J.count) (g : G) := (conjRep (J.rep p) g).kronecker (repMatrix U g)
lemma eqinv (p : Fin J.count) (g : G) : joint J p g⁻¹ = (joint J p g)ᴴ := by
  have e : conjRep (J.rep p) g⁻¹ = (conjRep (J.rep p) g)ᴴ := by
    ext i j; simp [conjRep,inverse]
  simp only [joint,e,inverse,Matrix.kronecker,Matrix.conjTranspose_kronecker]
lemma intertwinesP (p : Fin J.count) (g : G)
    (hv : (relationalIsometry J p)ᴴ * relationalIsometry J p = 1) :
    joint J p g * (relationalIsometry J p * (relationalIsometry J p)ᴴ) =
    (relationalIsometry J p * (relationalIsometry J p)ᴴ) * joint J p g := by
  let V := relationalIsometry J p
  let P := V * Vᴴ
  have e (t : G) : P * (joint J p t * P) = joint J p t * P := by
    have eq : joint J p t * V = V * sectorRight J p t := (cov J p t).symm
    have hx : Vᴴ * V = 1 := hv
    unfold P
    rw [← Matrix.mul_assoc (joint J p t),eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc V Vᴴ V,hx,Matrix.mul_one]
  have h := congrArg Matrix.conjTranspose (e g⁻¹)
  have hp : Pᴴ = P := by simp [P]
  simp only [eqinv,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hp,Matrix.mul_assoc] at h
  exact (e g).symm.trans h
lemma full (hs : 0 < s) (p : Fin J.count)
    (hv : (relationalIsometry J p)ᴴ * relationalIsometry J p = 1)
    (M : Matrix (Fin (J.dim p)) (Fin (J.dim p)) ℂ)
    (hm : relationalIsometry J p * (relationalIsometry J p)ᴴ =
      M.kronecker (1 : Matrix (Fin s) (Fin s) ℂ)) :
    relationalIsometry J p * (relationalIsometry J p)ᴴ = 1 := by
  have hm' (g : G) : conjRep (J.rep p) g * M = M * conjRep (J.rep p) g := by
    have h := intertwinesP J p g hv
    rw [hm,joint] at h
    have e := congrArg (fun A => A * ((1 : Matrix (Fin (J.dim p)) (Fin (J.dim p)) ℂ).kronecker (repMatrix U g)ᴴ)) h
    simp only [Matrix.kronecker,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      show repMatrix U g * (repMatrix U g)ᴴ = 1 from (U.hom g).property.2] at e
    ext i j
    let o : Fin s := ⟨0,hs⟩
    simpa [Matrix.kroneckerMap_apply] using congrArg (fun A => A (i,o) (j,o)) e
  let N := Matrix.of fun i j => conj (M i j)
  have hn (g : G) : repMatrix (J.rep p) g * N = N * repMatrix (J.rep p) g := by
    ext i j
    have h := congrArg (fun A => conj (A i j)) (hm' g)
    simpa [N,conjRep,Matrix.mul_apply,map_sum] using h
  obtain ⟨z,hz⟩ := scalar _ (J.irreducible p) N hn
  have he : M = conj z • (1 : Matrix (Fin (J.dim p)) (Fin (J.dim p)) ℂ) := by
    ext i j
    simpa [N,Matrix.one_apply,apply_ite (starRingEnd ℂ)] using congrArg (fun A => conj (A i j)) hz
  rw [he,Matrix.kronecker,Matrix.smul_kronecker,Matrix.one_kronecker_one] at hm
  have e := congrArg (fun A => (relationalIsometry J p)ᴴ * A * relationalIsometry J p) hm
  simp only [← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one] at e
  let i : Fin (J.mult p) := ⟨0,J.mult_pos p⟩
  have he' : (1:ℂ) = conj z := by simpa using congrArg (fun A => A i i) e
  rw [hm,← he',one_smul]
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
    (∀ rho, IsDensityMatrix rho → canonicalEncoding mu C U rho =
      ∑ q, J.basis q *
        (((J.dim q : ℂ)⁻¹ • (1 : Matrix (Fin (J.dim q)) (Fin (J.dim q)) ℂ)).kronecker
          (relationalEncoding J q rho)) * (J.basis q)ᴴ) ∧
    (∀ q,
      (relationalIsometry J q)ᴴ * relationalIsometry J q = 1 ∧
      relationalIsometry J q * (relationalIsometry J q)ᴴ = reciprocalProjector mu J q ∧
      Set.range (Matrix.mulVec (relationalIsometry J q)) =
        {v | Matrix.mulVec (reciprocalProjector mu J q) v = v} ∧
      (Function.Surjective (Matrix.mulVec (relationalIsometry J q)) ↔
        reciprocalProjector mu J q = 1) ∧
      (∀ h, relationalIsometry J q * sectorRight J q h =
        (Matrix.kronecker (Matrix.of fun a b => conj (repMatrix (J.rep q) h a b)) (repMatrix U h)) *
          relationalIsometry J q) ∧
      (∀ rho, IsDensityMatrix rho →
        sectorBlock J q (canonicalEncoding mu C U rho) = relationalEncoding J q rho ∧
        relationalEncoding J q rho = ((J.dim q : ℂ) / tokenDimension C) •
          ((relationalIsometry J q)ᴴ *
            ((1 : Matrix (Fin (J.dim q)) (Fin (J.dim q)) ℂ).kronecker rho) *
              relationalIsometry J q)) ∧
      (reciprocalProjector mu J q = 1 → ∀ rho, IsDensityMatrix rho →
        relationalRecovery J q (relationalEncoding J q rho) =
          ((J.dim q : ℂ) ^ 2 / tokenDimension C) • rho) ∧
      (reciprocalProjector mu J q ≠ 1 →
        ∀ D : Superop (Fin (J.mult q)) (Fin s), IsChannel D →
          ∃ rho, IsDensityMatrix rho ∧ D (relationalEncoding J q rho) ≠
            (((J.dim q * J.mult q : ℕ) : ℂ) /
              ((tokenDimension C : ℂ) * (s : ℂ))) • rho)) := by
  refine ⟨fun X _ => TokenProof.encoded mu J X,?_⟩
  intro q
  have hv := TokenProof.iso mu J hLie hs q
  have hp := TokenProof.projector mu J q
  let V := relationalIsometry J q
  let P := reciprocalProjector mu J q
  have e : P * V = V := by
    unfold P V
    rw [← hp,Matrix.mul_assoc,hv,Matrix.mul_one]
  have range : Set.range (Matrix.mulVec V) = {v | Matrix.mulVec P v = v} := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      change P *ᵥ (V *ᵥ x) = V *ᵥ x
      rw [Matrix.mulVec_mulVec,e]
    · intro h
      refine ⟨Vᴴ *ᵥ v,?_⟩
      rw [Matrix.mulVec_mulVec]
      change V * Vᴴ = P at hp
      rw [hp]
      exact h
  refine ⟨hv,hp,range,?_,TokenProof.cov J q,fun X _ =>
    ⟨TokenProof.extracted mu J q X,TokenProof.formula J q X⟩,
    fun h X _ => TokenProof.ident mu J q h X,?_⟩
  · constructor
    · intro h
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      obtain ⟨x,rfl⟩ := h v
      rw [Matrix.one_mulVec,Matrix.mulVec_mulVec]
      exact congrArg (fun A => A *ᵥ x) e
    · intro h v
      change v ∈ Set.range (Matrix.mulVec V)
      rw [range]
      change reciprocalProjector mu J q *ᵥ v = v
      rw [h,Matrix.one_mulVec]
  · intro bad D hd
    by_contra! h
    have hc : (J.dim q:ℂ) / tokenDimension C ≠ 0 :=
      div_ne_zero (by exact_mod_cast (J.dim_pos q).ne') (TokenProof.positive C)
    simp_rw [TokenProof.formula] at h
    obtain ⟨M,hm⟩ := TokenProof.forced hs (relationalIsometry J q) _ _ hc D hd h
    exact bad (hp.symm.trans (TokenProof.full J hs q hv M hm))

end GeneralResults
end
