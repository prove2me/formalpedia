-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P29.canonical_effective_channel
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T12:51:48.038991+00:00
-- url     : https://prove2.me/submissions/c54c4dd1-b185-43f1-960d-470fb16b6939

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
lemma cc {d : ℕ} (V : BasedUnitaryRep G d) (i j : Fin d) :
    Continuous fun g => repMatrix V g i j :=
  ((Matrix.entryLinearMap ℂ ℂ i j).continuous_of_finiteDimensional).comp V.continuous_matrix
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
open QAlgorithms.Papers.Independent.Information100.P63 (mixed)
variable {G : Type*} [Group G] [TopologicalSpace G] {s : ℕ}
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [Measure.IsHaarMeasure mu] [IsProbabilityMeasure mu]
variable {C : CanonicalToken G} {U : BasedUnitaryRep G s} (J : JointDecomposition C U)
lemma positive (C : CanonicalToken G) : (tokenDimension C : ℂ) ≠ 0 := by
  have : Nonempty (Fin C.count) := ⟨⟨0,C.count_pos⟩⟩
  have h : 0 < tokenDimension C := Finset.sum_pos (fun q _ => pow_pos (C.dim_pos q) _) Finset.univ_nonempty
  exact_mod_cast h.ne'
def contract {α β : Type} [Fintype β] (A : Matrix α β ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ :=
  { toFun := fun X => A * X * Aᴴ
    map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intros; simp }
lemma cyc {A B : Type} [Fintype A] [Fintype B] (X : Matrix A A ℂ) (V : Matrix A B ℂ)
    (Y : Matrix B B ℂ) :
    (X * (V * Y * Vᴴ)).trace = (Vᴴ * X * V * Y).trace := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]
def pairing {A : Type} [Fintype A] (X : Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] ℂ :=
  { toFun := fun Y => (X * Y).trace
    map_add' := by intros; simp [Matrix.mul_add]
    map_smul' := by intros; simp }
lemma glob (C : CanonicalToken G) (U : BasedUnitaryRep G s)
    (X : Matrix (Fin s) (Fin s) ℂ) (Y : Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ) :
    (X * canonicalRecovery mu C U Y).trace =
      (tokenDimension C:ℂ) * (Y * canonicalEncoding mu C U X).trace := by
  have h := cont C U
  have hf : Integrable (fun g => orbitKraus C U g * X * (orbitKraus C U g)ᴴ) mu :=
    ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun g => (orbitKraus C U g)ᴴ * Y * orbitKraus C U g) mu :=
    ((h.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul h).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [canonicalRecovery,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  congr 1
  change (pairing X).toContinuousLinearMap _ = (pairing Y).toContinuousLinearMap (canonicalEncoding mu C U X)
  rw [canonicalEncoding,← (pairing X).toContinuousLinearMap.integral_comp_comm hg,
    ← (pairing Y).toContinuousLinearMap.integral_comp_comm hf]
  apply integral_congr_ae
  filter_upwards with g
  change (X * ((orbitKraus C U g)ᴴ * Y * orbitKraus C U g)).trace =
    (Y * (orbitKraus C U g * X * (orbitKraus C U g)ᴴ)).trace
  rw [cyc,Matrix.trace_mul_comm]
end TokenProof
end
noncomputable section
open MeasureTheory QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder
namespace OrbitKraus
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
def gram (K : Matrix B A ℂ) : Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun i j => K i.1 i.2 * conj (K j.1 j.2)
lemma gram_pos (K : Matrix B A ℂ) : 0 ≤ gram K := by
  let L : Matrix (B × A) Unit ℂ := Matrix.of fun p _ => K p.1 p.2
  have e : gram K = L * Lᴴ := by
    ext i j
    simp [Matrix.mul_apply,L,gram]
  rw [e]; exact (Matrix.posSemidef_self_mul_conjTranspose L).nonneg
def evalAt (X : Matrix A A ℂ) :
    Matrix (B × A) (B × A) ℂ →ₗ[ℂ] Matrix B B ℂ :=
  { toFun := fun M => Matrix.of fun i j => ∑ k, ∑ l, M (i,l) (j,k) * X l k
    map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_assoc,Finset.mul_sum] }
lemma applyGram (X : Matrix A A ℂ) (K : Matrix B A ℂ) :
    evalAt X (gram K) = K * X * Kᴴ := by
  ext i j
  simp [evalAt,gram,Matrix.mul_apply,Finset.sum_mul,mul_comm,mul_left_comm,mul_assoc]
lemma decompose (M : Matrix (B × A) (B × A) ℂ) (h : 0 ≤ M) :
    ∃ (n : ℕ) (E : Fin n → Matrix B A ℂ), M = ∑ i, gram (E i) := by
  obtain ⟨L,hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  let e := (Fintype.equivFin (B × A)).symm
  refine ⟨_,fun i => Matrix.of fun b a => conj (L (e i) (b,a)),?_⟩
  change M = Lᴴ * L at hL
  rw [hL]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.mul_apply,Matrix.sum_apply,gram]
  exact (Equiv.sum_comp e (fun z => conj (L z (i,x)) * L z (j,y))).symm
variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (mu : Measure G) [IsProbabilityMeasure mu]
lemma continuousKraus (K : G → Matrix B A ℂ) (hK : Continuous K)
    (ht : ∀ X : Matrix A A ℂ, (∫ g, K g * X * (K g)ᴴ ∂mu).trace = X.trace) :
    IsChannel (ι:=A) (κ:=B) (fun X => ∫ g, K g * X * (K g)ᴴ ∂mu) := by
  have hc : Continuous (fun g => gram (K g)) := by
    have h (i : B) (j : A) : Continuous fun g => K g i j :=
      (Matrix.entryLinearMap ℂ ℂ i j).continuous_of_finiteDimensional.comp hK
    exact continuous_matrix fun i j => (h i.1 i.2).mul (h j.1 j.2).star
  have hi := hc.integrable_of_hasCompactSupport (μ:=mu) (HasCompactSupport.of_compactSpace _)
  have hp : 0 ≤ ∫ g, gram (K g) ∂mu := integral_nonneg fun g => gram_pos _
  obtain ⟨n,E,hE⟩ := decompose _ hp
  have he (X : Matrix A A ℂ) : (∫ g, K g * X * (K g)ᴴ ∂mu) = krausApply E X := by
    have hz := (evalAt (B:=B) X).toContinuousLinearMap.integral_comp_comm hi
    rw [hE,map_sum] at hz
    change (∫ g, evalAt X (gram (K g)) ∂mu) = ∑ i, evalAt X (gram (E i)) at hz
    simp_rw [applyGram] at hz
    exact hz
  refine ⟨n,E,?_,he⟩
  have h (X : Matrix A A ℂ) : ((∑ i, (E i)ᴴ * E i) * X).trace = X.trace := by
    have hx := ht X
    rw [he,krausApply,Matrix.trace_sum] at hx
    rw [Matrix.sum_mul,Matrix.trace_sum,← hx]
    exact Finset.sum_congr rfl fun i _ => (Matrix.trace_mul_cycle _ _ _).symm
  unfold IsKrausFamily
  ext i j
  have h' := h (Matrix.single j i 1)
  rw [Matrix.trace_mul_comm] at h'
  simpa [Matrix.trace,Matrix.diag,Matrix.single_apply,Matrix.mul_apply,Matrix.one_apply,ite_and,eq_comm] using h'
end OrbitKraus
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
variable (C U)
lemma first (a : TokenIndex C) : tokenOrbit C 1 a = canonicalKet C a := by
  obtain ⟨r,i,j⟩ := a
  rw [row,show repMatrix (C.rep r) 1 = 1 by rw [repMatrix,map_one]; rfl]
  simp [canonicalKet,Matrix.one_apply]
lemma normalized (g : G) : (∑ a, conj (tokenOrbit C g a) * tokenOrbit C g a) = 1 := by
  have e := overlap_eq C 1 g
  rw [overlap,one_mul] at e
  rw [e]
  apply mul_left_cancel₀ (positive C)
  rw [Finset.mul_sum,mul_one]
  conv_rhs => rw [tokenDimension,Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show repMatrix (C.rep r) 1 = 1 by rw [repMatrix,map_one]; rfl,Matrix.trace_one,Fintype.card_fin,
    sq,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
  push_cast
  have h := positive C
  field_simp
lemma state : IsState (canonicalKet C) := by
  have e := normalized C 1
  simp_rw [first] at e
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (canonicalKet C)
  rw [PiLp.inner_apply] at h
  simp only [RCLike.inner_apply,mul_comm,← starRingEnd_apply] at h
  simp only [mul_comm] at e
  rw [e] at h
  have hr : ‖canonicalKet C‖ ^ 2 = (1:ℝ) := by
    apply Complex.ofReal_injective
    simpa using h.symm
  unfold IsState
  nlinarith [norm_nonneg (canonicalKet C)]
lemma classfn (g h : G) : overlap C (h*g*h⁻¹) 1 = overlap C g 1 := by
  rw [overlap_eq,overlap_eq]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mult,mult,Matrix.trace_mul_cycle,← mult,inv_mul_cancel,
    show repMatrix (C.rep q) 1 = 1 by rw [repMatrix,map_one]; rfl,Matrix.one_mul]
lemma inner (g h : G) :
    (∑ a, conj (tokenOrbit C h a) * tokenOrbit C g a) = overlap C (h⁻¹*g) 1 := by
  have he : overlap C (g*h⁻¹) h = overlap C (g*h⁻¹) 1 := by rw [overlap_eq,overlap_eq]
  rw [← classfn C (h⁻¹*g) h,mul_inv_cancel_left,← he,overlap,inv_mul_cancel_right]
lemma kk (g h : G) : (orbitKraus C U h)ᴴ * orbitKraus C U g =
    (∑ a, conj (tokenOrbit C h a) * tokenOrbit C g a) • repMatrix U (h⁻¹*g) := by
  rw [mult,inverse]
  ext i j
  simp only [orbitKraus,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.smul_apply,smul_eq_mul,star_mul,starRingEnd_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring
lemma eint (X : Matrix (Fin s) (Fin s) ℂ) : Integrable
    (fun g => orbitKraus C U g * X * (orbitKraus C U g)ᴴ) mu := by
  have h := cont C U
  exact ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
lemma tp (X : Matrix (Fin s) (Fin s) ℂ) : (canonicalEncoding mu C U X).trace = X.trace := by
  let L := (Matrix.traceLinearMap (TokenIndex C × Fin s) ℂ ℂ).toContinuousLinearMap
  change L (canonicalEncoding mu C U X) = _
  rw [canonicalEncoding,← L.integral_comp_comm (eint mu C U X)]
  have e (g : G) : L (orbitKraus C U g * X * (orbitKraus C U g)ᴴ) = X.trace := by
    change Matrix.trace (orbitKraus C U g * X * (orbitKraus C U g)ᴴ) = _
    rw [Matrix.trace_mul_cycle,kk,normalized,one_smul,inv_mul_cancel,
      show repMatrix U 1 = 1 by rw [repMatrix,map_one]; rfl,Matrix.one_mul]
  simp_rw [e]; simp
lemma unital (hLie : HasLieStructure G) (hs : 0 < s) :
    canonicalEncoding mu C U 1 = (tokenDimension C:ℂ)⁻¹ • 1 := by
  have he := mixed_preserves mu hLie C hs U
  have sn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [mixed,Fintype.card_fin,Matrix.kronecker,Matrix.smul_kronecker,Matrix.kronecker_smul,
    Matrix.one_kronecker_one,canonicalEncoding] at he
  simp_rw [Matrix.mul_smul,Matrix.smul_mul,integral_smul] at he
  rw [smul_comm] at he
  exact smul_right_injective _ (inv_ne_zero sn) he
lemma rtp (hLie : HasLieStructure G) (hs : 0 < s)
    (Y : Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ) :
    (canonicalRecovery mu C U Y).trace = Y.trace := by
  have e := glob mu C U 1 Y
  rw [Matrix.one_mul,unital mu C U hLie hs,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,
    smul_eq_mul,mul_inv_cancel_left₀ (positive C)] at e
  exact e
lemma adjoint (X : Matrix (Fin s) (Fin s) ℂ)
    (Y : Matrix (TokenIndex C × Fin s) (TokenIndex C × Fin s) ℂ) :
    (Xᴴ * canonicalRecovery mu C U Y).trace =
    (tokenDimension C : ℂ) * ((canonicalEncoding mu C U X)ᴴ * Y).trace := by
  have e : canonicalEncoding mu C U Xᴴ = (canonicalEncoding mu C U X)ᴴ := by
    ext i j
    rw [canonicalEncoding,entry mu (eint mu C U Xᴴ),Matrix.conjTranspose_apply,canonicalEncoding,
      entry mu (eint mu C U X)]
    change _ = conj _
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with g
    change _ = ((orbitKraus C U g * X * (orbitKraus C U g)ᴴ)ᴴ) i j
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [glob,e,Matrix.trace_mul_comm Y]
lemma recoveryChannel (hLie : HasLieStructure G) (hs : 0 < s) :
    IsChannel (canonicalRecovery mu C U) := by
  let K := fun g => (Real.sqrt (tokenDimension C) : ℂ) • (orbitKraus C U g)ᴴ
  have e : canonicalRecovery mu C U = fun Y => ∫ g, K g * Y * (K g)ᴴ ∂mu := by
    funext Y
    rw [canonicalRecovery,← integral_smul]
    apply integral_congr_ae
    filter_upwards with g
    have hz (z : ℝ) : star (z : ℂ) * (z : ℂ) = ↑(z*z) := by simp
    simp only [K,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,hz,Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rw [e]
  refine OrbitKraus.continuousKraus mu K ((continuous_const (y:=(Real.sqrt (tokenDimension C) : ℂ))).smul (cont C U).matrix_conjTranspose) ?_
  intro X
  have t := rtp mu C U hLie hs X
  rw [e] at t; exact t
lemma weight (g : G) : overlapWeight C g =
    (tokenDimension C : ℝ) * Complex.normSq (overlap C g 1) := by
  simp [overlapWeight,overlap,first]
lemma central (g h : G) : overlapWeight C (h*g*h⁻¹) = overlapWeight C g := by
  rw [weight,weight,classfn]
lemma outcome (h : G) (X : Matrix (Fin s) (Fin s) ℂ) :
    (tokenDimension C : ℂ) • (∫ g,
        (Complex.normSq (∑ a, conj (tokenOrbit C h a) * tokenOrbit C g a) : ℂ) •
          conjSuperop (repMatrix U (h⁻¹ * g)) X ∂mu) =
        effectiveChannel mu C U X := by
  rw [← integral_smul]
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ:=mu)
    (fun g => (overlapWeight C g:ℂ) • conjSuperop (repMatrix U g) X) h⁻¹)
  apply integral_congr_ae
  filter_upwards with g
  rw [inner,weight,Complex.ofReal_mul,Complex.ofReal_natCast,smul_smul]
lemma entire (X : Matrix (Fin s) (Fin s) ℂ) :
    canonicalRecovery mu C U (canonicalEncoding mu C U X) = effectiveChannel mu C U X := by
  have e (h : G) : (tokenDimension C:ℂ) •
      ((orbitKraus C U h)ᴴ * canonicalEncoding mu C U X * orbitKraus C U h) =
        effectiveChannel mu C U X := by
    let L := (contract (orbitKraus C U h)ᴴ).toContinuousLinearMap
    have t : (orbitKraus C U h)ᴴ * canonicalEncoding mu C U X * orbitKraus C U h =
        L (canonicalEncoding mu C U X) := by
      change _ = (orbitKraus C U h)ᴴ * canonicalEncoding mu C U X * ((orbitKraus C U h)ᴴ)ᴴ
      rw [Matrix.conjTranspose_conjTranspose]
    rw [t,canonicalEncoding,← L.integral_comp_comm (eint mu C U X),← outcome mu C U h X]
    congr 1
    apply integral_congr_ae
    filter_upwards with g
    have a : L (orbitKraus C U g * X * (orbitKraus C U g)ᴴ) =
        conjSuperop ((orbitKraus C U h)ᴴ * orbitKraus C U g) X := by
      change (orbitKraus C U h)ᴴ * (orbitKraus C U g * X * (orbitKraus C U g)ᴴ) * ((orbitKraus C U h)ᴴ)ᴴ = _
      simp only [conjSuperop,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [a,kk,conjSuperop,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,← Complex.mul_conj]
    rfl
  rw [canonicalRecovery,← integral_smul]
  simp_rw [e]
  simp
include U in
lemma normw (hLie : HasLieStructure G) (hs : 0 < s) : (∫ g, overlapWeight C g ∂mu) = 1 := by
  have h := rtp mu C U hLie hs (canonicalEncoding mu C U 1)
  rw [tp,entire,effectiveChannel] at h
  have e (g : G) : conjSuperop (repMatrix U g) 1 = 1 := by
    rw [conjSuperop,Matrix.mul_one]; exact (U.hom g).property.2
  simp_rw [e] at h
  rw [integral_smul_const,integral_complex_ofReal,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin] at h
  have sn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  exact mul_right_cancel₀ sn (h.trans (one_mul _).symm)
lemma covariant (h : G) (X : Matrix (Fin s) (Fin s) ℂ) :
    effectiveChannel mu C U (conjSuperop (repMatrix U h) X) =
        conjSuperop (repMatrix U h) (effectiveChannel mu C U X) := by
  haveI : Measure.IsMulRightInvariant mu := by
    constructor
    intro g
    haveI : IsProbabilityMeasure (Measure.map (· * g) mu) :=
      Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  let f := fun g => (overlapWeight C g : ℂ) • conjSuperop (repMatrix U g) X
  have hw : Continuous (fun g => (overlapWeight C g:ℂ)) := by
    simp only [weight,overlap_eq]
    have hc (q) : Continuous (fun g => (repMatrix (C.rep q) g).trace) :=
      continuous_finsetSum _ fun a _ => cc _ a a
    apply Complex.continuous_ofReal.comp
    apply Continuous.mul continuous_const
    apply Complex.continuous_normSq.comp
    apply continuous_finsetSum
    intro q _
    exact continuous_const.mul (hc q)
  have hu := U.continuous_matrix
  have hf : Integrable f mu := (hw.smul ((hu.matrix_mul continuous_const).matrix_mul
    hu.matrix_conjTranspose)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L := (contract (repMatrix U h)).toContinuousLinearMap
  let F := fun g => (overlapWeight C g:ℂ) • conjSuperop (repMatrix U g) (conjSuperop (repMatrix U h) X)
  change (∫ g, F g ∂mu) = L (∫ g, f g ∂mu)
  rw [← L.integral_comp_comm hf,← integral_mul_right_eq_self (μ:=mu) F h⁻¹,
    ← integral_mul_left_eq_self (μ:=mu) (fun g => F (g*h⁻¹)) h]
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul]
  change (overlapWeight C (h*g*h⁻¹) : ℂ) • _ =
    (overlapWeight C g:ℂ) • (repMatrix U h * conjSuperop (repMatrix U g) X * (repMatrix U h)ᴴ)
  have a : repMatrix U (h*g*h⁻¹) * repMatrix U h = repMatrix U h * repMatrix U g := by
    rw [← mult,inv_mul_cancel_right,mult]
  rw [central]
  congr 1
  calc
    _ = conjSuperop (repMatrix U (h*g*h⁻¹) * repMatrix U h) X := by
      simp only [conjSuperop,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [a]; simp only [conjSuperop,Matrix.conjTranspose_mul,Matrix.mul_assoc]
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
    (C : CanonicalToken G) {s : ℕ} (hs : 0 < s) (U : BasedUnitaryRep G s) :
    IsState (canonicalKet C) ∧
    IsChannel (canonicalEncoding mu C U) ∧ IsChannel (canonicalRecovery mu C U) ∧
    (∀ A B, (Aᴴ * canonicalRecovery mu C U B).trace =
      (tokenDimension C : ℂ) * ((canonicalEncoding mu C U A)ᴴ * B).trace) ∧
    (∫ g, overlapWeight C g ∂mu) = 1 ∧
    (∀ g h, overlapWeight C (h * g * h⁻¹) = overlapWeight C g) ∧
    (∀ h rho, IsDensityMatrix rho →
      effectiveChannel mu C U (conjSuperop (repMatrix U h) rho) =
        conjSuperop (repMatrix U h) (effectiveChannel mu C U rho)) ∧
    (∀ outcome rho, IsDensityMatrix rho →
      (tokenDimension C : ℂ) • (∫ g,
        (Complex.normSq (∑ a, conj (tokenOrbit C outcome a) * tokenOrbit C g a) : ℂ) •
          conjSuperop (repMatrix U (outcome⁻¹ * g)) rho ∂mu) =
        effectiveChannel mu C U rho) ∧
    (∀ rho, IsDensityMatrix rho →
      canonicalRecovery mu C U (canonicalEncoding mu C U rho) = effectiveChannel mu C U rho) := by
  refine ⟨TokenProof.state C, OrbitKraus.continuousKraus mu (orbitKraus C U) (TokenProof.cont C U)
    (TokenProof.tp mu C U), TokenProof.recoveryChannel mu C U hLie hs,
    TokenProof.adjoint mu C U,TokenProof.normw mu C U hLie hs,TokenProof.central C,
    fun h X _ => TokenProof.covariant mu C U h X,fun h X _ => TokenProof.outcome mu C U h X,
    fun X _ => TokenProof.entire mu C U X⟩

end GeneralResults
end
