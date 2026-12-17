-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P39.orbit_projector
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T17:35:58.261491+00:00
-- url     : https://prove2.me/submissions/32da1ce6-3322-460e-990e-6373d8068080

import Definitions.hex_fc.hex_a1.Def_QAlgorithms_Papers_Independent_Next46_P39
noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Next46.P39

open MeasureTheory

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator Manifold ContDiff

open QAlgorithms.Measurements (DensityPOVM)

open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

attribute [local instance] Classical.propDecidable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixMeasurable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixBorel

variable {G I S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Nonempty S]

namespace OrbitProof
open scoped InnerProductSpace
open Matrix
variable {R : FiniteModel G I S}
abbrev H (A : Type*) := EuclideanSpace ℂ A
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
lemma app (M : Matrix A B ℂ) (N : Matrix B C ℂ) (x : H C) :
    toEuclideanLin (M*N) x = toEuclideanLin M (toEuclideanLin N x) := by
  simp only [toEuclideanLin_apply,WithLp.ofLp_toLp,mulVec_mulVec]
lemma ident (x : H A) : toEuclideanLin (1 : Matrix A A ℂ) x = x := by
  simp [toEuclideanLin_apply]
def inc (A : Type*) [DecidableEq A] (v : H B) : Matrix (A × B) A ℂ :=
  Matrix.of fun p i => if p.1 = i then v p.2 else 0
lemma inc_act (v : H B) (w : H A) :
    toEuclideanLin (inc A v) w = tensorVec w v := by
  ext ⟨i,j⟩
  simp [toEuclideanLin_apply,mulVec,dotProduct,inc,tensorVec,ite_mul,mul_comm]
lemma inc_pair (v w : H B) :
    (inc A v)ᴴ * inc A w = ⟪v,w⟫_ℂ • (1 : Matrix A A ℂ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [inc,mul_apply,Fintype.sum_prod_type,ite_mul,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct,mul_comm]
  · simp [inc,mul_apply,Fintype.sum_prod_type,ite_mul,one_apply,h,Ne.symm h]
lemma inc_proj (v : H B) :
    inc A v * (inc A v)ᴴ = (1 : Matrix A A ℂ).kronecker (pureDensity v) := by
  ext ⟨i,j⟩ ⟨l,m⟩
  by_cases h : i=l <;> simp [inc,mul_apply,ite_mul,one_apply,kroneckerMap_apply,pureDensity,h,eq_comm]
lemma inc_rep (v : H B) (M : Matrix A A ℂ) :
    (M.kronecker (1 : Matrix B B ℂ)) * inc A v = inc A v * M := by
  ext ⟨i,j⟩ l
  simp [inc,mul_apply,ite_mul,mul_ite,Fintype.sum_prod_type,one_apply,kroneckerMap_apply,mul_comm]

variable (D : SchmidtInput R)
abbrev U (R : FiniteModel G I S) (g : G) := (R.U g : Matrix I I ℂ)
abbrev V (R : FiniteModel G I S) (s : S) (g : G) := (R.rep s g : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ)
def J (s : S) (t : Fin (D.r s)) := R.embed s * inc (Fin (R.d s)) (D.right s t)
def wt (s : S) (t : Fin (D.r s)) := D.c s * (Real.sqrt (D.lam s t) : ℂ)
lemma nz (s : S) (t : Fin (D.r s)) : wt D s t ≠ 0 := by
  have hc : D.c s ≠ 0 := fun h => (Nat.ne_of_gt (Nat.zero_lt_of_lt t.isLt)) ((D.absent s).mpr h)
  exact mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (D.lam_pos s t)).ne')
lemma jt (s : S) (t : Fin (D.r s)) (g : G) :
    U R g * J D s t = J D s t * V R s g := by
  unfold J U V
  rw [← Matrix.mul_assoc,R.intertwines,Matrix.mul_assoc,inc_rep,Matrix.mul_assoc]
lemma iso (s : S) (t u : Fin (D.r s)) :
    (J D s t)ᴴ * J D s u = (if t=u then (1:ℂ) else 0) • 1 := by
  unfold J
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (R.embed s)ᴴ,
    R.embed_isometry,Matrix.one_mul,inc_pair,orthonormal_iff_ite.mp (D.right_orthonormal s)]
lemma different {s b : S} (h : s ≠ b) (t : Fin (D.r s)) (u : Fin (D.r b)) :
    (J D s t)ᴴ * J D b u = 0 := by
  unfold J
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (R.embed s)ᴴ,
    R.embed_orthogonal s b h,Matrix.zero_mul,Matrix.mul_zero]
lemma vec :
    D.vector = ∑ s, ∑ t, wt D s t • toEuclideanLin (J D s t) (D.left s t) := by
  unfold SchmidtInput.vector
  refine Finset.sum_congr rfl fun s _ => ?_
  change D.c s • toEuclideanLin (R.embed s) (D.block s) = _
  simp only [SchmidtInput.block,map_sum,map_smul,Finset.smul_sum,smul_smul,J,app,inc_act,wt]
lemma proj :
    D.projector = ∑ s, ∑ t, J D s t * (J D s t)ᴴ := by
  unfold SchmidtInput.projector
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : (1 : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ).kronecker (∑ t, pureDensity (D.right s t)) =
      ∑ t, (1 : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ).kronecker (pureDensity (D.right s t)) := by
    ext; simp [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [e,Matrix.mul_sum]
  erw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [J,conjTranspose_mul,← inc_proj,Matrix.mul_assoc]

lemma dual (s : S) (t : Fin (D.r s)) (g : G) :
    V R s g * (J D s t)ᴴ = (J D s t)ᴴ * U R g := by
  have h := congrArg Matrix.conjTranspose (jt D s t g)
  simp only [conjTranspose_mul] at h
  have e : (U R g)ᴴ * U R g = 1 := (R.U g).property.1
  have f : V R s g * (V R s g)ᴴ = 1 := (R.rep s g).property.2
  calc
    _ = V R s g * ((J D s t)ᴴ * (U R g)ᴴ) * U R g := by simp only [Matrix.mul_assoc,e,Matrix.mul_one]
    _ = _ := by rw [h,← Matrix.mul_assoc,f,Matrix.one_mul]
lemma scalar (R : FiniteModel G I S) (s : S)
    (M : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ) (ha : ∀ g, V R s g * M = M * V R s g) :
    ∃ z : ℂ, M = z • 1 := by
  have : Nonempty (Fin (R.d s)) := ⟨⟨0,R.d_pos s⟩⟩
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  have hv := R.irreducible s (Module.End.eigenspace (Matrix.toLin' M) z) (by
    intro g v h
    rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply] at h ⊢
    change M *ᵥ (V R s g *ᵥ v) = z • (V R s g *ᵥ v)
    rw [Matrix.mulVec_mulVec,← ha,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul])
  refine ⟨z,Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  have ht : v ∈ Module.End.eigenspace (Matrix.toLin' M) z := by
    rw [hv.resolve_left hz]; trivial
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp ht

lemma diag (X : Matrix I I ℂ) (hc : ∀ g, U R g * X = X * U R g)
    (hx : toEuclideanLin X D.vector = D.vector) (s : S) (t : Fin (D.r s)) :
    (J D s t)ᴴ * X * J D s t = 1 := by
  have inter (b : S) (u : Fin (D.r b)) (g : G) :
      V R s g * ((J D s t)ᴴ * X * J D b u) = (J D s t)ᴴ * X * J D b u * V R b g := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,dual,Matrix.mul_assoc _ (U R g),hc]
    simp only [Matrix.mul_assoc,jt]
  obtain ⟨z,hz⟩ := scalar R s _ (inter s t)
  let test := fun (M : Matrix I I ℂ) =>
    ⟪D.left s t,toEuclideanLin ((J D s t)ᴴ * M) D.vector⟫_ℂ
  have aux (M : Matrix I I ℂ) (c : ℂ)
      (comm : ∀ b u g, V R s g * ((J D s t)ᴴ * M * J D b u) =
        (J D s t)ᴴ * M * J D b u * V R b g)
      (e : (J D s t)ᴴ * M * J D s t = c • 1) : test M = wt D s t * c := by
    unfold test
    rw [vec]
    simp only [map_sum,map_smul,inner_sum,inner_smul_right,← app]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single t]
      · simp [e,ident,(D.left_orthonormal s).1 t]
      · intro u _ hu
        obtain ⟨w,hw⟩ := scalar R s _ (comm s u)
        simp [hw,ident,orthonormal_iff_ite.mp (D.left_orthonormal s),Ne.symm hu]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun u _ => by
        rw [R.inequivalent s b (Ne.symm hb) _ (comm b u)]
        simp
    · simp
  have h1 : test 1 = wt D s t * 1 := by
    refine aux _ _ ?_ ?_
    · intro b u g
      rw [Matrix.mul_one,← Matrix.mul_assoc,dual]
      simp only [Matrix.mul_assoc,jt]
    · simp [iso]
  have e : test X = test 1 := by unfold test; rw [app,hx,app,ident]
  rw [aux X z inter hz,h1] at e
  rw [hz,mul_left_cancel₀ (nz D s t) e,one_smul]

abbrev K := cyclicSpan (R := R) D.vector
lemma gen (g : G) : toEuclideanLin (U R g) D.vector ∈ K D :=
  Submodule.subset_span (Set.mem_range_self g)
lemma inv (g : G) (x : H I) (hx : x ∈ K D) : toEuclideanLin (U R g) x ∈ K D := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a,rfl⟩ := h
    have z := gen D (g*a)
    have hn : R.phase g a ≠ 0 := norm_ne_zero_iff.mp (by rw [R.phase_norm]; norm_num)
    have zz := (K D).smul_mem (R.phase g a)⁻¹ z
    rw [show U R (g*a) = R.phase g a • (U R g * U R a) from R.mul_phase g a,
      map_smul,LinearMap.smul_apply,inv_smul_smul₀ hn,app] at zz
    exact zz
  | zero => simp
  | add x y _ _ h k => rw [map_add]; exact (K D).add_mem h k
  | smul a x _ h => rw [map_smul]; exact (K D).smul_mem a h

lemma rev (g : G) (x : H I) (hx : x ∈ K D) : toEuclideanLin (U R g)ᴴ x ∈ K D := by
  have ht : ∀ y ∈ K D, ∃ z ∈ K D, toEuclideanLin (U R g) z = y := by
    let L := (toEuclideanLin (U R g)).restrict (inv D g)
    have hi : Function.Injective L := by
      intro a b h
      apply Subtype.ext
      have e := congrArg (fun v : K D => toEuclideanLin (U R g)ᴴ v.val) h
      change toEuclideanLin (U R g)ᴴ (toEuclideanLin (U R g) a.val) =
        toEuclideanLin (U R g)ᴴ (toEuclideanLin (U R g) b.val) at e
      simpa only [← app,show (U R g)ᴴ * U R g = 1 from (R.U g).property.1,ident] using e
    intro y hy
    obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨y,hy⟩
    exact ⟨z,z.property,congrArg Subtype.val hz⟩
  obtain ⟨z,hz,rfl⟩ := ht x hx
  rw [← app,show (U R g)ᴴ * U R g = 1 from (R.U g).property.1,ident]
  exact hz
lemma self_mem : D.vector ∈ K D := by
  have h := rev D 1 _ (gen D 1)
  rw [← app,show (U R 1)ᴴ * U R 1 = 1 from (R.U 1).property.1,ident] at h
  exact h

def P : Matrix I I ℂ := toEuclideanLin.symm (K D).starProjection.toLinearMap
lemma pact (x : H I) : toEuclideanLin (P D) x = (K D).starProjection x := by
  rw [P,LinearEquiv.apply_symm_apply]; rfl
lemma pc (g : G) : U R g * P D = P D * U R g := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [app,app,pact,pact]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (inv D g _ ((K D).starProjection_apply_mem _))
  intro w hw
  rw [← map_sub,← LinearMap.adjoint_inner_right,← toEuclideanLin_conjTranspose_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero _ _ (rev D g w hw)
lemma inside (s : S) (t : Fin (D.r s)) (x : H (Fin (R.d s))) :
    toEuclideanLin (J D s t) x ∈ K D := by
  have hd := diag D (P D) (pc D) (by rw [pact,Submodule.starProjection_eq_self_iff];exact self_mem D) s t
  let v := toEuclideanLin (J D s t) x
  have hv : (J D s t)ᴴ * J D s t = 1 := by simp [iso]
  have he : ⟪v - (K D).starProjection v,v⟫_ℂ = 0 := by
    change ⟪v - (K D).starProjection v,toEuclideanLin (J D s t) x⟫_ℂ = 0
    rw [← LinearMap.adjoint_inner_left,← toEuclideanLin_conjTranspose_eq_adjoint,map_sub,← pact]
    unfold v
    rw [← app,← app,← app,hv,hd,sub_self,inner_zero_left]
  have hf : ⟪v - (K D).starProjection v,v - (K D).starProjection v⟫_ℂ = 0 := by
    rw [inner_sub_right,he,Submodule.starProjection_inner_eq_zero _ _ ((K D).starProjection_apply_mem _),sub_zero]
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp (inner_self_eq_zero.mp hf)).symm

lemma herm : D.projectorᴴ = D.projector := by
  rw [proj]; simp only [conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]
lemma image (x : H I) : toEuclideanLin D.projector x ∈ K D := by
  rw [proj]
  simp only [map_sum,LinearMap.sum_apply,app]
  exact Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ => inside D s t _
lemma fixJ (s : S) (t : Fin (D.r s)) : D.projector * J D s t = J D s t := by
  rw [proj,Matrix.sum_mul,Finset.sum_eq_single s]
  · rw [Matrix.sum_mul,Finset.sum_eq_single t]
    · rw [Matrix.mul_assoc,iso]; simp
    · intro u _ hu
      rw [Matrix.mul_assoc,iso]; simp [hu]
    · simp
  · intro b _ hb
    rw [Matrix.sum_mul]
    exact Finset.sum_eq_zero fun u _ => by
      rw [Matrix.mul_assoc,different D hb,Matrix.mul_zero]
  · simp
lemma fixes (x : H I) (hx : x ∈ K D) : toEuclideanLin D.projector x = x := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨g,rfl⟩ := h
    change toEuclideanLin D.projector (toEuclideanLin (U R g) D.vector) = toEuclideanLin (U R g) D.vector
    rw [vec]
    simp only [map_sum,map_smul,← app (U R g),jt,← app D.projector,← Matrix.mul_assoc,fixJ]
  | zero => simp
  | add x y _ _ h k => rw [map_add,h,k]
  | smul a x _ h => rw [map_smul,h]
lemma idemp : D.projector * D.projector = D.projector := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [app,fixes D _ (image D x)]
lemma dim : orbitDimension (R:=R) D.vector = ∑ s, R.d s * D.r s := by
  have hp : LinearMap.IsProj (K D) (toEuclideanLin D.projector) := ⟨image D,fixes D⟩
  have h := hp.trace
  rw [toEuclideanLin_eq_toLin,trace_toLin_eq] at h
  have hd : D.projector.trace = ((∑ s, R.d s * D.r s : ℕ) : ℂ) := by
    rw [proj,trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [trace_sum]
    have e (t : Fin (D.r s)) : (J D s t * (J D s t)ᴴ).trace = (R.d s : ℂ) := by
      rw [trace_mul_comm,iso]; simp
    simp [e,mul_comm]
  exact Nat.cast_injective (R:=ℂ) (h.symm.trans hd)
lemma pos : 0 < ∑ s, R.d s * D.r s := by
  obtain ⟨s,hs⟩ : ∃ s, D.c s ≠ 0 := by
    by_contra! h
    have hw := D.weights
    simp [h] at hw
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨s,Finset.mem_univ _,Nat.mul_pos (R.d_pos s) (Nat.pos_of_ne_zero (mt (D.absent s).mp hs))⟩
end OrbitProof
namespace OrbitProof
open Matrix
open scoped InnerProductSpace
variable {R : FiniteModel G I S} (D : SchmidtInput R)
lemma effect (X : Matrix I I ℂ) (g h : G) :
    effectProb (densityOrbit R X h) (densityOrbit R (pureDensity D.vector) g) =
      (⟪toEuclideanLin (U R h)ᴴ (toEuclideanLin (U R g) D.vector),
          toEuclideanLin X (toEuclideanLin (U R h)ᴴ (toEuclideanLin (U R g) D.vector))⟫_ℂ).re := by
  let Y := densityOrbit R X h
  let M := (U R g)ᴴ * Y * U R g
  have e : (Y * densityOrbit R (pureDensity D.vector) g).trace =
      (M * pureDensity D.vector).trace := by
    change (Y * (U R g * pureDensity D.vector * (U R g)ᴴ)).trace = _
    rw [← Matrix.mul_assoc,trace_mul_comm]
    simp only [M,Matrix.mul_assoc]
  unfold effectProb
  rw [e]
  have p : pureDensity D.vector = vecMulVec D.vector.ofLp (star D.vector.ofLp) := rfl
  rw [p, mul_vecMulVec,trace_vecMulVec]
  change (⟪D.vector,toEuclideanLin M D.vector⟫_ℂ).re = _
  change (⟪D.vector,toEuclideanLin ((U R g)ᴴ * (U R h * X * (U R h)ᴴ) * U R g) D.vector⟫_ℂ).re = _
  simp only [app,toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]
lemma compress (X : Matrix I I ℂ) (v : H I) (hv : v ∈ K D) :
    ⟪v,toEuclideanLin (D.projector * X * D.projector) v⟫_ℂ =
    ⟪v,toEuclideanLin X v⟫_ℂ := by
  have ha : LinearMap.adjoint (toEuclideanLin D.projector) = toEuclideanLin D.projector := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint,herm]
  rw [app,app,fixes D v hv,← LinearMap.adjoint_inner_left,ha,fixes D v hv]
end OrbitProof
open OrbitProof

variable (R : FiniteModel G I S)

variable {R}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G]

/-- PDF p.7, Eq.(13) and following paragraph: explicit projector, cyclic span,
minimality, and dependence of all orbit outcome densities only on compression. -/
theorem solution (_finite : FiniteDimensional ℝ E) (_lie : LieGroup 𝓘(ℝ, E) ∞ G)
    (R : FiniteModel G I S) (D : SchmidtInput R) :
    D.projectorᴴ = D.projector ∧ D.projector * D.projector = D.projector ∧
    LinearMap.range (Matrix.toEuclideanLin D.projector) = cyclicSpan (R := R) D.vector ∧
    (∀ K : Submodule ℂ (EuclideanSpace ℂ I), D.vector ∈ K →
      (∀ g v, v ∈ K → QAlgorithms.act (R.U g : Matrix I I ℂ) v ∈ K) →
      cyclicSpan (R := R) D.vector ≤ K) ∧
    (∀ Xi Zeta, IsSeed R Xi → IsSeed R Zeta →
      D.projector * Xi * D.projector = D.projector * Zeta * D.projector →
      ∀ g h, QAlgorithms.effectProb (densityOrbit R Xi h)
          (densityOrbit R (QAlgorithms.pureDensity D.vector) g) =
        QAlgorithms.effectProb (densityOrbit R Zeta h)
          (densityOrbit R (QAlgorithms.pureDensity D.vector) g)) := by
  refine ⟨herm D,idemp D,?_,?_,?_⟩
  · exact le_antisymm (by rintro _ ⟨x,rfl⟩; exact image D x)
      (fun x hx => ⟨x,fixes D x hx⟩)
  · intro L hL h
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact h g _ hL
  · intro X Y _ _ he g h
    rw [effect D X,effect D Y,← compress D X _ (rev D h _ (gen D g)),he,
      compress D Y _ (rev D h _ (gen D g))]

end
