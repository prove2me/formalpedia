-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P56.product_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T19:43:35.164698+00:00
-- url     : https://prove2.me/submissions/da0ba416-0d83-44af-b662-99fd74bca318

import Definitions.hex_da.hex_b1.Def_QAlgorithms_Papers_Independent_Information100_P56
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Information100.P56
open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] Classical.propDecidable

namespace WireProof
open Matrix
variable {G X Y B E : Type*} [Group G] [Fintype G] [Fintype X] [Fintype Y]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
def laws (X : Type*) [Fintype X] : Set (X → ℝ) := {p | IsLaw p}
lemma compactLaws (X : Type*) [Fintype X] : IsCompact (laws X) := by
  exact isCompact_stdSimplex ℝ X
lemma uni [Nonempty X] : IsLaw (uniform (X:=X)) := by
  refine ⟨fun x => by unfold uniform; positivity,?_⟩
  simp [uniform, nsmul_eq_mul, Fintype.card_ne_zero]
lemma nonemptyLaws (X : Type*) [Fintype X] [Nonempty X] : (laws X).Nonempty := ⟨_,uni⟩

def mix (p : Y → ℝ) (q : Y → X → ℝ) : X → ℝ := fun x => ∑ y, p y * q y x
lemma mixLaw {p : Y → ℝ} {q : Y → X → ℝ} (hp : IsLaw p) (hq : ∀ y, IsLaw (q y)) :
    IsLaw (mix p q) := by
  refine ⟨fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hp.1 y) ((hq y).1 x),?_⟩
  unfold mix
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,show ∀ y, ∑ x, q y x = 1 from fun y => (hq y).2,mul_one]
  exact hp.2
lemma mixAvg (W : X → Matrix B B ℂ) (p : Y → ℝ) (q : Y → X → ℝ) :
    average (fun y => average W (q y)) p = average W (mix p q) := by
  simp only [average,mix,Finset.smul_sum,smul_smul,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]
  rw [Finset.sum_comm]
variable (W : X → Matrix B B ℂ) (Z : X → Matrix E E ℂ)
lemma enc (A : Encoder X) : encoderValue W Z A =
    delta W Z (mix A.outer A.conditional) - ∑ i, A.outer i * delta W Z (A.conditional i) := by
  simp only [encoderValue,holevo,delta,mixAvg,mul_sub,Finset.sum_sub_distrib]
  ring

lemma hermAvg (h : ∀ x, IsDensityMatrix (W x)) (p : X → ℝ) :
    IsSelfAdjoint (average W p) := by
  change (average W p)ᴴ = average W p
  simp only [average,conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    show ∀ x, (W x)ᴴ = W x from fun x => (h x).1.1]

lemma contEnt (h : ∀ x, IsDensityMatrix (W x)) :
    Continuous (fun p => entropy (average W p)) := by
  have a : Continuous (average W) := by unfold average; fun_prop
  have c := ContinuousOn.cfc_of_mem_nhdsSet (s:=Set.univ) (fun x : ℝ => x * Real.log x)
    (by simp) (a.continuousOn (s:=Set.univ)) (fun x _ => hermAvg W h x)
    Real.continuous_mul_log.continuousOn
  have tr : Continuous (Matrix.trace (n:=B) (R:=ℂ)) :=
    (Matrix.traceLinearMap B ℂ ℂ).continuous_of_finiteDimensional
  exact (Complex.continuous_re.comp (tr.comp (continuousOn_univ.mp c))).neg
lemma contD (h : IsWiretap W Z) : Continuous (delta W Z) :=
  (contEnt W h.1).sub (contEnt Z h.2)

lemma meanLB {p : Y → ℝ} (hp : IsLaw p) (f : Y → ℝ) (a : ℝ) (ha : ∀ y, a ≤ f y) :
    a ≤ ∑ y, p y * f y := by
  calc
    a = ∑ y, p y * a := by rw [← Finset.sum_mul,hp.2,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hp.1 i)
lemma encUB (lo hi : ℝ) (hl : ∀ p, IsLaw p → lo ≤ delta W Z p)
    (hh : ∀ p, IsLaw p → delta W Z p ≤ hi) (A : Encoder X) :
    encoderValue W Z A ≤ hi-lo := by
  rw [enc]
  exact sub_le_sub (hh _ (mixLaw A.outer_law A.conditional_law))
    (meanLB A.outer_law _ _ fun i => hl _ (A.conditional_law i))
lemma encLe [Nonempty X] (h : IsWiretap W Z) (A : Encoder X) :
    encoderValue W Z A ≤ privateInfo W Z := by
  obtain ⟨l,_,hl⟩ := (compactLaws X).exists_isMinOn (nonemptyLaws X) (contD W Z h).continuousOn
  obtain ⟨u,_,hu⟩ := (compactLaws X).exists_isMaxOn (nonemptyLaws X) (contD W Z h).continuousOn
  apply le_csSup _ (Set.mem_range_self A)
  refine ⟨delta W Z u - delta W Z l,?_⟩
  rintro _ ⟨D,rfl⟩
  exact encUB W Z _ _ (fun _ hp => hl hp) (fun _ hp => hu hp) D
variable {n : ℕ}
def lawProd (p : Fin n → X → ℝ) (x : Fin n → X) := ∏ i, p i (x i)
lemma prodLaw (p : Fin n → X → ℝ) (h : ∀ i, IsLaw (p i)) : IsLaw (lawProd p) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => (h i).1 _,?_⟩
  unfold lawProd
  rw [← Fintype.prod_sum p]
  simp [show ∀ i, ∑ j, p i j = 1 from fun i => (h i).2]
lemma expSum (p f : Fin n → X → ℝ) (h : ∀ i, ∑ j, p i j = 1) :
    ∑ x, lawProd p x * (∑ i, f i (x i)) = ∑ i, ∑ j, p i j * f i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let g := fun k j => p k j * (if i=k then f k j else 1)
  have eq (x : Fin n → X) : lawProd p x * f i (x i) = ∏ k, g k (x k) := by
    simp only [lawProd,g,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,if_true]
  simp_rw [eq,← Fintype.prod_sum g]
  rw [Finset.prod_eq_single i]
  · simp [g]
  · intro k _ hk
    simp [g,Ne.symm hk,h]
  · simp

def tensor (A : Fin n → Matrix B B ℂ) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
lemma tm (A C : Fin n → Matrix B B ℂ) :
    tensor A * tensor C = tensor (fun i => A i * C i) := by
  ext x y
  simp only [tensor,of_apply,mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]
lemma ts (A : Fin n → Matrix B B ℂ) : (tensor A)ᴴ = tensor (fun i => (A i)ᴴ) := by
  ext x y
  simp [tensor]
lemma tt (A : Fin n → Matrix B B ℂ) : (tensor A).trace = ∏ i, (A i).trace := by
  simp only [trace,diag_apply,tensor,of_apply,Fintype.prod_sum]
def diagR (p : B → ℝ) := diagonal (fun j => (p j:ℂ))
lemma td (p : Fin n → B → ℝ) : tensor (fun i => diagR (p i)) = diagR (lawProd p) := by
  ext x y
  by_cases e : x = y
  · subst y
    simp [diagR,tensor,lawProd]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    rw [diagR,diagonal_apply_ne _ e]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)
lemma to1 : tensor (fun _ : Fin n => (1 : Matrix B B ℂ)) = 1 := by
  simpa [diagR,lawProd,diagonal_one] using td (fun _ : Fin n => fun _ : B => (1:ℝ))
lemma tden (A : Fin n → Matrix B B ℂ) (h : ∀ i, IsDensityMatrix (A i)) :
    IsDensityMatrix (tensor A) := by
  refine ⟨?_,by rw [tt]; simp [show ∀ i, (A i).trace = 1 from fun i => (h i).2]⟩
  choose F hf using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).1.nonneg
  have e : tensor A = (tensor F)ᴴ * tensor F := by
    rw [ts,tm]
    exact congrArg tensor (funext hf)
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

def entR (p : B → ℝ) : ℝ := -(∑ j, p j * Real.log (p j))
lemma entProd (p : Fin n → B → ℝ) (hp : ∀ i, ∑ j, p i j = 1) :
    entR (lawProd p) = ∑ i, entR (p i) := by
  have e (x : Fin n → B) : lawProd p x * Real.log (lawProd p x) =
      lawProd p x * ∑ i, Real.log (p i (x i)) := by
    by_cases h : ∀ i, p i (x i) ≠ 0
    · exact congrArg (lawProd p x * ·) (Real.log_prod (fun i _ => h i))
    push Not at h
    obtain ⟨i,hi⟩ := h
    have z : lawProd p x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [z,zero_mul,zero_mul]
  unfold entR
  simp_rw [e,expSum p (fun i j => Real.log (p i j)) hp,Finset.sum_neg_distrib]

lemma entOfBasis (A U : Matrix B B ℂ) (p : B → ℝ) (h : A.IsHermitian)
    (hu : Uᴴ * U = 1) (uh : U * Uᴴ = 1) (e : A * U = U * diagR p) :
    entropy A = entR p := by
  let V : Matrix B B ℂ := h.eigenvectorUnitary
  let q := h.eigenvalues
  let f := fun x : ℝ => x * Real.log x
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have vh : V * Vᴴ = 1 := h.eigenvectorUnitary.property.2
  have sp : A = V * diagR q * Vᴴ := h.spectral_theorem
  have hh : cfc f A = V * diagR (f ∘ q) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  have eq := congrArg (fun Y => Vᴴ * Y) e
  change Vᴴ * (A * U) = Vᴴ * (U * diagR p) at eq
  rw [sp,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ U] at eq
  have ee : diagR (f ∘ q) * (Vᴴ * U) = (Vᴴ * U) * diagR (f ∘ p) := by
    ext i j
    have hi := congrArg (fun N => N i j) eq
    simp only [diagR,diagonal_mul,mul_diagonal,Function.comp_apply] at hi ⊢
    by_cases hz : (Vᴴ * U) i j = 0
    · simp [hz]
    rw [mul_comm ((Vᴴ * U) i j)] at hi ⊢
    have he : q i = p j := by exact_mod_cast mul_right_cancel₀ hz hi
    rw [he]
  have a : cfc f A * U = U * diagR (f ∘ p) := by
    rw [hh,Matrix.mul_assoc,Matrix.mul_assoc,ee,← Matrix.mul_assoc,← Matrix.mul_assoc,vh,Matrix.one_mul]
  have b : (cfc f A).trace = (diagR (f ∘ p)).trace := by
    calc
      _ = (Uᴴ * (cfc f A) * U).trace := by rw [trace_mul_cycle,uh,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,a,← Matrix.mul_assoc,hu,Matrix.one_mul]
  change -(cfc f A).trace.re = _
  rw [b]
  simp [diagR,entR,f]

def vecs (A : Matrix B B ℂ) (h : IsDensityMatrix A) : Matrix B B ℂ := h.1.1.eigenvectorUnitary
lemma spec (A : Matrix B B ℂ) (h : IsDensityMatrix A) :
    A * vecs A h = vecs A h * diagR h.1.1.eigenvalues := by
  have e : A = vecs A h * diagR h.1.1.eigenvalues * (vecs A h)ᴴ := h.1.1.spectral_theorem
  conv_lhs => lhs; rw [e]
  rw [Matrix.mul_assoc,show (vecs A h)ᴴ * vecs A h = 1 from h.1.1.eigenvectorUnitary.property.1,
    Matrix.mul_one]
lemma tensEnt (A : Fin n → Matrix B B ℂ) (h : ∀ i, IsDensityMatrix (A i)) :
    entropy (tensor A) = ∑ i, entropy (A i) := by
  let p := fun i => (h i).1.1.eigenvalues
  let U := fun i => vecs (A i) (h i)
  have e (i) : (U i)ᴴ * U i = 1 := (h i).1.1.eigenvectorUnitary.property.1
  have d (i) : U i * (U i)ᴴ = 1 := (h i).1.1.eigenvectorUnitary.property.2
  have z (i) : A i * U i = U i * diagR (p i) := spec _ _
  have hp (i) : ∑ j, p i j = 1 := by
    have a := (h i).1.1.trace_eq_sum_eigenvalues.symm.trans (h i).2
    simpa [p] using congrArg Complex.re a
  rw [entOfBasis _ (tensor U) (lawProd p) (tden A h).1.1 (by simp only [ts,tm,e,to1])
    (by simp only [ts,tm,d,to1]) (by rw [← td,tm,tm];simp_rw [z]),entProd p hp]
  exact Finset.sum_congr rfl fun i _ => (entOfBasis _ _ _ (h i).1.1 (e i) (d i) (z i)).symm

lemma avgDen (h : ∀ x, IsDensityMatrix (W x)) (p : X → ℝ) (hp : IsLaw p) :
    IsDensityMatrix (average W p) := by
  constructor
  · apply Matrix.posSemidef_sum
    intro x _
    exact (h x).1.smul (show 0 ≤ (p x:ℂ) by simpa [Complex.nonneg_iff] using hp.1 x)
  · unfold average
    simp only [trace_sum,trace_smul,show ∀ x, (W x).trace=1 from fun x => (h x).2,smul_eq_mul,
      mul_one,← Complex.ofReal_sum,hp.2,Complex.ofReal_one]
lemma tAvg (p : Fin n → X → ℝ) :
    average (productOutput n W) (lawProd p) = tensor (fun i => average W (p i)) := by
  ext a b
  simp only [average,tensor,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    productOutput,lawProd,Complex.ofReal_prod,Fintype.prod_sum,Finset.prod_mul_distrib]
lemma tHolevo (h : ∀ x, IsDensityMatrix (W x)) (p : X → ℝ) (hp : IsLaw p) (n : ℕ) :
    holevo (lawProd (fun _ : Fin n => p)) (productOutput n W) = n * holevo p W := by
  have e (x : Fin n → X) : entropy (productOutput n W x) = ∑ i, entropy (W (x i)) :=
    tensEnt (fun i => W (x i)) (fun i => h _)
  unfold holevo
  rw [tAvg,tensEnt _ (fun _ => avgDen W h p hp)]
  simp_rw [e,expSum (fun _ : Fin n => p) (fun _ x => entropy (W x)) (fun _ => hp.2)]
  simp [nsmul_eq_mul,mul_sub]

def repeated (A : Encoder X) (n : ℕ) : Encoder (Fin n → X) :=
  letI : NeZero A.size := ⟨A.positive.ne'⟩
  let e := (Fintype.equivFin (Fin n → Fin A.size)).symm
  let p := lawProd (fun _ : Fin n => A.outer)
  let hp := prodLaw (fun _ : Fin n => A.outer) (fun _ => A.outer_law)
  { size := Fintype.card (Fin n → Fin A.size)
    positive := Fintype.card_pos
    outer := fun i => p (e i)
    outer_law := ⟨fun i => hp.1 _,(e.sum_comp p).trans hp.2⟩
    conditional := fun i => lawProd (fun j => A.conditional (e i j))
    conditional_law := fun i => prodLaw _ (fun j => A.conditional_law _) }

lemma reindexHolevo {D : Type*} [Fintype D] (e : D ≃ X) (p : X → ℝ) :
    holevo (fun i => p (e i)) (fun i => W (e i)) = holevo p W := by
  unfold holevo average
  rw [e.sum_comp (fun i => (p i:ℂ) • W i),e.sum_comp (fun i => p i * entropy (W i))]
lemma repHolevo (h : ∀ x, IsDensityMatrix (W x)) (A : Encoder X) (n : ℕ) :
    holevo (repeated A n).outer (fun i => average (productOutput n W) ((repeated A n).conditional i)) =
      n * holevo A.outer (fun v => average W (A.conditional v)) := by
  let F := fun v => average W (A.conditional v)
  let e := (Fintype.equivFin (Fin n → Fin A.size)).symm
  let p := lawProd (fun _ : Fin n => A.outer)
  have eq : (fun i => average (productOutput n W) ((repeated A n).conditional i)) =
      (fun i => productOutput n F (e i)) := by
    funext i
    exact tAvg W (fun j => A.conditional (e i j))
  rw [eq]
  exact (reindexHolevo (productOutput n F) e p).trans
    (tHolevo F (fun v => avgDen W h _ (A.conditional_law v)) _ A.outer_law n)
lemma repValue (h : IsWiretap W Z) (A : Encoder X) (n : ℕ) :
    encoderValue (productOutput n W) (productOutput n Z) (repeated A n) =
      n * encoderValue W Z A := by
  unfold encoderValue
  rw [repHolevo W h.1,repHolevo Z h.2,mul_sub]
lemma blockWire (h : IsWiretap W Z) (n : ℕ) : IsWiretap (productOutput n W) (productOutput n Z) :=
  ⟨fun x => tden (fun i => W (x i)) (fun _ => h.1 _),
   fun x => tden (fun i => Z (x i)) (fun _ => h.2 _)⟩
end WireProof
open WireProof

/-- Section III, p.5, Eq.(13): product constructions give the n-use lower bound;
the defining supremum still ranges over arbitrary correlated block encoders. -/
theorem solution
    {X B E : Type*} [Fintype X] [Nonempty X]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (WB : X → Matrix B B ℂ) (WE : X → Matrix E E ℂ) (hW : IsWiretap WB WE)
    (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * privateInfo WB WE ≤ blockPrivate n WB WE := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let A₀ : Encoder X := ⟨1,by decide,uniform,uni,fun _ => uniform,fun _ => uni⟩
  rw [mul_comm,← le_div_iff₀ hn']
  apply csSup_le (show (Set.range (encoderValue WB WE)).Nonempty from ⟨_,Set.mem_range_self A₀⟩)
  rintro _ ⟨A,rfl⟩
  rw [le_div_iff₀ hn',mul_comm,← repValue WB WE hW A n]
  exact encLe _ _ (blockWire WB WE hW n) (repeated A n)

end
