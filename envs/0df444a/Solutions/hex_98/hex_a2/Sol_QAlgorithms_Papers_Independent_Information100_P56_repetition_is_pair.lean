-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P56.repetition_is_pair
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T19:49:42.90456+00:00
-- url     : https://prove2.me/submissions/0e2ecb71-999d-4ce3-9bb2-a8cea888d9ff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8a.hex_77.Thm_QAlgorithms_Papers_Independent_Information100_P56_finite_block_preprocessing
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

lemma trLaw (v : G) {p : G → ℝ} (h : IsLaw p) : IsLaw (QAlgorithms.Papers.Independent.Information100.P56.translate v p) :=
  ⟨fun _ => h.1 _, (Equiv.sum_comp (Equiv.mulLeft (v⁻¹)) p).trans h.2⟩
lemma convUni {p : G → ℝ} (hp : IsLaw p) : convolution uniform p = uniform := by
  funext x
  unfold convolution uniform
  rw [← Finset.mul_sum]
  have e : ∑ v, p (v⁻¹*x) = 1 :=
    (((Equiv.inv G).trans (Equiv.mulRight x)).sum_comp p).trans hp.2
  rw [e,mul_one]

variable (U : ProjectiveRep G B) (R : Matrix B B ℂ)
lemma density (hr : IsDensityMatrix R) (v : G) : IsDensityMatrix (orbit U R v) := by
  unfold orbit
  refine ⟨hr.1.mul_mul_conjTranspose_same _,?_⟩
  rw [trace_mul_cycle,show (U.unitary v : Matrix B B ℂ)ᴴ * (U.unitary v : Matrix B B ℂ) = 1
    from (U.unitary v).property.1,Matrix.one_mul,hr.2]
lemma avgTr (p : G → ℝ) (v : G) :
    average (orbit U R) (QAlgorithms.Papers.Independent.Information100.P56.translate v p) = orbit U (average (orbit U R) p) v := by
  unfold orbit average
  rw [Matrix.mul_sum,Matrix.sum_mul]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft v)
  intro x
  have e : star (U.phase v x) * U.phase v x = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,U.phase_norm]; simp
  simp only [show (Equiv.mulLeft v) x = v*x from rfl,QAlgorithms.Papers.Independent.Information100.P56.translate,inv_mul_cancel_left,U.mul_phase,conjTranspose_smul,
    conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,smul_smul,e,one_smul]

lemma invEnt (hr : IsDensityMatrix R) (p : G → ℝ) (v : G) :
    entropy (average (orbit U R) (QAlgorithms.Papers.Independent.Information100.P56.translate v p)) = entropy (average (orbit U R) p) := by
  rw [avgTr]
  let A := average (orbit U R) p
  let φ := Unitary.conjStarAlgAut ℂ (Matrix B B ℂ) (U.unitary v)
  have hc : Continuous φ := φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have ha : IsSelfAdjoint A := hermAvg _ (density U R hr) p
  have hb : IsSelfAdjoint (φ A) := by
    change star (φ A) = φ A
    rw [← map_star,ha.star_eq]
  unfold entropy
  change -(cfc (fun x : ℝ => x * Real.log x) (φ A)).trace.re = _
  rw [← StarAlgHomClass.map_cfc φ _ A Real.continuous_mul_log.continuousOn hc ha hb]
  unfold φ
  rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,show star (U.unitary v : Matrix B B ℂ) *
    (U.unitary v : Matrix B B ℂ) = 1 from (U.unitary v).property.1,Matrix.one_mul]

lemma trHolevo (hr : IsDensityMatrix R) (p q : G → ℝ) (hq : IsLaw q) :
    holevo q (fun v => average (orbit U R) (QAlgorithms.Papers.Independent.Information100.P56.translate v p)) =
      entropy (average (orbit U R) (convolution q p)) - entropy (average (orbit U R) p) := by
  unfold holevo
  rw [mixAvg]
  simp_rw [invEnt U R hr,← Finset.sum_mul,hq.2,one_mul]
  rfl

lemma reindexH (e : Fin (Fintype.card G) ≃ G) (q : G → ℝ) (F : G → Matrix B B ℂ) :
    holevo (fun i => q (e i)) (fun i => F (e i)) = holevo q F := by
  unfold holevo average
  rw [e.sum_comp (fun i => (q i:ℂ) • F i),e.sum_comp (fun i => q i * entropy (F i))]

lemma trLe (W : G → Matrix B B ℂ) (Z : G → Matrix E E ℂ)
    (h : IsWiretap W Z) (p q : G → ℝ) (hp : IsLaw p) (hq : IsLaw q) :
    translatedValue W Z p q ≤ privateInfo W Z := by
  let e := (Fintype.equivFin G).symm
  let A : Encoder G := {
    size := Fintype.card G
    positive := Fintype.card_pos
    outer := fun i => q (e i)
    outer_law := ⟨fun i => hq.1 _,(e.sum_comp q).trans hq.2⟩
    conditional := fun i => QAlgorithms.Papers.Independent.Information100.P56.translate (e i) p
    conditional_law := fun i => trLaw _ hp }
  have a := reindexH e q (fun v => average W (QAlgorithms.Papers.Independent.Information100.P56.translate v p))
  have b := reindexH e q (fun v => average Z (QAlgorithms.Papers.Independent.Information100.P56.translate v p))
  have eq : translatedValue W Z p q = encoderValue W Z A :=
    congrArg₂ (fun x y : ℝ => x-y) a.symm b.symm
  exact eq.le.trans (encLe W Z h A)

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

local instance bx : Group Bool where
  one := false
  mul := Bool.xor
  npow := @npowRec Bool ⟨false⟩ ⟨Bool.xor⟩
  inv := id
  one_mul := by decide
  mul_one := by decide
  mul_assoc := by decide
  inv_mul_cancel := by decide

abbrev Mat := Matrix Bool Bool ℂ
def Xgate (b : Bool) : Mat :=
  Matrix.of fun i j => if i=(b ^^ j) then 1 else 0
def Zgate (b : Bool) : Mat :=
  Matrix.of fun i j => if i=j then (if b && i then -1 else 1) else 0
lemma gateUnit (b : Bool) : Xgate b ∈ Matrix.unitaryGroup Bool ℂ ∧
    Zgate b ∈ Matrix.unitaryGroup Bool ℂ := by
  change ((Xgate b)ᴴ * Xgate b = 1 ∧ Xgate b * (Xgate b)ᴴ = 1) ∧
    ((Zgate b)ᴴ * Zgate b = 1 ∧ Zgate b * (Zgate b)ᴴ = 1)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> ext i j <;> cases i <;> cases j <;> cases b <;>
    simp [Xgate,Zgate,mul_apply,one_apply]
def bobRep : ProjectiveRep Bool Bool where
  unitary b := ⟨_,(gateUnit b).1⟩
  phase _ _ := 1
  phase_norm := by simp
  mul_phase b c := by
    change Xgate (b ^^ c) = (1:ℂ) • (Xgate b * Xgate c)
    ext i j
    cases i <;> cases j <;> cases b <;> cases c <;> simp [Xgate,mul_apply]
def eveRep : ProjectiveRep Bool Bool where
  unitary b := ⟨_,(gateUnit b).2⟩
  phase _ _ := 1
  phase_norm := by simp
  mul_phase b c := by
    change Zgate (b ^^ c) = (1:ℂ) • (Zgate b * Zgate c)
    ext i j
    cases i <;> cases j <;> cases b <;> cases c <;> simp [Zgate,mul_apply]

lemma bobOrbit (q : ℝ) : orbit bobRep (hybridBob q false) = hybridBob q := by
  funext b
  change Xgate b * hybridBob q false * (Xgate b)ᴴ = _
  ext i j
  cases b <;> cases i <;> cases j <;> simp [Xgate,hybridBob,diagonal_apply,mul_apply]
lemma eveOrbit (q : ℝ) : orbit eveRep (hybridEve q false) = hybridEve q := by
  funext b
  change Zgate b * hybridEve q false * (Zgate b)ᴴ = _
  ext i j
  simp only [mul_apply,conjTranspose_apply]
  cases b <;> cases i <;> cases j <;> simp [Zgate,hybridEve]
lemma bobDen (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : IsDensityMatrix (hybridBob q false) := by
  constructor
  · apply PosSemidef.diagonal
    intro i
    cases i <;> simp [Complex.nonneg_iff,hq.1,hq.2]
    exact_mod_cast hq.2
  · simp [hybridBob,trace_diagonal]
lemma eveDen (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : IsDensityMatrix (hybridEve q false) := by
  let psi := fun j : Bool => if j then ((if false then -1 else 1:ℂ) * (Real.sqrt (1-q) : ℂ)) else (Real.sqrt q : ℂ)
  refine ⟨posSemidef_vecMulVec_self_star psi,?_⟩
  simp only [trace,diag_apply]
  simp [hybridEve,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt hq.1,Real.sq_sqrt (sub_nonneg.mpr hq.2)]

variable {n : ℕ}
def wordRep (n : ℕ) (P : ProjectiveRep Bool Bool) (hp : ∀ b c, P.phase b c = 1) :
    ProjectiveRep (Qubits n) (Qubits n) where
  unitary z := ⟨tensor (fun i => (P.unitary (z i) : Mat)),by
    let A := fun i => (P.unitary (z i) : Mat)
    change (tensor A)ᴴ * tensor A = 1 ∧ tensor A * (tensor A)ᴴ = 1
    have h (i) : (A i)ᴴ * A i = 1 := (P.unitary (z i)).property.1
    have k (i) : A i * (A i)ᴴ = 1 := (P.unitary (z i)).property.2
    simp only [ts,tm,h,k,to1,and_self]⟩
  phase _ _ := 1
  phase_norm := by simp
  mul_phase x y := by
    change tensor (fun i => (P.unitary (x i ^^ y i) : Mat)) =
      (1:ℂ) • (tensor (fun i => (P.unitary (x i) : Mat)) * tensor (fun i => (P.unitary (y i) : Mat)))
    have e (b c : Bool) : (P.unitary (b ^^ c) : Mat) = (P.unitary b : Mat) * (P.unitary c : Mat) := by
      have t := P.mul_phase b c
      rw [hp,one_smul] at t
      exact t
    simp only [tm,e,one_smul]
lemma productOrbit (n : ℕ) (P : ProjectiveRep Bool Bool) (hp : ∀ b c, P.phase b c = 1) (R : Mat) :
    productOutput n (orbit P R) = orbit (wordRep n P hp) (tensor (fun _ => R)) := by
  funext z
  let A := fun i => (P.unitary (z i) : Mat)
  change _ = tensor A * tensor (fun _ => R) * (tensor A)ᴴ
  rw [ts,tm,tm]
  rfl

lemma sumOuter (hn : 1 ≤ n) {D : Type*} [AddCommMonoid D] [Module ℝ D] (f : Qubits n → D) :
    ∑ z, repetitionOuter n z • f z =
      ∑ b, QAlgorithms.Papers.Independent.Information100.P56.bernoulli (1/2) b • f (fun _ => b) := by
  have ne : (fun _ : Fin n => false) ≠ (fun _ => true) := fun e =>
    Bool.false_ne_true (congrFun e ⟨0,hn⟩)
  have h (z : Qubits n) : repetitionOuter n z =
      (if z = (fun _ => false) then 1/2 else 0) + (if z = (fun _ => true) then 1/2 else 0) := by
    unfold repetitionOuter
    split_ifs <;> simp_all
  simp_rw [h,add_smul,Finset.sum_add_distrib]
  simp [ite_smul,QAlgorithms.Papers.Independent.Information100.P56.bernoulli]
  <;> ring_nf
  <;> abel
lemma outerLaw (hn : 1 ≤ n) : IsLaw (repetitionOuter n) := by
  refine ⟨fun z => by unfold repetitionOuter; split <;> norm_num,?_⟩
  have e := sumOuter hn (fun _ => (1:ℝ))
  norm_num [QAlgorithms.Papers.Independent.Information100.P56.bernoulli] at e
  exact e
lemma phyLaw (n : ℕ) (l : ℝ) (h : l ∈ Set.Icc (0:ℝ) 1) : IsLaw (physicalNoise n l) := by
  apply prodLaw (fun _ : Fin n => QAlgorithms.Papers.Independent.Information100.P56.bernoulli l)
  intro i
  constructor
  · intro b
    cases b
    · exact sub_nonneg.mpr h.2
    · exact h.1
  · simp [QAlgorithms.Papers.Independent.Information100.P56.bernoulli]
lemma preLaw (n : ℕ) (l m : ℝ) (hl : l ∈ Set.Icc (0:ℝ) (1/2)) (hm : m ∈ Set.Icc (0:ℝ) (1/2)) :
    IsLaw (prefixedNoise n l m) := by
  obtain ⟨hl0,hl1⟩ := hl
  obtain ⟨hm0,hm1⟩ := hm
  have a := phyLaw n l ⟨hl0,by linarith⟩
  have b := phyLaw n (1-l) ⟨by linarith,by linarith⟩
  refine ⟨fun z => add_nonneg (mul_nonneg (by linarith) (a.1 z)) (mul_nonneg hm0 (b.1 z)),?_⟩
  unfold prefixedNoise
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,a.2,b.2]
  ring
lemma noiseId (l m : ℝ) (u : Bool) (z : Qubits n) :
    (∑ b : Bool, QAlgorithms.Papers.Independent.Information100.P56.bernoulli m b *
      physicalNoise n l (fun i => (u ^^ b) ^^ z i)) =
    prefixedNoise n l m (fun i => u ^^ z i) := by
  have e : physicalNoise n l (fun i => (u ^^ true) ^^ z i) =
      physicalNoise n (1-l) (fun i => u ^^ z i) := by
    apply Finset.prod_congr rfl
    intro i _
    cases u <;> cases h : z i <;> simp [QAlgorithms.Papers.Independent.Information100.P56.bernoulli,h]
  rw [Fintype.sum_bool,e]
  simp [prefixedNoise,QAlgorithms.Papers.Independent.Information100.P56.bernoulli,add_comm]

lemma reducedHolevo (hn : 1 ≤ n) (W : Qubits n → Matrix B B ℂ) (p : Qubits n → ℝ) :
    holevo (repetitionOuter n)
      (fun v => average W (QAlgorithms.Papers.Independent.Information100.P56.translate v p)) =
    holevo (QAlgorithms.Papers.Independent.Information100.P56.bernoulli (1/2))
      (fun u => average W (fun z => p (fun i => u ^^ z i))) := by
  let F := fun v => average W (QAlgorithms.Papers.Independent.Information100.P56.translate v p)
  have e : average F (repetitionOuter n) =
      average (fun b => F (fun _ => b)) (QAlgorithms.Papers.Independent.Information100.P56.bernoulli (1/2)) := by
    simpa only [average,Complex.coe_smul] using sumOuter hn F
  unfold holevo
  exact congrArg₂ (fun x y : ℝ => x-y) (congrArg entropy e)
    (sumOuter hn (fun z => entropy (F z)))

lemma physicalHolevo (hn : 1 ≤ n) (P : ProjectiveRep Bool Bool) (hp : ∀ b c, P.phase b c = 1)
    (R : Mat) (hr : IsDensityMatrix R) (p : Qubits n → ℝ) :
    let W := productOutput n (orbit P R)
    holevo (QAlgorithms.Papers.Independent.Information100.P56.bernoulli (1/2))
      (fun u => average W (fun z => p (fun i => u ^^ z i))) =
      entropy (average W (xorConvolution (repetitionOuter n) p)) - entropy (average W p) := by
  dsimp only
  rw [← reducedHolevo hn,productOrbit n P hp]
  exact trHolevo (wordRep n P hp) _ (tden (fun _ : Fin n => R) (fun _ => hr)) p _ (outerLaw hn)

open QAlgorithms.Papers.Independent.Information100.P56 (bernoulli)
lemma rearrange (a b c d : ℝ) : (a-b)-(c-d) = (a-c)-(b-d) := by ring
lemma pairMain (n : ℕ) (hn : 1 ≤ n) (q qprime lambda mu : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hqp : qprime ∈ Set.Icc (0 : ℝ) 1)
    (hl : lambda ∈ Set.Icc (0 : ℝ) (1 / 2)) (hm : mu ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsLaw (prefixedNoise n lambda mu) ∧ IsLaw (repetitionOuter n) ∧
    (∀ (u : Bool) (z : QAlgorithms.Qubits n),
      (∑ l : Bool, bernoulli mu l *
        physicalNoise n lambda (fun i => Bool.xor (Bool.xor u l) (z i))) =
      prefixedNoise n lambda mu (fun i => Bool.xor u (z i))) ∧
    (repetitionRate n q qprime lambda mu =
      (holevo (bernoulli (1 / 2)) (fun u =>
        average (productOutput n (hybridBob q))
          (fun z => prefixedNoise n lambda mu (fun i => Bool.xor u (z i)))) -
       holevo (bernoulli (1 / 2)) (fun u =>
        average (productOutput n (hybridEve qprime))
          (fun z => prefixedNoise n lambda mu (fun i => Bool.xor u (z i))))) / n) ∧
    repetitionRate n q qprime lambda mu ≤
      blockPrivate n (hybridBob q) (hybridEve qprime) / n := by
  let p := prefixedNoise n lambda mu
  have hp := preLaw n lambda mu hl hm
  have ho := outerLaw hn
  have b := physicalHolevo hn bobRep (fun _ _ => rfl) _ (bobDen q hq) p
  have e := physicalHolevo hn eveRep (fun _ _ => rfl) _ (eveDen qprime hqp) p
  dsimp only at b e
  rw [bobOrbit] at b
  rw [eveOrbit] at e
  have id : repetitionRate n q qprime lambda mu =
      translatedValue (productOutput n (hybridBob q)) (productOutput n (hybridEve qprime))
        p (repetitionOuter n) / n := by
    unfold translatedValue
    rw [reducedHolevo hn,reducedHolevo hn,b,e]
    unfold repetitionRate hybridBlockDelta delta
    exact congrArg (fun a : ℝ => a / n) (rearrange _ _ _ _)
  refine ⟨hp,ho,noiseId lambda mu,?_,?_⟩
  · rw [id]
    unfold translatedValue
    rw [reducedHolevo hn,reducedHolevo hn]
  · have hb : ∀ x, IsDensityMatrix (hybridBob q x) := by
      rw [← bobOrbit q]
      exact density bobRep _ (bobDen q hq)
    have he : ∀ x, IsDensityMatrix (hybridEve qprime x) := by
      rw [← eveOrbit qprime]
      exact density eveRep _ (eveDen qprime hqp)
    have hw : IsWiretap (productOutput n (hybridBob q)) (productOutput n (hybridEve qprime)) :=
      ⟨fun x => tden (fun i => hybridBob q (x i)) (fun _ => hb _),
       fun x => tden (fun i => hybridEve qprime (x i)) (fun _ => he _)⟩
    rw [id]
    exact div_le_div_of_nonneg_right (trLe _ _ hw p _ hp ho) (Nat.cast_nonneg _)

end WireProof
open WireProof
open QAlgorithms.Papers.Independent.Information100.P56 (bernoulli)
attribute [local instance] WireProof.bx

/-- Section VI E, p.17, Eqs.(62)–(63): logically prefixed repetition is the specified
pair encoder, with uniformity only on its two outer words, for every n>=1. -/
theorem solution (n : ℕ) (hn : 1 ≤ n) (q qprime lambda mu : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hqp : qprime ∈ Set.Icc (0 : ℝ) 1)
    (hl : lambda ∈ Set.Icc (0 : ℝ) (1 / 2)) (hm : mu ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsLaw (prefixedNoise n lambda mu) ∧ IsLaw (repetitionOuter n) ∧
    (∀ (u : Bool) (z : QAlgorithms.Qubits n),
      (∑ l : Bool, bernoulli mu l *
        physicalNoise n lambda (fun i => Bool.xor (Bool.xor u l) (z i))) =
      prefixedNoise n lambda mu (fun i => Bool.xor u (z i))) ∧
    (repetitionRate n q qprime lambda mu =
      (holevo (bernoulli (1 / 2)) (fun u =>
        average (productOutput n (hybridBob q))
          (fun z => prefixedNoise n lambda mu (fun i => Bool.xor u (z i)))) -
       holevo (bernoulli (1 / 2)) (fun u =>
        average (productOutput n (hybridEve qprime))
          (fun z => prefixedNoise n lambda mu (fun i => Bool.xor u (z i))))) / n) ∧
    repetitionRate n q qprime lambda mu ≤
      blockPrivate n (hybridBob q) (hybridEve qprime) / n ∧
    (∀ R : ℝ, 0 ≤ R → R < repetitionRate n q qprime lambda mu →
      AchievableRate (hybridBob q) (hybridEve qprime) R) := by
  obtain ⟨hp,ho,hnoise,hr,hle⟩ := pairMain n hn q qprime lambda mu hq hqp hl hm
  refine ⟨hp,ho,hnoise,hr,hle,?_⟩
  have a := finite_block_preprocessing bobRep eveRep _ _ (bobDen q hq) (eveDen qprime hqp) n hn _ _ hp ho
  dsimp only at a
  rw [bobOrbit,eveOrbit] at a
  obtain ⟨_,_,_,_,_,_,_,h⟩ := a
  exact h

end
