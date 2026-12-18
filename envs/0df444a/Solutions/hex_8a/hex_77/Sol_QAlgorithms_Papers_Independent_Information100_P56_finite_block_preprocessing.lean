-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P56.finite_block_preprocessing
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T19:57:21.730204+00:00
-- url     : https://prove2.me/submissions/2a68ad7a-2ec7-4625-accd-e71eca50768a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ba.hex_90.Thm_QAlgorithms_Papers_Independent_Information100_P56_operational_achievability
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

lemma maximum (D : (G → ℝ) → ℝ) (cd : Continuous D) :
    ∃ p q, IsLaw p ∧ IsLaw q ∧ ∀ a b, IsLaw a → IsLaw b →
      D (convolution b a) - D a ≤ D (convolution q p) - D p := by
  have cc : Continuous (fun z : (G → ℝ) × (G → ℝ) => convolution z.2 z.1) := by
    unfold convolution
    fun_prop
  have cf := (cd.comp cc).sub (cd.comp continuous_fst)
  obtain ⟨⟨p,q⟩,⟨hp,hq⟩,hmax⟩ := ((compactLaws G).prod (compactLaws G)).exists_isMaxOn
    ((nonemptyLaws G).prod (nonemptyLaws G)) cf.continuousOn
  exact ⟨p,q,hp,hq,fun a b ha hb => hmax (show (a,b) ∈ (laws G) ×ˢ (laws G) from ⟨ha,hb⟩)⟩

lemma comm (a b c d : ℝ) : (a-b)-(c-d) = (a-c)-(b-d) := by ring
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


def powerRep (n : ℕ) (P : ProjectiveRep G B) :
    ProjectiveRep (Fin n → G) (Fin n → B) where
  unitary z := ⟨tensor (fun i => (P.unitary (z i) : Matrix B B ℂ)),by
    let A := fun i => (P.unitary (z i) : Matrix B B ℂ)
    change (tensor A)ᴴ * tensor A = 1 ∧ tensor A * (tensor A)ᴴ = 1
    have h (i) : (A i)ᴴ * A i = 1 := (P.unitary (z i)).property.1
    have k (i) : A i * (A i)ᴴ = 1 := (P.unitary (z i)).property.2
    simp only [ts,tm,h,k,to1,and_self]⟩
  phase x y := ∏ i, P.phase (x i) (y i)
  phase_norm x y := by rw [norm_prod]; simp [P.phase_norm]
  mul_phase x y := by
    change tensor (fun i => (P.unitary (x i * y i) : Matrix B B ℂ)) =
      (∏ i, P.phase (x i) (y i)) •
        (tensor (fun i => (P.unitary (x i) : Matrix B B ℂ)) *
         tensor (fun i => (P.unitary (y i) : Matrix B B ℂ)))
    rw [tm]
    ext a b
    simp only [P.mul_phase,tensor,Matrix.smul_apply,of_apply,smul_eq_mul,Finset.prod_mul_distrib]

lemma powerOrbit (n : ℕ) (P : ProjectiveRep G B) (R : Matrix B B ℂ) :
    productOutput n (orbit P R) = orbit (powerRep n P) (tensor (fun _ => R)) := by
  funext z
  let A := fun i => (P.unitary (z i) : Matrix B B ℂ)
  change _ = tensor A * tensor (fun _ => R) * (tensor A)ᴴ
  rw [ts,tm,tm]
  rfl

end WireProof
open WireProof
set_option maxHeartbeats 600000

/-- Finite part of Corollary IV.2. No coding theorem is assumed here. -/
theorem finiteBlockBounds
    {G B E : Type*} [Group G] [Fintype G] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Nonempty B] [Nonempty E]
    (UB : ProjectiveRep G B) (UE : ProjectiveRep G E)
    (rhoB : Matrix B B ℂ) (rhoE : Matrix E E ℂ)
    (hB : QAlgorithms.IsDensityMatrix rhoB) (hE : QAlgorithms.IsDensityMatrix rhoE)
    (n : ℕ) (hn : 1 ≤ n) (P1 P3 : (Fin n → G) → ℝ)
    (h1 : IsLaw P1) (h3 : IsLaw P3) :
    let WB := orbit UB rhoB
    let WE := orbit UE rhoE
    let D := delta (productOutput n WB) (productOutput n WE)
    (D (convolution P3 P1) - D P1) / n ≤ blockPrivate n WB WE / n ∧
    ∃ Q1 Q3 : (Fin n → G) → ℝ, IsLaw Q1 ∧ IsLaw Q3 ∧
      (∀ A B, IsLaw A → IsLaw B →
        (D (convolution B A) - D A) / n ≤ (D (convolution Q3 Q1) - D Q1) / n) ∧
      (D (convolution Q3 Q1) - D Q1) / n ≤ blockPrivate n WB WE / n := by
  dsimp only
  unfold blockPrivate
  rw [powerOrbit n UB,powerOrbit n UE]
  let U := powerRep n UB
  let V := powerRep n UE
  let A := tensor (fun _ : Fin n => rhoB)
  let C := tensor (fun _ : Fin n => rhoE)
  have ha : IsDensityMatrix A := tden _ (fun _ => hB)
  have hc : IsDensityMatrix C := tden _ (fun _ => hE)
  let W := orbit U A
  let Z := orbit V C
  let D := delta W Z
  have hw : IsWiretap W Z := ⟨density U A ha,density V C hc⟩
  have bound (p q : (Fin n → G) → ℝ) (hp : IsLaw p) (hq : IsLaw q) :
      (D (convolution q p) - D p) / n ≤ privateInfo W Z / n := by
    have e : translatedValue W Z p q = D (convolution q p) - D p :=
      (congrArg₂ (fun x y : ℝ => x-y) (trHolevo U A ha p q hq)
        (trHolevo V C hc p q hq)).trans (WireProof.comm _ _ _ _)
    rw [← e]
    exact div_le_div_of_nonneg_right (trLe W Z hw p q hp hq) (Nat.cast_nonneg _)
  obtain ⟨p,q,hp,hq,best⟩ := WireProof.maximum D (contD W Z hw)
  exact ⟨bound P1 P3 h1 h3,p,q,hp,hq,
    fun a b h k => div_le_div_of_nonneg_right (best a b h k) (Nat.cast_nonneg _),bound p q hp hq⟩

end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Information100.P56 Filter Topology

namespace BlockCoding
variable {G : Type*} [Fintype G] [DecidableEq G]

def oneHash : BalancedHash 1 1 1 where
  index_positive := by decide
  message_positive := by decide
  fiber_positive := by decide
  factorization := rfl
  seeds := 1
  seeds_positive := by decide
  hash _ _ := 0
  balanced := by decide
  universal k l h := False.elim (h (Subsingleton.elim k l))

lemma realize (N : ℕ) (c : G → ℕ) (hc : ∑ x, c x = N) :
    ∃ w : Fin N → G, HasType (fun _ : Fin 1 => w) (fun x => (c x : ℝ) / N) := by
  let e : Fin N ≃ Σ x, Fin (c x) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simpa using hc)).symm
  refine ⟨fun i => (e i).1,fun _ v => ?_⟩
  have a : (Finset.univ.filter (fun i => (e i).1 = v)).card = c v := by
    rw [Finset.card_filter,e.sum_comp (fun z => if z.1 = v then (1:ℕ) else 0),Fintype.sum_sigma]
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [a]

/-- A supported sequence of types at every positive length. -/
theorem supportedTypes (p : G → ℝ) (hp : IsLaw p) :
    ∃ (phi : (N : ℕ) → Fin 1 → Fin N → G) (Q : ℕ → G → ℝ),
    (∀ N, 1 ≤ N → IsLaw (Q N)) ∧
    (∀ N, 1 ≤ N → HasType (phi N) (Q N)) ∧
    (∀ N v, 1 ≤ N → p v = 0 → Q N v = 0) ∧
    Tendsto Q atTop (𝓝 p) := by
  obtain ⟨v,hv⟩ : ∃ v, p v ≠ 0 := by
    by_contra! h
    have a := hp.2
    simp [h] at a
  let f (N : ℕ) (x : G) := ⌊(N:ℝ) * p x⌋₊
  have low (N : ℕ) (x : G) : (f N x:ℝ) ≤ (N:ℝ) * p x :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp.1 _))
  have le (N : ℕ) : ∑ x, f N x ≤ N := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => low N x)
    rw [← Finset.mul_sum,hp.2,mul_one] at h
    exact_mod_cast h
  let rem (N : ℕ) := N - ∑ x, f N x
  let c (N : ℕ) (x : G) := f N x + if x = v then rem N else 0
  have hc (N : ℕ) : ∑ x, c N x = N := by
    simp only [c,Finset.sum_add_distrib]
    simp [rem,Nat.add_sub_of_le (le N)]
  choose w h using fun N => realize N _ (hc N)
  refine ⟨fun N _ => w N,fun N x => (c N x:ℝ) / N,?_,fun N _ => h N,?_,?_⟩
  · intro N hn
    refine ⟨fun x => by positivity,?_⟩
    rw [← Finset.sum_div,← Nat.cast_sum,hc,div_self (by positivity)]
  · intro N x _ hx
    have ne : x ≠ v := fun eq => hv (eq ▸ hx)
    simp [c,f,hx,ne]
  · have tf (x : G) : Tendsto (fun N : ℕ => (f N x:ℝ) / N) atTop (𝓝 (p x)) := by
      have t : Tendsto (fun N : ℕ => p x - 1 / (N:ℝ)) atTop (𝓝 (p x)) := by
        simpa using (tendsto_const_nhds (x:=p x)).sub
          ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
      · filter_upwards [eventually_ge_atTop 1] with N hn
        have l : (0:ℝ) < N := by positivity
        rw [le_div_iff₀ l,sub_mul,div_mul_cancel₀ _ l.ne']
        unfold f
        linarith [Nat.lt_floor_add_one ((N:ℝ)*p x)]
      · filter_upwards [eventually_ge_atTop 1] with N hn
        rw [div_le_iff₀ (by positivity),mul_comm]
        exact low N x
    have tr : Tendsto (fun N : ℕ => (rem N:ℝ) / N) atTop (𝓝 0) := by
      have a := tendsto_finsetSum Finset.univ (fun x _ => tf x)
      rw [hp.2] at a
      have b := (tendsto_const_nhds (x:=(1:ℝ))).sub a
      rw [sub_self] at b
      apply b.congr'
      filter_upwards [eventually_ge_atTop 1] with N hn
      simp only [rem,Nat.cast_sub (le N),Nat.cast_sum,sub_div,Finset.sum_div,div_self (show (N:ℝ) ≠ 0 by positivity)]
    apply tendsto_pi_nhds.mpr
    intro x
    by_cases e : x = v
    · simpa [c,e,add_div] using (tf x).add tr
    · simpa [c,e] using tf x

end BlockCoding
end


noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Information100.P56 Filter Topology
namespace BlockCoding
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

lemma divLarge (n : ℕ) (hn : 1 ≤ n) : Tendsto (fun N : ℕ => N / n) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [eventually_ge_atTop (b*n)] with N h
  exact (Nat.le_div_iff_mul_le hn).mpr h

lemma normalized (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hr : 0 ≤ R) (a : ℕ → ℝ)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ k : ℕ in atTop, R * n - e ≤ a k / k) :
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, R - e ≤ a (N / n) / N := by
  intro e he
  obtain ⟨M,hM⟩ := exists_nat_gt (R * n / (e / 2))
  filter_upwards [(divLarge n hn).eventually (h (e/2) (by positivity)),
    (divLarge n hn).eventually (eventually_ge_atTop 1),eventually_ge_atTop M,
    eventually_ge_atTop 1] with N ha hk hbig hpos
  let k := N / n
  change 1 ≤ k at hk
  change R * n - e/2 ≤ a k / k at ha
  have hb := (le_div_iff₀ (show (0:ℝ) < k by positivity)).mp ha
  have hkn : (k:ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N n
  have hrem : (N:ℝ) ≤ (k:ℝ) * n + n := by
    have m := Nat.mod_lt N hn
    have r : N % n + k*n = N := by rw [Nat.mul_comm k]; exact Nat.mod_add_div N n
    exact_mod_cast (show N ≤ k*n+n by omega)
  have hM' : R * n ≤ (N:ℝ) * (e/2) :=
    (div_le_iff₀ (by positivity : (0:ℝ) < e/2)).mp
      (hM.le.trans (Nat.cast_le.mpr hbig))
  rw [le_div_iff₀ (show (0:ℝ) < N by positivity)]
  change (R-e) * N ≤ a k
  linarith only [hb,hM',mul_le_mul_of_nonneg_left hrem hr,
    mul_le_mul_of_nonneg_left hkn he.le]

/-- It suffices to simulate each finite code with equality in both performance metrics. -/
theorem flattenOfFinite (W : X → Matrix Y Y ℂ) (V : X → Matrix Z Z ℂ)
    (n : ℕ) (hn : 1 ≤ n)
    (pad : ∀ N : ℕ, ∀ C : PrivateCode (Fin n → X) (Fin n → Y) (N / n),
      ∃ D : PrivateCode X Y N, D.messages = C.messages ∧
        privateError W D = privateError (productOutput n W) C ∧
        privateLeakage V D = privateLeakage (productOutput n V) C)
    (R : ℝ) (hr : 0 ≤ R) (ha : AchievableRate (productOutput n W) (productOutput n V) (R * n)) :
    AchievableRate W V R := by
  obtain ⟨C,hc,he,hl⟩ := ha
  choose D hd hdE hdL using fun N => pad N (C (N/n))
  refine ⟨D,?_,?_,?_⟩
  · simp only [hd]
    exact normalized n hn R hr (fun k => Real.log ((C k).messages:ℝ)) hc
  · exact (he.comp (divLarge n hn)).congr' (Eventually.of_forall fun N => (hdE N).symm)
  · exact (hl.comp (divLarge n hn)).congr' (Eventually.of_forall fun N => (hdL N).symm)

end BlockCoding
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P56
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace BlockCoding

variable {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
abbrev Mat (A : Type*) := Matrix A A ℂ

def extendM (e : A × B ≃ D) (T : Mat B) : Mat A →ₗ[ℂ] Mat D where
  toFun M := reindexAlgEquiv ℂ ℂ e (M ⊗ₖ T)
  map_add' M L := by rw [add_kronecker,map_add]
  map_smul' z M := by simp only [smul_kronecker,map_smul,RingHom.id_apply]
lemma extendTr (e : A × B ≃ D) (T : Mat B) (M : Mat A) :
    (extendM e T M).trace = M.trace * T.trace := by
  rw [← trace_kronecker]
  exact e.symm.sum_comp (fun x => (M ⊗ₖ T) x x)
lemma extendPos (e : A × B ≃ D) {T : Mat B} {M : Mat A}
    (ht : T.PosSemidef) (hm : M.PosSemidef) : (extendM e T M).PosSemidef :=
  (hm.kronecker ht).submatrix e.symm
lemma extendMul (e : A × B ≃ D) (T S : Mat B) (M L : Mat A) :
    extendM e T M * extendM e S L = extendM e (T*S) (M*L) := by
  change reindexAlgEquiv ℂ ℂ e (M ⊗ₖ T) * reindexAlgEquiv ℂ ℂ e (L ⊗ₖ S) =
    reindexAlgEquiv ℂ ℂ e ((M*L) ⊗ₖ (T*S))
  rw [mul_kronecker_mul,map_mul]
lemma extendStar (e : A × B ≃ D) (T : Mat B) (M : Mat A) :
    (extendM e T M)ᴴ = extendM e Tᴴ Mᴴ := by
  change reindex e e ((M ⊗ₖ T)ᴴ) = reindex e e (Mᴴ ⊗ₖ Tᴴ)
  rw [conjTranspose_kronecker]
lemma normFormula (M : Mat A) : traceNorm M = (CFC.sqrt (Mᴴ*M)).trace.re := by
  rw [CFC.sqrt_eq_real_sqrt _ (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self M)),
    cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  rfl
lemma extendNorm (e : A × B ≃ D) (T : Mat B) (ht : IsDensityMatrix T) (M : Mat A) :
    traceNorm (extendM e T M) = traceNorm M := by
  have h : 0 ≤ Mᴴ*M := nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _)
  have r : CFC.sqrt ((extendM e T M)ᴴ * extendM e T M) = extendM e T (CFC.sqrt (Mᴴ*M)) := by
    apply (CFC.sqrt_eq_iff _ _ (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _))
      (nonneg_iff_posSemidef.mpr (extendPos e ht.1 (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))))).mpr
    rw [extendStar,ht.1.1.eq,extendMul,extendMul,CFC.sqrt_mul_sqrt_self _ h]
  rw [normFormula,normFormula M,r,extendTr,ht.2,mul_one]
lemma extendPOVM {O : Type*} [Fintype O] (e : A × B ≃ D) (M : O → Mat A) (hm : IsPOVM M) :
    IsPOVM (fun i => extendM e 1 (M i)) := by
  refine ⟨fun i => extendPos e PosSemidef.one (hm.1 i),?_⟩
  rw [← map_sum,hm.2]
  change reindexAlgEquiv ℂ ℂ e ((1 : Mat A) ⊗ₖ (1 : Mat B)) = 1
  rw [one_kronecker_one,map_one]

variable {n k r N : ℕ}
abbrev Idx (k n r : ℕ) := (Fin k × Fin n) ⊕ Fin r
abbrev Word (X : Type*) (k n : ℕ) := Fin k → Fin n → X

def layout (e : Idx k n r ≃ Fin N) (X : Type*) :
    (Word X k n × (Fin r → X)) ≃ (Fin N → X) :=
  ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans (Equiv.arrowCongr e (Equiv.refl X))
lemma readLayout (e : Idx k n r ≃ Fin N) {X : Type*} (p : Word X k n × (Fin r → X))
    (i : Idx k n r) : layout e X p (e i) =
      Sum.elim (fun j => p.1 j.1 j.2) p.2 i := by
  change Sum.elim (fun j => p.1 j.1 j.2) p.2 (e.symm (e i)) = _
  rw [e.symm_apply_apply]
lemma wordOutput (e : Idx k n r ≃ Fin N) {X : Type*}
    (W : X → Mat A) (x : Word X k n) (z : Fin r → X) :
    productOutput N W (layout e X (x,z)) =
      extendM (layout e A) (productOutput r W z) (productOutput k (productOutput n W) x) := by
  ext a b
  obtain ⟨u,rfl⟩ := (layout e A).surjective a
  obtain ⟨v,rfl⟩ := (layout e A).surjective b
  change (∏ i, W (layout e X (x,z) i) (layout e A u i) (layout e A v i)) =
    (productOutput k (productOutput n W) x ⊗ₖ productOutput r W z)
      ((layout e A).symm (layout e A u)) ((layout e A).symm (layout e A v))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,← e.prod_comp
    (fun i => W (layout e X (x,z) i) (layout e A u i) (layout e A v i)),Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  simp only [readLayout,Sum.elim_inl,Sum.elim_inr]
  rfl

variable {X Y : Type*} [Fintype X] [Fintype Y]
open Classical in
def transport (f : X → Y) (p : X → ℝ) (y : Y) : ℝ := ∑ x, if f x = y then p x else 0
open Classical in
lemma lawTransport (f : X → Y) {p : X → ℝ} (hp : IsLaw p) : IsLaw (transport f p) := by
  refine ⟨fun _ => Finset.sum_nonneg (fun x _ => by split; exact hp.1 x; exact le_rfl),?_⟩
  unfold transport
  rw [Finset.sum_comm]
  simp [hp.2]
open Classical in
lemma avgTransport (f : X → Y) (W : Y → Mat A) (p : X → ℝ) :
    average W (transport f p) = average (fun x => W (f x)) p := by
  unfold average transport
  simp only [Complex.ofReal_sum,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]
lemma avgExtend (e : A × B ≃ D) (T : Mat B) (W : X → Mat A) (p : X → ℝ) :
    average (fun x => extendM e T (W x)) p = extendM e T (average W p) := by
  simp only [average,map_sum,map_smul]
lemma wordAvg (e : Idx k n r ≃ Fin N) (W : X → Mat A) (z : Fin r → X) (p : Word X k n → ℝ) :
    average (productOutput N W) (transport (fun x => layout e X (x,z)) p) =
      extendM (layout e A) (productOutput r W z) (average (productOutput k (productOutput n W)) p) := by
  rw [avgTransport]
  simp_rw [wordOutput]
  exact avgExtend _ _ _ _

def padCode (e : Idx k n r ≃ Fin N) (z : Fin r → X)
    (C : PrivateCode (Fin n → X) (Fin n → A) k) : PrivateCode X A N where
  messages := C.messages
  positive := C.positive
  input m := transport (fun x => layout e X (x,z)) (C.input m)
  input_law m := lawTransport _ (C.input_law m)
  decoder m := extendM (layout e A) 1 (C.decoder m)
  decoder_povm := extendPOVM _ _ C.decoder_povm

lemma padError (e : Idx k n r ≃ Fin N) (z : Fin r → X)
    (C : PrivateCode (Fin n → X) (Fin n → A) k) (W : X → Mat A)
    (hw : ∀ x, IsDensityMatrix (W x)) :
    privateError W (padCode e z C) = privateError (productOutput n W) C := by
  have ht : IsDensityMatrix (productOutput r W z) :=
    WireProof.tden (fun i => W (z i)) (fun i => hw _)
  simp only [privateError,padCode,wordAvg,effectProb,extendMul,Matrix.one_mul,extendTr,ht.2,mul_one]
  rfl

lemma leakExtend {I : Type*} [Fintype I] (e : A × B ≃ D) (T : Mat B) (ht : IsDensityMatrix T)
    (p : I → ℝ) (W : I → Mat A) :
    ensembleLeakage p (fun i => extendM e T (W i)) = ensembleLeakage p W := by
  simp only [ensembleLeakage,avgExtend,← map_sub,extendNorm e T ht]

lemma padLeakage (e : Idx k n r ≃ Fin N) (z : Fin r → X)
    (C : PrivateCode (Fin n → X) (Fin n → A) k) (V : X → Mat B)
    (hv : ∀ x, IsDensityMatrix (V x)) :
    privateLeakage V (padCode e z C) = privateLeakage (productOutput n V) C := by
  have ht : IsDensityMatrix (productOutput r V z) :=
    WireProof.tden (fun i => V (z i)) (fun i => hv _)
  simp only [privateLeakage,padCode,wordAvg]
  exact leakExtend _ _ ht _ _

theorem flattenCodes [Nonempty X] (W : X → Mat A) (V : X → Mat B) (hw : IsWiretap W V)
    (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hr : 0 ≤ R)
    (ha : AchievableRate (productOutput n W) (productOutput n V) (R * n)) :
    AchievableRate W V R := by
  refine flattenOfFinite W V n hn ?_ R hr ha
  intro N C
  let e : Idx (N / n) n (N % n) ≃ Fin N := Fintype.equivFinOfCardEq (by
    simp only [Idx,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div])
  let z : Fin (N % n) → X := fun _ => Classical.arbitrary X
  exact ⟨padCode e z C,rfl,padError e z C W hw.1,padLeakage e z C V hw.2⟩
end BlockCoding
end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Information100.P56 WireProof BlockCoding
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 650000

/-- Corollary IV.2, pp.7–8: arbitrary correlated distributions on the product group;
the best pair rate is attained and remains only a lower bound on full private information. -/
theorem solution
    {G B E : Type*} [Group G] [Fintype G] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Nonempty B] [Nonempty E]
    (UB : ProjectiveRep G B) (UE : ProjectiveRep G E)
    (rhoB : Matrix B B ℂ) (rhoE : Matrix E E ℂ)
    (hB : QAlgorithms.IsDensityMatrix rhoB) (hE : QAlgorithms.IsDensityMatrix rhoE)
    (n : ℕ) (hn : 1 ≤ n) (P1 P3 : (Fin n → G) → ℝ)
    (h1 : IsLaw P1) (h3 : IsLaw P3) :
    let WB := orbit UB rhoB
    let WE := orbit UE rhoE
    let D := delta (productOutput n WB) (productOutput n WE)
    (D (convolution P3 P1) - D P1) / n ≤ blockPrivate n WB WE / n ∧
    ∃ Q1 Q3 : (Fin n → G) → ℝ, IsLaw Q1 ∧ IsLaw Q3 ∧
      (∀ A B, IsLaw A → IsLaw B →
        (D (convolution B A) - D A) / n ≤ (D (convolution Q3 Q1) - D Q1) / n) ∧
      (D (convolution Q3 Q1) - D Q1) / n ≤ blockPrivate n WB WE / n ∧
      (∀ R : ℝ, 0 ≤ R → R < (D (convolution P3 P1) - D P1) / n →
        AchievableRate WB WE R) := by
  obtain ⟨h,p,q,hp,hq,best,upper⟩ := finiteBlockBounds UB UE rhoB rhoE hB hE n hn P1 P3 h1 h3
  refine ⟨h,p,q,hp,hq,best,upper,?_⟩
  intro R hr hlt
  apply flattenCodes _ _ ⟨density UB rhoB hB,density UE rhoE hE⟩ n hn R hr
  have hs := (lt_div_iff₀ (show (0:ℝ) < n by positivity)).mp hlt
  rw [powerOrbit n UB,powerOrbit n UE] at hs ⊢
  obtain ⟨phi,Q,hQ,ht,hsupp,hconv⟩ := supportedTypes P3 h3
  have hcode := operational_achievability (powerRep n UB) (powerRep n UE) (tensor (fun _ : Fin n => rhoB))
    (tensor (fun _ : Fin n => rhoE)) (tden _ (fun _ => hB)) (tden _ (fun _ => hE)) P1 P3 h1 h3
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => oneHash) phi Q hQ ht hsupp hconv
  exact hcode.2 _ (mul_nonneg hr (Nat.cast_nonneg _)) hs


end
