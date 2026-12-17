-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P56.covariant_preprocessing
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T19:39:10.160721+00:00
-- url     : https://prove2.me/submissions/b32483fe-a77e-4b54-9ba3-f3dbd250a8c8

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

lemma general (W : G → Matrix B B ℂ) (Z : G → Matrix E E ℂ) (hw : IsWiretap W Z)
    (ident : ∀ p q, IsLaw q → translatedValue W Z p q =
      delta W Z (convolution q p) - delta W Z p) :
    let D := delta W Z
    ∃ l p q, IsLaw l ∧ IsLaw p ∧ IsLaw q ∧ (∀ a, IsLaw a → D l ≤ D a) ∧
      (∀ a b, IsLaw a → IsLaw b → D (convolution b a) - D a ≤ D (convolution q p) - D p) ∧
      D (convolution q p) - D p ≤ privateInfo W Z ∧
      D uniform - D l ≤ D (convolution q p) - D p ∧
      ((∀ a, IsLaw a → D a ≤ D uniform) → privateInfo W Z = D uniform - D l) := by
  have cd := contD W Z hw
  obtain ⟨l,hl,hlo⟩ := (compactLaws G).exists_isMinOn (nonemptyLaws G) cd.continuousOn
  obtain ⟨p,q,hp,hq,best⟩ := maximum _ cd
  have up := trLe W Z hw p q hp hq
  rw [ident p q hq] at up
  have low := best l uniform hl uni
  rw [convUni hl] at low
  refine ⟨l,p,q,hl,hp,hq,fun _ ha => hlo ha,best,up,low,fun h => ?_⟩
  let A₀ : Encoder G := ⟨1,by decide,uniform,uni,fun _ => uniform,fun _ => uni⟩
  refine le_antisymm (csSup_le (show (Set.range (encoderValue W Z)).Nonempty from ⟨_,Set.mem_range_self A₀⟩) ?_) (low.trans up)
  rintro _ ⟨A,rfl⟩
  exact encUB W Z _ _ (fun _ ha => hlo ha) h A
lemma comm (a b c d : ℝ) : (a-b)-(c-d) = (a-c)-(b-d) := by ring
end WireProof
open WireProof
set_option maxHeartbeats 500000

/-- Theorem IV.1, pp.6–7: exact preprocessing identity, attained pair optimum,
uniform lower bound, and the source's sufficient equality condition. -/
theorem solution
    {G B E : Type*} [Group G] [Fintype G] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Nonempty B] [Nonempty E]
    (UB : ProjectiveRep G B) (UE : ProjectiveRep G E)
    (rhoB : Matrix B B ℂ) (rhoE : Matrix E E ℂ)
    (hB : QAlgorithms.IsDensityMatrix rhoB) (hE : QAlgorithms.IsDensityMatrix rhoE)
    (P1 P3 : G → ℝ) (h1 : IsLaw P1) (h3 : IsLaw P3) :
    let WB := orbit UB rhoB
    let WE := orbit UE rhoE
    let D := delta WB WE
    translatedValue WB WE P1 P3 = D (convolution P3 P1) - D P1 ∧
    ∃ Plo Q1 Q3 : G → ℝ, IsLaw Plo ∧ IsLaw Q1 ∧ IsLaw Q3 ∧
      (∀ P, IsLaw P → D Plo ≤ D P) ∧
      (∀ A B, IsLaw A → IsLaw B →
        D (convolution B A) - D A ≤ D (convolution Q3 Q1) - D Q1) ∧
      D (convolution Q3 Q1) - D Q1 ≤ privateInfo WB WE ∧
      D uniform - D Plo ≤ D (convolution Q3 Q1) - D Q1 ∧
      ((∀ P, IsLaw P → D P ≤ D uniform) → privateInfo WB WE = D uniform - D Plo) := by
  let WB := orbit UB rhoB
  let WE := orbit UE rhoE
  let D := delta WB WE
  have hw : IsWiretap WB WE := ⟨density UB rhoB hB,density UE rhoE hE⟩
  have ident (p q : G → ℝ) (hq : IsLaw q) :
      translatedValue WB WE p q = D (convolution q p) - D p := by
    exact (congrArg₂ (fun x y : ℝ => x-y) (trHolevo UB rhoB hB p q hq)
      (trHolevo UE rhoE hE p q hq)).trans (WireProof.comm _ _ _ _)
  exact ⟨ident P1 P3 h3,general WB WE hw ident⟩

end
