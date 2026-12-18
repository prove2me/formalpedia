-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P30.generalization_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T21:34:11.962487+00:00
-- url     : https://prove2.me/submissions/d3f50c3f-47ef-4bf2-85cc-94873628ab35

import Definitions.hex_08.hex_c3.Def_QAlgorithms_Papers_Independent_Support50_P30
noncomputable section
open MeasureTheory ProbabilityTheory Module Matrix Real QAlgorithms QAlgorithms.Papers.Independent.Support50.P30
open scoped ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace UniformQ
set_option maxHeartbeats 900000
variable {n : ℕ}
def H (n : ℕ) : Submodule ℝ (QnnOperator n) where
  carrier := {A | IsSelfAdjoint A ∧ PermutationEquivariant A}
  zero_mem' := ⟨IsSelfAdjoint.zero _,fun p => by simp⟩
  add_mem' := by
    rintro A B ⟨a,h⟩ ⟨b,k⟩
    exact ⟨a.add b,fun p => by rw [add_mul,mul_add,h p,k p]⟩
  smul_mem' := by
    rintro c A ⟨a,h⟩
    exact ⟨by simp [IsSelfAdjoint,star_smul,show star A = A from a],fun p => by rw [smul_mul_assoc,mul_smul_comm,h p]⟩

lemma tpos (ρ : QnnDensity n) (B : QnnOperator n) (hb : 0 ≤ B) :
    0 ≤ (ρ.val * B).trace.re := by
  obtain ⟨L,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
  rw [← mul_assoc,trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (ρ.property.1.mul_mul_conjTranspose_same L).trace_nonneg).1

lemma tup (ρ : QnnDensity n) (B : QnnOperator n) (hb : IsSelfAdjoint B) :
    (ρ.val * B).trace.re ≤ ‖B‖ := by
  have h := tpos ρ _ (sub_nonneg.mpr hb.le_algebraMap_norm_self)
  rw [mul_sub,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,trace_sub,
    trace_smul,ρ.property.2,Complex.sub_re] at h
  simpa using (sub_nonneg.mp h)
lemma tb (ρ : QnnDensity n) (B : H n) :
    |(ρ.val * B.val).trace.re| ≤ ‖B‖ := by
  have a : IsSelfAdjoint B.val := B.property.1
  have h := tup ρ _ a.neg
  rw [mul_neg,trace_neg,Complex.neg_re,norm_neg] at h
  exact abs_le.mpr ⟨neg_le.mp h,tup ρ _ a⟩

def changeObs (U O : QnnOperator n) := Uᴴ * O * U
lemma inH {U O : QnnOperator n} (hu : U ∈ unitaryFamily n) (ho : O.IsHermitian)
    (he : PermutationEquivariant O) : changeObs U O ∈ H n := by
  have l : Uᴴ * U = 1 := hu.1.1
  have r : U * Uᴴ = 1 := hu.1.2
  constructor
  · change (Uᴴ * O * U)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ho.eq,← mul_assoc]
    rfl
  intro p
  let P := qubitPermutationMatrix n p
  have k : Uᴴ * P = P * Uᴴ := by
    have t := congrArg (fun A => Uᴴ * A * Uᴴ) (hu.2 p)
    change Uᴴ * (U * P) * Uᴴ = Uᴴ * (P * U) * Uᴴ at t
    rw [← mul_assoc,l,one_mul, mul_assoc Uᴴ,mul_assoc P U,r,mul_one] at t
    exact t.symm
  unfold changeObs
  rw [mul_assoc _ U,hu.2 p,← mul_assoc, mul_assoc Uᴴ O, he p, ← mul_assoc Uᴴ _ O,
    show Uᴴ * qubitPermutationMatrix n p = _ from k, mul_assoc,mul_assoc,mul_assoc]
lemma obsNorm {U O : QnnOperator n} (hu : U ∈ unitaryFamily n) (ho : specNorm O ≤ 1) :
    ‖changeObs U O‖ ≤ 1 := by
  have e : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary hu.1
  unfold changeObs
  refine (norm_mul_le _ _).trans ?_
  rw [e,mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [← Matrix.star_eq_conjTranspose,norm_star,e,one_mul]
  exact ho
abbrev Bin := Bool × Bool
def typ (f : Fin n → Bin) : Sym Bin n :=
  ⟨(Finset.univ : Finset (Fin n)).val.map f,by simp⟩

lemma perm {f g : Fin n → Bin} (h : typ f = typ g) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, g (p i) = f i := by
  have card (b : Bin) : Fintype.card {i // f i = b} = Fintype.card {i // g i = b} := by
    have t := congrArg (fun a : Sym Bin n => a.val.count b) h
    simp only [typ,Multiset.count_map,← Finset.filter_val] at t
    simpa [Fintype.card_subtype,eq_comm (a:=b)] using! t
  let F (b : Bin) := Fintype.equivOfCardEq (card b)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight F).trans
    (Equiv.sigmaFiberEquiv g)),fun i => ?_⟩
  exact (F (f i) ⟨i,rfl⟩).property

lemma atPerm (A : H n) (p : Equiv.Perm (Fin n)) (x y : Qubits n) :
    A.val (x ∘ p) (y ∘ p) = A.val x y := by
  have h := congrFun (congrFun (A.property.2 p) x) (y ∘ p)
  have iff' (z : Qubits n) : x = (fun j => z (p.symm j)) ↔ z = x ∘ p := by
    constructor
    · intro e; rw [e]; ext i; simp
    · intro e; rw [e]; ext i; simp
  have a : (fun j => (y ∘ p) (p.symm j)) = y := by ext i; simp
  simp only [mul_apply,qubitPermutationMatrix,a,iff',mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h.symm

lemma dimension (n : ℕ) : finrank ℝ (H n) ≤ (n+3).choose 3 * 2 := by
  let r := Function.invFun (typ (n:=n))
  let L : H n →ₗ[ℝ] (Sym Bin n → ℂ) :=
    { toFun := fun A b => A.val (fun i => (r b i).1) (fun i => (r b i).2)
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }
  have ev (A : H n) (x y : Qubits n) : L A (typ (fun i => (x i,y i))) = A.val x y := by
    let f := fun i => (x i,y i)
    have t : typ (r (typ f)) = typ f := Function.invFun_eq ⟨f,rfl⟩
    obtain ⟨p,h⟩ := perm t
    have e : r (typ f) = f ∘ p := funext fun i => (h i).symm
    change A.val (fun i => (r (typ f) i).1) (fun i => (r (typ f) i).2) = _
    rw [e]; exact atPerm A p x y
  have inj : Function.Injective L := by
    intro A B h
    apply Subtype.ext
    ext x y : 1
    rw [← ev,← ev,h]
  apply (LinearMap.finrank_le_finrank_of_injective inj).trans
  rw [finrank_pi_fintype]
  simp only [Complex.finrank_real_complex,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Sym.card_sym_eq_choose]
  rw [show Fintype.card Bin + n - 1 = n+3 by simp [Bin]; omega,← Nat.choose_symm (show n ≤ n+3 by omega)]
  simp

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ s : Finset E, s.card ≤ 5^finrank ℝ E ∧ (∀ y ∈ s, ‖y‖ ≤ 2) ∧
      ∀ x : E, ‖x‖ ≤ 2 → ∃ y ∈ s, ‖x-y‖ < 1 := by
  classical
  let T := {m : ℕ | ∃ s : Finset E, s.card = m ∧ (∀ x ∈ s, ‖x‖ ≤ 2) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x-y‖}
  have ne : T.Nonempty := ⟨0,∅,by simp⟩
  have top : 5^finrank ℝ E ∈ upperBounds T := by
    rintro _ ⟨s,rfl,hs,sep⟩
    exact Besicovitch.card_le_of_separated s hs sep
  obtain ⟨s,hs,hb,sep⟩ := Nat.sSup_mem ne ⟨_,top⟩
  refine ⟨s,Besicovitch.card_le_of_separated s hb sep,hb,?_⟩
  intro x hx
  by_contra! h
  have h0 : x ∉ s := by intro e; have a := h x e; norm_num at a
  have big : s.card + 1 ∈ T := by
    refine ⟨insert x s, Finset.card_insert_of_notMem h0,?_,?_⟩
    · simpa using And.intro hx hb
    intro y hy z hz hn
    rcases Finset.mem_insert.mp hy with rfl | h1 <;> rcases Finset.mem_insert.mp hz with rfl | h2
    · contradiction
    · exact h z h2
    · rw [norm_sub_rev]; exact h y h1
    · exact sep _ h1 _ h2 hn
  have := le_csSup (show BddAbove T from ⟨_,top⟩) big
  omega

omit [FiniteDimensional ℝ E] in
lemma extend (s : Finset E) (hs : ∀ x : E, ‖x‖ ≤ 2 → ∃ y ∈ s, ‖x-y‖ < 1)
    (L : E →L[ℝ] ℝ) (t : ℝ) (ht : 0 ≤ t) (h : ∀ y ∈ s, L y ≤ t) :
    ‖L‖ ≤ t := by
  have upper (x : E) (hx : ‖x‖ = 1) : 2 * L x ≤ t + ‖L‖ := by
    obtain ⟨y,hy,hd⟩ := hs ((2:ℝ) • x) (by simp [norm_smul,hx])
    have b := (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) hd.le)
    rw [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs] at b
    linarith [(abs_le.mp b).2,h y hy]
  have b : ‖L‖ ≤ (t + ‖L‖)/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have a := upper (-x) (by simpa)
    rw [map_neg] at a
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [upper x hx]
  linarith
end
lemma scalar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : ℕ) (hm : 1 ≤ M) (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 2)
    (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin M => P))
      {xs | t < 1/(M:ℝ) * ∑ i, f (xs i) - ∫ x, f x ∂P} ≤
        ENNReal.ofReal (exp (-(M:ℝ)*t^2/8)) := by
  let μ := Measure.pi (fun _ : Fin M => P)
  let g := fun x => f x - ∫ y, f y ∂P
  let X := fun (i : Fin M) (xs : Fin M → Ω) => g (xs i)
  have mg : Measurable g := hf.sub measurable_const
  have h0 : HasSubgaussianMGF g 4 P := by
    have a := hasSubgaussianMGF_of_mem_Icc (a:= -2) (b:=2) hf.aemeasurable
      (ae_of_all P fun x => abs_le.mp (hb x))
    have eq : (‖(2:ℝ)- -2‖₊/2)^2 = 4 := by
      apply NNReal.eq
      norm_num
    rw [eq] at a
    exact a
  have ind : iIndepFun X μ := iIndepFun_pi (μ:=fun _ : Fin M => P)
    (X:=fun _ => g) (fun _ => mg.aemeasurable)
  have hX (i : Fin M) : HasSubgaussianMGF (X i) 4 μ := by
    have e := measurePreserving_eval (fun _ : Fin M => P) i
    exact HasSubgaussianMGF.of_map e.measurable.aemeasurable (X:=g) (by rw [e.map_eq];exact h0)
  have m : (0:ℝ) < M := by exact_mod_cast (show 0 < M from hm)
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind (s:=Finset.univ)
    (c:=fun _ => 4) (fun i _ => hX i) (mul_nonneg m.le ht)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  push_cast at H
  rw [show -((M:ℝ)*t)^2 / (2*(M*4:ℝ)) = -(M:ℝ)*t^2/8 by field_simp;ring] at H
  have v := ENNReal.ofReal_le_ofReal H
  rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at v
  refine (measure_mono ?_).trans v
  intro xs h
  simp only [Set.mem_ofPred_eq,X,g,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h ⊢
  field_simp at h
  linarith

def valQ (a : QnnDensity n → ℝ) (B : H n) (ρ : QnnDensity n) :=
  a ρ * (ρ.val * B.val).trace.re

lemma point (a : QnnDensity n → ℝ) (ha : ∀ x, |a x| ≤ 1) (B : H n) (ρ : QnnDensity n) :
    |valQ a B ρ| ≤ ‖B‖ := by
  unfold valQ
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha ρ)).trans (tb ρ B)

lemma ms {a : QnnDensity n → ℝ} (ma : Measurable a) (B : H n) : Measurable (valQ a B) := by
  have c : Continuous (fun ρ : QnnDensity n => (ρ.val * B.val).trace.re) :=
    Complex.continuous_re.comp (continuous_subtype_val.mul continuous_const).matrix_trace
  exact ma.mul c.measurable

variable {M : ℕ} {a : QnnDensity n → ℝ}
def diff (P : Measure (QnnDensity n)) [IsProbabilityMeasure P] (ma : Measurable a)
    (ha : ∀ x, |a x| ≤ 1) (xs : Fin M → QnnDensity n) : H n →ₗ[ℝ] ℝ where
  toFun B := 1/(M:ℝ) * ∑ i, valQ a B (xs i) - ∫ ρ, valQ a B ρ ∂P
  map_add' := by
    intro B C
    have hi (D : H n) : Integrable (valQ a D) P :=
      (integrable_const ‖D‖).mono' (ms ma D).aestronglyMeasurable
        (ae_of_all _ fun ρ => by rw [Real.norm_eq_abs];exact point a ha D ρ)
    have e : valQ a (B+C) = fun ρ => valQ a B ρ + valQ a C ρ := by
      ext ρ
      simp [valQ,mul_add]
    rw [e,integral_add (hi B) (hi C),Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c B
    have e : valQ a (c • B) = fun ρ => c * valQ a B ρ := by
      ext ρ
      simp [valQ,trace_smul]
      ring
    rw [e,integral_const_mul,← Finset.mul_sum]
    simp only [RingHom.id_apply,smul_eq_mul]
    ring

lemma tail (d M : ℕ) (hm : 1 ≤ M) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1)
    (k : ℕ) (hk : k ≤ 5^(d*2)) :
    (k:ℝ) * exp (-(M:ℝ)*(8*(√((d:ℝ)/M) + √(log (1/δ)/M)))^2/8) ≤ δ := by
  have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M from hm)
  have hlog : 0 ≤ log (1/δ) := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have h1 := Real.sq_sqrt (show 0 ≤ (d:ℝ)/M by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ log (1/δ)/M by positivity)
  have hs : (d:ℝ) + log (1/δ) ≤ M * (√((d:ℝ)/M) + √(log (1/δ)/M))^2 := by
    rw [mul_comm,← div_le_iff₀ hM,add_div]
    nlinarith [mul_nonneg (sqrt_nonneg ((d:ℝ)/M)) (sqrt_nonneg (log (1/δ)/M))]
  refine (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 5^(d*2) by exact_mod_cast hk) (exp_pos _).le).trans ?_
  rw [← exp_log (show (0:ℝ) < 5 by norm_num),← exp_nat_mul,← exp_add]
  apply (Real.le_log_iff_exp_le hd).mp
  push_cast
  have b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)
  rw [one_div,log_inv] at hs hlog ⊢
  linarith only [hs,hlog,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

lemma ident (P : Measure (QnnDensity n)) [IsProbabilityMeasure P] (ma : Measurable a)
    (ha : ∀ x, |a x| ≤ 1) (xs : Fin M → QnnDensity n)
    (O U : QnnOperator n) (h : changeObs U O ∈ H n) :
    diff P ma ha xs ⟨changeObs U O,h⟩ =
      empiricalRisk a O U xs - qnnPopulationRisk P a O U := by
  have e (ρ : QnnDensity n) : valQ a ⟨changeObs U O,h⟩ ρ = a ρ * qnnLoss U ρ.val O := by
    unfold valQ qnnLoss changeObs
    simp only [mul_assoc]
    rw [trace_mul_comm U]
    simp only [mul_assoc]
  change 1/(M:ℝ) * ∑ i, valQ a ⟨changeObs U O,h⟩ (xs i) - ∫ ρ, valQ a ⟨changeObs U O,h⟩ ρ ∂P = _
  simp only [e,empiricalRisk,qnnPopulationRisk]
end UniformQ
open UniformQ
set_option maxHeartbeats 900000

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ), 2 ≤ n → 1 ≤ M →
    ∀ (P : Measure (QnnDensity n)), IsProbabilityMeasure P →
    ∀ (a : QnnDensity n → ℝ), Measurable a → (∀ rho, |a rho| ≤ 1) →
    ∀ (O : QnnOperator n), O.IsHermitian → PermutationEquivariant O → specNorm O ≤ 1 →
    ∀ deltaConf : ℝ, 0 < deltaConf → deltaConf < 1 →
      (Measure.pi (fun _ : Fin M => P))
        (generalizationEvent P a O
          (C * (Real.sqrt (((n + 3).choose 3 : ℝ) / (M : ℝ)) +
            Real.sqrt (Real.log (1 / deltaConf) / (M : ℝ))))) ≥
        ENNReal.ofReal (1 - deltaConf) := by
  refine ⟨8,by norm_num,?_⟩
  intro n M _ hm P hP a ma ha O ho he hb δ hd hd'
  let d := (n+3).choose 3
  let t := 8*(√((d:ℝ)/M) + √(log (1/δ)/M))
  have ht : 0 ≤ t := by unfold t; positivity
  let μ := Measure.pi (fun _ : Fin M => P)
  obtain ⟨s,hc,hs,hnet⟩ := net (H n)
  let bad := fun B : H n => {xs : Fin M → QnnDensity n | t < diff P ma ha xs B}
  let E := ⋃ B ∈ s, bad B
  have low : μ E ≤ ENNReal.ofReal δ := by
    calc
      _ ≤ ∑ B ∈ s, μ (bad B) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _B ∈ s, ENNReal.ofReal (exp (-(M:ℝ)*t^2/8)) := by
        apply Finset.sum_le_sum
        intro B hB
        exact scalar P M hm (valQ a B) (ms ma B) (fun ρ => (point a ha B ρ).trans (hs B hB)) t ht
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (UniformQ.tail d M hm δ hd hd' _
          (hc.trans (Nat.pow_le_pow_right (by decide) (dimension n))))
  have cover : Set.univ ⊆ generalizationEvent P a O t ∪ E := by
    intro xs _
    by_cases hx : xs ∈ E
    · exact Or.inr hx
    left
    let L := (diff P ma ha xs).toContinuousLinearMap
    have good : ‖L‖ ≤ t := by
      apply UniformQ.extend s hnet L t ht
      intro B hB
      exact le_of_not_gt fun h => hx (Set.mem_iUnion₂.mpr ⟨B,hB,h⟩)
    intro U hu
    let B : H n := ⟨changeObs U O,inH hu ho he⟩
    have bd := (L.le_opNorm B).trans ((mul_le_of_le_one_right (norm_nonneg L) (obsNorm hu hb)).trans good)
    rw [abs_sub_comm,← ident P ma ha xs O U (inH hu ho he)]
    exact bd
  rw [ge_iff_le,ENNReal.ofReal_sub _ hd.le,ENNReal.ofReal_one,tsub_le_iff_right]
  calc
    1 = μ Set.univ := measure_univ.symm
    _ ≤ _ := (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add le_rfl low))

end
