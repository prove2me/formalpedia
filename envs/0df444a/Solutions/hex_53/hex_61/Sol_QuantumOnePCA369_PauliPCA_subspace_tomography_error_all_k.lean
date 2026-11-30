-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.subspace_tomography_error_all_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:51:29.926229+00:00
-- url     : https://prove2.me/submissions/46ce0474-1f3c-4b67-a2f3-abf05d2daeb0

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_91.hex_3b.Def_MITMSynthesis_Timed
import Definitions.hex_5e.hex_2e.Def_QuantumOnePCA369_PauliPCA_Cost
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii
import Definitions.hex_00.hex_fb.Def_QuantumOnePCA369_PauliPCA_ProjectedPauli
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_20.hex_0b.Def_QuantumOnePCA369_PauliPCA_SubspaceTomography
import Theorems.hex_c3.hex_d1.Thm_QuantumOnePCA369_PauliPCA_estimator_unbiased
import Theorems.hex_4b.hex_7b.Thm_QuantumOnePCA369_PauliPCA_estimator_second_moment
import Theorems.hex_03.hex_97.Thm_QuantumOnePCA369_PauliPCA_projected_pauli_correct
import Theorems.hex_43.hex_ef.Thm_QuantumOnePCA369_PauliPCA_lepskii_estimate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace TOMO
structure RoundLaw (S : Type) [Fintype S] where
  w : S → ℝ
  nonneg : ∀ s, 0 ≤ w s
  sum_one : ∑ s, w s = 1
namespace RoundLaw
variable {S : Type} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
noncomputable def pmf (L : RoundLaw S) : PMF S :=
  PMF.ofFintype (fun s => ENNReal.ofReal (L.w s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => L.nonneg s), L.sum_one, ENNReal.ofReal_one])
noncomputable def μ (L : RoundLaw S) : Measure S := L.pmf.toMeasure
instance (L : RoundLaw S) : IsProbabilityMeasure L.μ := by unfold μ; infer_instance
noncomputable def P (L : RoundLaw S) : Measure (ℕ → S) :=
  Measure.infinitePi (fun _ : ℕ => L.μ)
instance (L : RoundLaw S) : IsProbabilityMeasure L.P := by unfold P; infer_instance
lemma μ_singleton (L : RoundLaw S) (s : S) : L.μ {s} = ENNReal.ofReal (L.w s) := by
  unfold μ; rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)]; rfl
lemma integral_μ (L : RoundLaw S) (g : S → ℂ) :
    ∫ s, g s ∂L.μ = ∑ s, (L.w s : ℂ) * g s := by
  unfold μ; rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show L.pmf s = ENNReal.ofReal (L.w s) from rfl, ENNReal.toReal_ofReal (L.nonneg s),
    Complex.real_smul]
def pre (R : ℕ) (ω : ℕ → S) : Fin R → S := fun r => ω r
omit [Fintype S] [DiscreteMeasurableSpace S] in
lemma measurable_pre (R : ℕ) : Measurable (pre (S := S) R) := by
  unfold pre; fun_prop
lemma P_pre_singleton (L : RoundLaw S) (R : ℕ) (v : Fin R → S) :
    L.P (pre R ⁻¹' {v}) = ENNReal.ofReal (∏ r, L.w (v r)) := by
  classical
  have hset : pre R ⁻¹' {v} = Set.pi (↑(Finset.range R))
      (fun i => if h : i < R then ({v ⟨i, h⟩} : Set S) else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range,
      Set.mem_Iio, pre]
    constructor
    · rintro rfl i hi; rw [dif_pos hi]; rfl
    · intro h; funext r; have := h r r.isLt; rw [dif_pos r.isLt] at this; exact this
  rw [hset, P]
  have hpi := Measure.infinitePi_pi (X := fun _ : ℕ => S) (μ := fun _ : ℕ => L.μ)
    (s := Finset.range R)
    (t := fun i => if h : i < R then ({v ⟨i, h⟩} : Set S) else Set.univ)
    (fun i _ => MeasurableSet.of_discrete)
  rw [hpi]
  rw [Finset.prod_range (fun i => L.μ (if h : i < R then ({v ⟨i, h⟩} : Set S) else Set.univ))]
  rw [ENNReal.ofReal_prod_of_nonneg (fun r _ => L.nonneg _)]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [dif_pos r.isLt, μ_singleton]
lemma sum_ite_eq_P (L : RoundLaw S) (R : ℕ) (E : (Fin R → S) → Prop) [DecidablePred E] :
    ∑ v, (if E v then ∏ r, L.w (v r) else 0) = (L.P (pre R ⁻¹' {v | E v})).toReal := by
  classical
  have : ({v | E v} : Set (Fin R → S)) = ↑(Finset.univ.filter E) := by ext; simp
  rw [this, ← sum_measure_preimage_singleton _
    (fun _ _ => measurable_pre R (MeasurableSet.singleton _))]
  rw [ENNReal.toReal_sum (fun v _ => by rw [P_pre_singleton]; exact ENNReal.ofReal_ne_top)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [P_pre_singleton, ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ => L.nonneg _)]
  · rfl
lemma sum_prod_mul_eq_integral (L : RoundLaw S) (R : ℕ) (F : (Fin R → S) → ℂ) :
    ∑ v, ((∏ r, L.w (v r) : ℝ) : ℂ) * F v = ∫ ω, F (pre R ω) ∂L.P := by
  rw [← integral_map (measurable_pre R).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable]
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [measureReal_def, Measure.map_apply (measurable_pre R) (MeasurableSet.singleton _),
    P_pre_singleton, ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ => L.nonneg _),
    Complex.real_smul]
omit [DiscreteMeasurableSpace S] in
lemma map_eval (L : RoundLaw S) (j : ℕ) : L.P.map (fun ω => ω j) = L.μ :=
  Measure.infinitePi_map_eval (fun _ : ℕ => L.μ) j
lemma integral_eval (L : RoundLaw S) (j : ℕ) (g : S → ℂ) :
    ∫ ω, g (ω j) ∂L.P = ∑ s, (L.w s : ℂ) * g s := by
  rw [← integral_μ]
  calc ∫ ω, g (ω j) ∂L.P = ∫ s, g s ∂(L.P.map (fun ω => ω j)) :=
        (integral_map (measurable_pi_apply j).aemeasurable
          (measurable_of_countable g).aestronglyMeasurable).symm
    _ = ∫ s, g s ∂L.μ := by rw [map_eval]
lemma sum_prod_marg (L : RoundLaw S) (R : ℕ) (r : Fin R) (g : S → ℂ) :
    ∑ v : Fin R → S, ((∏ r', L.w (v r') : ℝ) : ℂ) * g (v r) = ∑ s, (L.w s : ℂ) * g s := by
  rw [sum_prod_mul_eq_integral L R (fun v => g (v r))]
  exact integral_eval L r g
lemma integrable_eval (L : RoundLaw S) (j : ℕ) (g : S → ℂ) :
    Integrable (fun ω => g (ω j)) L.P := by
  have hm : MeasurePreserving (fun ω : ℕ → S => ω j) L.P L.μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => L.μ) j
  exact hm.integrable_comp_of_integrable (Integrable.of_finite (f := g))
lemma iIndep {E : Type*} [MeasurableSpace E] (L : RoundLaw S) (F : S → E) :
    iIndepFun (fun j (ω : ℕ → S) => F (ω j)) L.P := by
  unfold P
  exact iIndepFun_infinitePi (P := fun _ : ℕ => L.μ) (X := fun _ => F)
    (fun _ => measurable_of_countable _)
lemma identDistrib {E : Type*} [MeasurableSpace E] (L : RoundLaw S) (F : S → E) (j : ℕ) :
    IdentDistrib (fun ω : ℕ → S => F (ω j)) (fun ω => F (ω 0)) L.P L.P where
  aemeasurable_fst := ((measurable_of_countable F).comp (measurable_pi_apply j)).aemeasurable
  aemeasurable_snd := ((measurable_of_countable F).comp (measurable_pi_apply 0)).aemeasurable
  map_eq := by
    have h : ∀ i, L.P.map (fun ω => F (ω i)) = L.μ.map F := fun i => by
      rw [← map_eval L i, Measure.map_map (measurable_of_countable F) (measurable_pi_apply i)]
      rfl
    rw [h, h]
lemma measurable_eval {E : Type*} [MeasurableSpace E] (F : S → E) (j : ℕ) :
    Measurable (fun ω : ℕ → S => F (ω j)) :=
  (measurable_of_countable F).comp (measurable_pi_apply j)
end RoundLaw
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide
lemma zval1 : (1 : ZMod 2).val = 1 := rfl
lemma zoneone : (1 : ZMod 2) + 1 = 0 := rfl
lemma zone_ne : (1 : ZMod 2) ≠ 0 := by decide
lemma zzero_ne : (0 : ZMod 2) ≠ 1 := by decide
lemma sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) :
    ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f
lemma tensorQ_conjTranspose {n : ℕ} (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorQ M)ᴴ = tensorQ (fun j => (M j)ᴴ) := by
  ext a b
  simp [tensorQ, Matrix.conjTranspose_apply, star_prod]
lemma obs_herm (b : PauliBasis) : b.obsᴴ = b.obs := by
  cases b <;> ext u v <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.obs, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, sgn, zval1,
      zoneone, zone_ne, zzero_ne]
lemma sgn_star (y : ZMod 2) : star (sgn y) = sgn y := by
  rcases zmod2_cases y with rfl | rfl <;> simp [sgn, zval1]
lemma proj_herm (b : PauliBasis) (y : ZMod 2) : (b.proj y)ᴴ = b.proj y := by
  unfold PauliBasis.proj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    obs_herm, Matrix.conjTranspose_one, sgn_star]
  simp
lemma born_cast {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : ρ.IsHermitian)
    (θ : PauliSetting n) (y : Bits n) :
    ((bornProb ρ θ y : ℝ) : ℂ) = (ρ * tensorQ (fun j => (θ j).proj (y j))).trace := by
  unfold bornProb
  apply Complex.conj_eq_iff_re.mp
  change star _ = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, tensorQ_conjTranspose, hρ.eq]
  simp only [proj_herm]
  exact Matrix.trace_mul_comm _ _
lemma tensor_sum {n : ℕ} (θ : PauliSetting n) (h : Fin n → ZMod 2 → ℂ) :
    ∑ y : Bits n, (∏ i, h i (y i)) • tensorQ (fun i => (θ i).proj (y i)) =
      tensorQ (fun i => ∑ β, h i β • (θ i).proj β) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorQ]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]
lemma tensorQ_one {n : ℕ} :
    tensorQ (fun _ : Fin n => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext a b
  simp only [tensorQ, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  congr 1
lemma proj_sum (b : PauliBasis) : ∑ β, b.proj β = 1 := by
  rw [sum_zmod2]
  simp only [PauliBasis.proj, sgn, ZMod.val_zero, zval1, pow_zero, pow_one, one_smul, neg_smul]
  rw [← smul_add]
  ext u v; simp [Matrix.add_apply, Matrix.smul_apply]; ring
theorem born_sum_one_c {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : IsDensity ρ)
    (θ : PauliSetting n) : ∑ y, ((bornProb ρ θ y : ℝ) : ℂ) = 1 := by
  simp only [born_cast hρ.1.isHermitian]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum]
  have := tensor_sum θ (fun _ _ => 1)
  simp only [Finset.prod_const_one, one_smul] at this
  rw [this]
  simp only [proj_sum, tensorQ_one, Matrix.mul_one, hρ.2]
theorem born_sum_one {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : IsDensity ρ)
    (θ : PauliSetting n) : ∑ y, bornProb ρ θ y = 1 := by
  have := born_sum_one_c hρ θ
  rw [← Complex.ofReal_sum] at this
  exact_mod_cast this
noncomputable def pvec : PauliBasis → ZMod 2 → ZMod 2 → ℂ
  | .Z, y => fun a => if a = y then 1 else 0
  | .X, y => fun a => sgn (a * y)
  | .Y, y => fun a => if a = 0 then 1 else Complex.I * sgn y
noncomputable def pcoef : PauliBasis → ℝ
  | .Z => 1
  | .X => 1 / 2
  | .Y => 1 / 2
lemma pcoef_nonneg (b : PauliBasis) : 0 ≤ pcoef b := by
  cases b <;> norm_num [pcoef]
lemma proj_rank_one (b : PauliBasis) (y : ZMod 2) :
    b.proj y = ((pcoef b : ℝ) : ℂ) • Matrix.vecMulVec (pvec b y) (star (pvec b y)) := by
  cases b <;> ext u v <;>
    rcases zmod2_cases y with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.proj, PauliBasis.obs, pauliX, pauliY, pauliZ, pvec, pcoef, sgn, zval1,
      zoneone, zone_ne, zzero_ne, Matrix.vecMulVec_apply] <;> norm_num [Complex.ext_iff]
theorem born_nonneg {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : ρ.PosSemidef)
    (θ : PauliSetting n) (y : Bits n) : 0 ≤ bornProb ρ θ y := by
  set V : Bits n → ℂ := fun a => ∏ j, pvec (θ j) (y j) (a j) with hV
  have ht : tensorQ (fun j => (θ j).proj (y j)) =
      ((∏ j, pcoef (θ j) : ℝ) : ℂ) • Matrix.vecMulVec V (star V) := by
    ext a b
    simp only [tensorQ, proj_rank_one, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.star_apply, hV, star_prod, Complex.ofReal_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hq : (ρ * Matrix.vecMulVec V (star V)).trace = star V ⬝ᵥ (ρ *ᵥ V) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  unfold bornProb
  rw [ht, Matrix.mul_smul, Matrix.trace_smul, hq, smul_eq_mul, Complex.re_ofReal_mul]
  apply mul_nonneg (Finset.prod_nonneg fun j _ => pcoef_nonneg _)
  have h0 := hρ.dotProduct_mulVec_nonneg V
  exact (Complex.nonneg_iff.mp h0).1
end TOMO
end QuantumOnePCA369.PauliPCA
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open MeasureTheory ProbabilityTheory MITMSynthesis
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace TOMO
lemma bind_val {α β : Type} (x : Timed α) (f : α → Timed β) : (x >>= f).val = (f x.val).val := rfl
lemma pure_val {α : Type} (a : α) : (pure a : Timed α).val = a := rfl
lemma op_val {α : Type} (a : α) : (op a).val = a := rfl
lemma tab_val {ι α : Type} [Fintype ι] (f : ι → Timed α) : (tab f).val = fun i => (f i).val := rfl
lemma sumC_val {ι β : Type} [Fintype ι] [AddCommMonoid β] (f : ι → Timed β) :
    (sumC f).val = ∑ i, (f i).val := rfl
lemma foldC_val {α β : Type} (f : β → α → Timed β) (l : List α) (b : β) :
    (foldC f l b).val = l.foldl (fun b a => (f b a).val) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a as ih => exact ih (f b a).val
lemma foldl_update {α K V : Type} [DecidableEq K] [AddCommMonoid V] (key : α → K)
    (t : α → K → V) (l : List α) (acc : K → V) :
    l.foldl (fun acc a => Function.update acc (key a) (acc (key a) + t a (key a))) acc =
      fun s => acc s + (l.map (fun a => if key a = s then t a s else 0)).sum := by
  induction l generalizing acc with
  | nil => funext s; simp
  | cons a as ih =>
    rw [List.foldl_cons, ih]
    funext s
    simp only [List.map_cons, List.sum_cons]
    by_cases h : key a = s
    · subst h; simp [add_assoc]
    · rw [Function.update_of_ne (Ne.symm h), if_neg h, zero_add]
lemma foldl_update' {α K V : Type} [DecidableEq K] [AddCommMonoid V]
    (f : (K → V) → α → (K → V)) (key : α → K)
    (t : α → K → V) (hf : ∀ acc a, f acc a = Function.update acc (key a) (acc (key a) + t a (key a)))
    (l : List α) (acc : K → V) :
    l.foldl f acc = fun s => acc s + (l.map (fun a => if key a = s then t a s else 0)).sum := by
  have : f = fun acc a => Function.update acc (key a) (acc (key a) + t a (key a)) := by
    funext acc a; exact hf acc a
  subst this
  exact foldl_update key t l acc
lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, zval1, zoneone]
lemma sgn_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]
lemma sgn_ite (P : Prop) [Decidable P] (b : ZMod 2) :
    sgn (if P then 0 else b) = if P then 1 else sgn b := by
  split_ifs <;> simp [sgn]
noncomputable def est (n ℓ m k₀ : ℕ) (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (a : SymF2 m × Bits m) (o : Bits m × Bits ℓ → Bits n) (s : Bits ℓ) :
    Matrix (Fin k₀) (Fin k₀) ℂ :=
  ∑ j : Bits ℓ, ((2 : ℂ) ^ ℓ)⁻¹ • ∑ x : Bits m,
    ((if prefixBits ℓ (o (x, j)) = s then (1 : ℂ) else 0) *
        pauliOutcome ℓ m x (a.1.1.mulVec x + a.2) (o (x, j))) •
      (alg2Round ℓ m k₀ a.1.1 a.2 U).val s x
lemma rounds_val (n ℓ m k₀ R : ℕ) (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (rnd : Fin R → SymF2 m × Bits m) (out : Fin R → Bits m → Bits ℓ → Bits n) (r : Fin R)
    (s : Bits ℓ) :
    (alg3Rounds n ℓ m k₀ R U rnd out).val r s =
      est n ℓ m k₀ U (rnd r) (fun xj => out r xj.1 xj.2) s := by
  simp only [alg3Rounds, bind_val, tab_val]
  refine (congrFun (foldC_val _ _ _) s).trans ?_
  refine (congrFun (foldl_update' _ (fun xj : Bits m × Bits ℓ => prefixBits ℓ (out r xj.1 xj.2))
    (fun xj k => (sgn (∑ t, if xj.1 t = 0 ∧ (((rnd r).1.1.mulVec xj.1 + (rnd r).2) t = 0) then 0
                    else suffixBits ℓ m (out r xj.1 xj.2) t) * ((2 : ℂ) ^ ℓ)⁻¹) •
        (alg2Round ℓ m k₀ (rnd r).1.1 (rnd r).2 U).val k xj.1)
    (by intro acc xj; rfl) _ _) s).trans ?_
  change (0 : Matrix (Fin k₀) (Fin k₀) ℂ) + _ = _
  rw [zero_add, Finset.sum_map_toList]
  unfold est
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpar : sgn (∑ t, if x t = 0 ∧ (((rnd r).1.1.mulVec x + (rnd r).2) t = 0) then 0
                    else suffixBits ℓ m (out r x j) t) =
      pauliOutcome ℓ m x ((rnd r).1.1.mulVec x + (rnd r).2) (out r x j) := by
    rw [sgn_sum]; simp only [sgn_ite]; rfl
  simp only
  rw [hpar]
  split_ifs with h
  · rw [smul_smul]; congr 1; ring
  · simp
lemma output_eq (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
    (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) (s : Bits ℓ) :
    (alg3Protocol ch n ℓ m k₀ k M p δ U).output rnd out s =
      (lepskii ch k₀ M (alg3BetaMin ℓ k p) (alg3BetaMax k) (δ / 2 ^ ℓ)
        (fun r => if h : r < alg3R ℓ k M p then
          est n ℓ m k₀ U (rnd ⟨r, h⟩) (fun xj => out (⟨r, h⟩, xj.1, xj.2)) s else 0)).val := by
  simp only [PauliProtocol.output, alg3Protocol, alg3Decode, bind_val, tab_val, op_val, rounds_val]
lemma funCalc_val (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).val = fun i j => ∑ l, (ch.eig d A).2 i l * (g ((ch.eig d A).1 l) : ℂ) *
      star ((ch.eig d A).2 j l) := rfl
lemma herm_funcalc {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) (g : Fin d → ℝ) :
    Matrix.IsHermitian (Matrix.of fun i j => ∑ l, V i l * (g l : ℂ) * star (V j l)) := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [Matrix.of_apply, star_sum, star_mul', star_star, Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.conj_conj]
  ring
lemma herm_avg {d M : ℕ} (Y : Fin M → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ m, (Y m).IsHermitian) :
    Matrix.IsHermitian (Matrix.of fun a b => (M : ℂ)⁻¹ * ∑ m, Y m a b) := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [Matrix.of_apply, star_mul', star_sum, star_inv₀, star_natCast]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (hY m).apply i j
lemma lepskii_herm (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) : (lepskii ch d M βmin2 βmax2 δ X).val.IsHermitian := by
  simp only [lepskii, bind_val, pure_val]
  generalize (findFirstC _).val = i0
  change Matrix.IsHermitian (Matrix.of fun a b => (M : ℂ)⁻¹ * ∑ m : Fin M,
    (funCalcC ch (clip (Real.sqrt (M * (2 ^ (i0 : ℕ) * βmin2) /
      Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ)))) (X ((i0 : ℕ) * M + m))).val a b)
  apply herm_avg
  intro m
  exact herm_funcalc _ _
def RS (n ℓ m : ℕ) : Type := (SymF2 m × Bits m) × (Bits m × Bits ℓ → Bits n)
instance (n ℓ m : ℕ) : Fintype (RS n ℓ m) :=
  inferInstanceAs (Fintype ((SymF2 m × Bits m) × (Bits m × Bits ℓ → Bits n)))
instance (n ℓ m : ℕ) : MeasurableSpace (RS n ℓ m) := ⊤
instance (n ℓ m : ℕ) : DiscreteMeasurableSpace (RS n ℓ m) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
noncomputable def w1 (n ℓ m : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (ω : RS n ℓ m) : ℝ :=
  (Fintype.card (SymF2 m × Bits m) : ℝ)⁻¹ *
    ∏ xj : Bits m × Bits ℓ,
      bornProb ρ (alg3Setting n ℓ m xj.1 (ω.1.1.1.mulVec xj.1 + ω.1.2)) (ω.2 xj)
lemma card_rand_pos (m : ℕ) : 0 < Fintype.card (SymF2 m × Bits m) :=
  Fintype.card_pos_iff.2 ⟨(⟨0, Matrix.isSymm_zero⟩, 0)⟩
noncomputable def law (n ℓ m : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ) :
    RoundLaw (RS n ℓ m) where
  w := w1 n ℓ m ρ
  nonneg ω := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun xj _ => born_nonneg hρ.1 _ _)
  sum_one := by
    unfold w1
    change ∑ ω : (SymF2 m × Bits m) × (Bits m × Bits ℓ → Bits n), _ = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    have h1 : ∀ a : SymF2 m × Bits m, ∑ o : Bits m × Bits ℓ → Bits n,
        ∏ xj : Bits m × Bits ℓ,
          bornProb ρ (alg3Setting n ℓ m xj.1 (a.1.1.mulVec xj.1 + a.2)) (o xj) = 1 := by
      intro a
      rw [← Fintype.prod_sum (fun (xj : Bits m × Bits ℓ) (y : Bits n) =>
        bornProb ρ (alg3Setting n ℓ m xj.1 (a.1.1.mulVec xj.1 + a.2)) y)]
      simp [born_sum_one hρ]
    simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := card_rand_pos m
    field_simp
def toRun {n ℓ m R : ℕ} (v : Fin R → RS n ℓ m) :
    (Fin R → SymF2 m × Bits m) × (Fin R × Bits m × Bits ℓ → Bits n) :=
  (fun r => (v r).1, fun c => (v c.1).2 c.2)
def runEquiv (n ℓ m R : ℕ) :
    (Fin R → RS n ℓ m) ≃ (Fin R → SymF2 m × Bits m) × (Fin R × Bits m × Bits ℓ → Bits n) where
  toFun := toRun
  invFun q := fun r => (q.1 r, fun xj => q.2 (r, xj))
  left_inv _ := rfl
  right_inv _ := rfl
lemma weight_eq (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (v : Fin (alg3R ℓ k M p) → RS n ℓ m) :
    (alg3Protocol ch n ℓ m k₀ k M p δ U).weight ρ (toRun v).1 (toRun v).2 =
      ∏ r, w1 n ℓ m ρ (v r) := by
  have hc : Fintype.card (alg3Protocol ch n ℓ m k₀ k M p δ U).Rand =
      Fintype.card (SymF2 m × Bits m) ^ alg3R ℓ k M p := by
    show Fintype.card (Fin (alg3R ℓ k M p) → SymF2 m × Bits m) = _
    simp only [Fintype.card_fun, Fintype.card_fin]
  unfold PauliProtocol.weight w1
  rw [hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, inv_pow]
  congr 1
  exact Fintype.prod_prod_type _
open Classical in
lemma prob_eq (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (E : (Fin (alg3R ℓ k M p) → SymF2 m × Bits m) →
      (Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) → Prop) :
    (alg3Protocol ch n ℓ m k₀ k M p δ U).prob ρ E =
      ∑ v : Fin (alg3R ℓ k M p) → RS n ℓ m,
        if E (toRun v).1 (toRun v).2 then ∏ r, w1 n ℓ m ρ (v r) else 0 := by
  unfold PauliProtocol.prob
  change (∑ r : Fin (alg3R ℓ k M p) → SymF2 m × Bits m,
    ∑ y : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n,
      if E r y then (alg3Protocol ch n ℓ m k₀ k M p δ U).weight ρ r y else 0) = _
  rw [← Fintype.sum_prod_type' (γ := ℝ), ← (runEquiv n ℓ m (alg3R ℓ k M p)).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if E (toRun v).1 (toRun v).2 then
    (alg3Protocol ch n ℓ m k₀ k M p δ U).weight ρ (toRun v).1 (toRun v).2 else 0) = _
  rw [weight_eq]
lemma expect_apply (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ) {κ : Type}
    (f : (Fin (alg3R ℓ k M p) → SymF2 m × Bits m) →
      (Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) → Matrix κ κ ℂ) (a b : κ) :
    (alg3Protocol ch n ℓ m k₀ k M p δ U).expect ρ f a b =
      ∑ v : Fin (alg3R ℓ k M p) → RS n ℓ m,
        ((∏ r, w1 n ℓ m ρ (v r) : ℝ) : ℂ) * f (toRun v).1 (toRun v).2 a b := by
  unfold PauliProtocol.expect
  change (∑ r : Fin (alg3R ℓ k M p) → SymF2 m × Bits m,
    ∑ y : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n,
      (((alg3Protocol ch n ℓ m k₀ k M p δ U).weight ρ r y : ℝ) : ℂ) • f r y) a b = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Fintype.sum_prod_type' (γ := ℂ), ← (runEquiv n ℓ m (alg3R ℓ k M p)).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (((alg3Protocol ch n ℓ m k₀ k M p δ U).weight ρ (toRun v).1 (toRun v).2 : ℝ) : ℂ) *
    f (toRun v).1 (toRun v).2 a b = _
  rw [weight_eq]
end TOMO
end QuantumOnePCA369.PauliPCA
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open MeasureTheory ProbabilityTheory MITMSynthesis
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace TOMO
noncomputable def sitePauli (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (if a = 1 ∧ b = 1 then Complex.I else 1) • pauliXZ a b
lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [ZMod.val_add, I_pow_mod, pow_add]
lemma iPow_zero : iPow 0 = 1 := by simp [iPow]
lemma iPow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    iPow (∑ i ∈ s, f i) = ∏ i ∈ s, iPow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, iPow_add, ih]
lemma iPow_bit (a b : ZMod 2) :
    iPow ((a.val * b.val : ZMod 4)) = if a = 1 ∧ b = 1 then Complex.I else 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 1 from by decide]
    simp
lemma tensorQ_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorQ (fun j => c j • M j) = (∏ j, c j) • tensorQ M := by
  ext a b; simp [tensorQ, Finset.prod_mul_distrib]
lemma pauli_eq_tensor {m : ℕ} (x z : Bits m) :
    pauli x z = tensorQ (fun t => sitePauli (x t) (z t)) := by
  unfold pauli sitePauli dot4
  rw [tensorQ_smul, iPow_sum]
  simp only [iPow_bit]
lemma sitePauli_herm (a b : ZMod 2) : (sitePauli a b)ᴴ = sitePauli a b := by
  ext u v
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [sitePauli, pauliXZ, pauliX, pauliZ, sgn, Matrix.mul_apply, Matrix.conjTranspose_apply,
      zval1, zoneone, zone_ne, zzero_ne, sum_zmod2]
lemma pauli_herm {m : ℕ} (x z : Bits m) : (pauli x z)ᴴ = pauli x z := by
  rw [pauli_eq_tensor, tensorQ_conjTranspose]
  simp only [sitePauli_herm]
lemma pi_herm (ℓ m k₀ : ℕ) (a : SymF2 m × Bits m) (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (s : Bits ℓ) (x : Bits m) : ((alg2Round ℓ m k₀ a.1.1 a.2 U).val s x)ᴴ =
      (alg2Round ℓ m k₀ a.1.1 a.2 U).val s x := by
  have h := projected_pauli_correct ℓ m k₀ 1 (fun _ => a.1) (fun _ => a.2) U 0 s x
  change (alg2Round ℓ m k₀ a.1.1 a.2 U).val s x = _ at h
  rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    pauli_herm, Matrix.mul_assoc]
lemma pauliOutcome_star {n : ℕ} (ℓ m : ℕ) (x z : Bits m) (y : Bits n) :
    star (pauliOutcome ℓ m x z y) = pauliOutcome ℓ m x z y := by
  unfold pauliOutcome
  rw [star_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · simp
  · exact sgn_star _
lemma est_herm (n ℓ m k₀ : ℕ) (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (a : SymF2 m × Bits m) (o : Bits m × Bits ℓ → Bits n) (s : Bits ℓ) :
    (est n ℓ m k₀ U a o s).IsHermitian := by
  unfold est Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp [star_inv₀, star_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul, pi_herm, star_mul', pauliOutcome_star]
  congr 2
  split_ifs <;> simp
noncomputable def gj (n ℓ m k₀ : ℕ) (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (j s : Bits ℓ)
    (ω : RS n ℓ m) : Matrix (Fin k₀) (Fin k₀) ℂ :=
  ∑ x : Bits m, ((if prefixBits ℓ (ω.2 (x, j)) = s then (1 : ℂ) else 0) *
        pauliOutcome ℓ m x (ω.1.1.1.mulVec x + ω.1.2) (ω.2 (x, j))) •
      (alg2Round ℓ m k₀ ω.1.1.1 ω.1.2 U).val s x
lemma est_eq (n ℓ m k₀ : ℕ) (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ω : RS n ℓ m)
    (s : Bits ℓ) : est n ℓ m k₀ U ω.1 ω.2 s = ∑ j, ((2 : ℂ) ^ ℓ)⁻¹ • gj n ℓ m k₀ U j s ω := rfl
lemma marg_alg3 (n ℓ m R : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ) (r : Fin R)
    (g : RS n ℓ m → ℂ) :
    ∑ v : Fin R → RS n ℓ m, ((∏ r', w1 n ℓ m ρ (v r') : ℝ) : ℂ) * g (v r) =
      ∑ ω, (w1 n ℓ m ρ ω : ℂ) * g ω :=
  RoundLaw.sum_prod_marg (law n ℓ m ρ hρ) R r g
lemma card_bits (ℓ : ℕ) : Fintype.card (Bits ℓ) = 2 ^ ℓ := by
  simp [Bits, Fintype.card_fun, ZMod.card]
lemma est_mean (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hn : ℓ + m = n) (hρ : IsDensity ρ) (r0 : Fin (alg3R ℓ k M p)) (s : Bits ℓ)
    (a b : Fin k₀) :
    ∑ ω : RS n ℓ m, (w1 n ℓ m ρ ω : ℂ) * est n ℓ m k₀ U ω.1 ω.2 s a b =
      ((U s).conjTranspose * prefixBlock ℓ m ρ s * U s) a b := by
  have key : ∀ j : Bits ℓ, ∑ ω : RS n ℓ m, (w1 n ℓ m ρ ω : ℂ) * gj n ℓ m k₀ U j s ω a b =
      ((U s).conjTranspose * prefixBlock ℓ m ρ s * U s) a b := by
    intro j
    have h := congrFun (congrFun
      (estimator_unbiased ch n ℓ m k₀ k M p δ U ρ hn hρ r0 j s) a) b
    rw [expect_apply] at h
    rw [← h, ← marg_alg3 n ℓ m _ ρ hρ r0]
    rfl
  simp only [est_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ j : Bits ℓ, ∑ ω : RS n ℓ m, (w1 n ℓ m ρ ω : ℂ) *
      (((2 : ℂ) ^ ℓ)⁻¹ * gj n ℓ m k₀ U j s ω a b) =
      ((2 : ℂ) ^ ℓ)⁻¹ * ((U s).conjTranspose * prefixBlock ℓ m ρ s * U s) a b := by
    intro j
    rw [← key j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  simp only [h2, Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul]
  push_cast
  field_simp
lemma est_sq (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hρ : IsDensity ρ) (r0 : Fin (alg3R ℓ k M p)) (s : Bits ℓ) (a b : Fin k₀) :
    ∑ ω : RS n ℓ m, (w1 n ℓ m ρ ω : ℂ) *
        (est n ℓ m k₀ U ω.1 ω.2 s * est n ℓ m k₀ U ω.1 ω.2 s) a b =
      (alg3Protocol ch n ℓ m k₀ k M p δ U).expect ρ
        (fun (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
            (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) =>
          (alg3Rounds n ℓ m k₀ (alg3R ℓ k M p) U rnd (fun r' x j => out (r', x, j))).val r0 s *
            (alg3Rounds n ℓ m k₀ (alg3R ℓ k M p) U rnd (fun r' x j => out (r', x, j))).val r0 s)
        a b := by
  rw [expect_apply, ← marg_alg3 n ℓ m _ ρ hρ r0]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [rounds_val]
  rfl
lemma joinBits_eq {ℓ m : ℕ} (s : Bits ℓ) (y : Bits m) :
    joinBits (ℓ + m) s y = Fin.append s y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun t => ?_) i
  · simp [joinBits, Fin.append_left]
  · simp only [joinBits, Fin.append_right, Fin.val_natAdd]
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; ext; simp
lemma mass_nonneg (n ℓ m : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ)
    (s : Bits ℓ) : 0 ≤ prefixMass ℓ m ρ s := by
  unfold prefixMass prefixBlock
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.sum_nonneg fun y _ => (Complex.nonneg_iff.mp (hρ.1.diag_nonneg)).1
lemma mass_sum (n ℓ m : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hn : ℓ + m = n)
    (hρ : IsDensity ρ) : ∑ s : Bits ℓ, prefixMass ℓ m ρ s = 1 := by
  subst hn
  unfold prefixMass prefixBlock
  simp only [Matrix.trace, Matrix.diag, joinBits_eq, ← Complex.re_sum]
  have h2 : ∑ a, ρ.diag a = 1 := hρ.2
  have hsum : ∑ a : Bits (ℓ + m), ρ.diag a =
      ∑ p : Bits ℓ, ∑ q : Bits m, ρ (Fin.append p q) (Fin.append p q) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.appendEquiv ℓ m) _ _ (fun _ => rfl)).symm
  rw [← hsum, h2, Complex.one_re]
lemma mass_le_one (n ℓ m : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hn : ℓ + m = n)
    (hρ : IsDensity ρ) (s : Bits ℓ) : prefixMass ℓ m ρ s ≤ 1 := by
  rw [← mass_sum n ℓ m ρ hn hρ]
  exact Finset.single_le_sum (fun s _ => mass_nonneg n ℓ m ρ hρ s) (Finset.mem_univ s)
end TOMO
end QuantumOnePCA369.PauliPCA
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open MeasureTheory ProbabilityTheory MITMSynthesis
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace TOMO
lemma ratio_eq (ℓ k : ℕ) (p : ℝ) (hk : 0 < (k : ℝ)) (hp : 0 < p) :
    alg3BetaMax k / alg3BetaMin ℓ k p = 8 / (p ^ 2 + p / 2 ^ ℓ) := by
  unfold alg3BetaMax alg3BetaMin
  have : 0 < p ^ 2 + p / 2 ^ ℓ := by positivity
  field_simp
  ring
lemma ratio_le (ℓ : ℕ) (p : ℝ) (hp : 0 < p) :
    8 / (p ^ 2 + p / 2 ^ ℓ) ≤ 8 * 2 ^ ℓ / p := by
  have h1 : 0 < p / 2 ^ ℓ := by positivity
  calc 8 / (p ^ 2 + p / 2 ^ ℓ) ≤ 8 / (p / 2 ^ ℓ) :=
        div_le_div_of_nonneg_left (by norm_num) h1 (by nlinarith [sq_nonneg p])
    _ = 8 * 2 ^ ℓ / p := by field_simp
lemma ratio_ge (ℓ : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 2) :
    8 ≤ 8 / (p ^ 2 + p / 2 ^ ℓ) := by
  have h2 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have h3 : p / 2 ^ ℓ ≤ p := div_le_self hp.le h2
  have h4 : 0 < p ^ 2 + p / 2 ^ ℓ := by positivity
  rw [le_div_iff₀ h4]
  nlinarith
lemma betaMin_pos (ℓ k : ℕ) (p : ℝ) (hk : 0 < (k : ℝ)) (hp : 0 < p) : 0 < alg3BetaMin ℓ k p := by
  unfold alg3BetaMin; positivity
lemma beta_ok (ℓ k : ℕ) (p : ℝ) (hk : 0 < (k : ℝ)) (hp : 0 < p) (hp1 : p ≤ 1 / 2) :
    8 * alg3BetaMin ℓ k p ≤ alg3BetaMax k := by
  have h := ratio_ge ℓ p hp hp1
  rw [← ratio_eq ℓ k p hk hp, le_div_iff₀ (betaMin_pos ℓ k p hk hp)] at h
  linarith
lemma lepI_pos (ℓ k : ℕ) (p : ℝ) (hk : 0 < (k : ℝ)) (hp : 0 < p) (hp1 : p ≤ 1 / 2) :
    1 ≤ lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) := by
  unfold lepskiiI
  rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le, ratio_eq ℓ k p hk hp]
  apply Real.logb_pos (by norm_num)
  linarith [ratio_ge ℓ p hp hp1]
lemma alg3R_eq (ℓ k M : ℕ) (p : ℝ) :
    alg3R ℓ k M p = 2 * M * lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) := rfl
lemma R_bound (n ℓ k M : ℕ) (p : ℝ) (hk : 0 < (k : ℝ)) (hp : 0 < p) (hp1 : p ≤ 1 / 2)
    (hℓ : ℓ ≤ n) :
    (alg3R ℓ k M p : ℝ) ≤ 20 * M * (n + 1) * Real.log (1 / p) := by
  rw [alg3R_eq]
  unfold lepskiiI
  rw [ratio_eq ℓ k p hk hp]
  set r := 8 / (p ^ 2 + p / 2 ^ ℓ) with hr
  have hr8 : 8 ≤ r := ratio_ge ℓ p hp hp1
  have hrle : r ≤ 8 * 2 ^ ℓ / p := ratio_le ℓ p hp
  have hL2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  set t := Real.log (1 / p) with ht
  have ht2 : Real.log 2 ≤ t := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hp]; linarith)
  have hlogr : Real.log r ≤ (3 + ℓ) * Real.log 2 + t := by
    calc Real.log r ≤ Real.log (8 * 2 ^ ℓ / p) := Real.log_le_log (by linarith) hrle
      _ = Real.log 8 + ℓ * Real.log 2 + t := by
          rw [ht, div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ = (3 + ℓ) * Real.log 2 + t := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have hlogb : Real.logb 2 r ≤ 3 + ℓ + t / Real.log 2 := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    rw [add_mul, div_mul_cancel₀ _ (by linarith)]
    linarith
  have hlogb0 : 0 ≤ Real.logb 2 r := Real.logb_nonneg (by norm_num) (by linarith)
  have hceil : (⌈Real.logb 2 r⌉₊ : ℝ) < Real.logb 2 r + 1 := Nat.ceil_lt_add_one hlogb0
  have hn : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
  have hI : (⌈Real.logb 2 r⌉₊ : ℝ) ≤ 10 * (n + 1) * t := by
    have h1 : (⌈Real.logb 2 r⌉₊ : ℝ) * Real.log 2 ≤ (4 + ℓ) * Real.log 2 + t := by
      have : (⌈Real.logb 2 r⌉₊ : ℝ) ≤ 4 + ℓ + t / Real.log 2 := by linarith
      calc (⌈Real.logb 2 r⌉₊ : ℝ) * Real.log 2 ≤ (4 + ℓ + t / Real.log 2) * Real.log 2 :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = (4 + ℓ) * Real.log 2 + t := by field_simp
    have h2 : (4 + ℓ) * Real.log 2 + t ≤ (5 + ℓ) * t := by nlinarith
    have h3 : (5 + (ℓ : ℝ)) * t ≤ 10 * (n + 1) * t * Real.log 2 := by
      have : 0 ≤ t := by linarith
      have h5 : (5 + (ℓ : ℝ)) ≤ 10 * (n + 1) * Real.log 2 := by nlinarith
      calc (5 + (ℓ : ℝ)) * t ≤ (10 * (n + 1) * Real.log 2) * t :=
            mul_le_mul_of_nonneg_right h5 this
        _ = 10 * (n + 1) * t * Real.log 2 := by ring
    have hpos : 0 < Real.log 2 := by linarith
    by_contra hcon
    push Not at hcon
    nlinarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  push_cast
  nlinarith
lemma Λ_ge (k : ℕ) (p δ : ℝ) (hk : 1 ≤ (k : ℝ)) (hp : 0 < p) (hp1 : p ≤ 1 / 2) (hδ : 0 < δ)
    (hδ1 : δ < 1) : 2 ≤ k / (p * δ) := by
  have hpd : 0 < p * δ := mul_pos hp hδ
  rw [le_div_iff₀ hpd]
  nlinarith
lemma Lg_bound (ℓ k k₀ : ℕ) (p δ : ℝ) (hk : 1 ≤ (k : ℝ)) (hk₀ : 1 ≤ k₀) (hk₀k : k₀ ≤ 2 * k)
    (hp : 0 < p) (hp1 : p ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Real.log (alg3BetaMax k / alg3BetaMin ℓ k p * (k₀ : ℝ) / (δ / 2 ^ ℓ)) ≤
      5 * (ℓ + 1) * Real.log (k / (p * δ)) := by
  have hk0 : 0 < (k : ℝ) := by linarith
  rw [ratio_eq ℓ k p hk0 hp]
  set X := (k : ℝ) / (p * δ) with hX
  have hX4 : 2 ≤ X := Λ_ge k p δ hk hp hp1 hδ hδ1
  have hk₀r : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hk₀k' : (k₀ : ℝ) ≤ 2 * k := by exact_mod_cast hk₀k
  have hpos : 0 < 8 / (p ^ 2 + p / 2 ^ ℓ) * (k₀ : ℝ) / (δ / 2 ^ ℓ) := by positivity
  have hle : 8 / (p ^ 2 + p / 2 ^ ℓ) * (k₀ : ℝ) / (δ / 2 ^ ℓ) ≤ X ^ (2 * ℓ + 5) := by
    have h1 : 8 / (p ^ 2 + p / 2 ^ ℓ) * (k₀ : ℝ) / (δ / 2 ^ ℓ) ≤
        8 * 2 ^ ℓ / p * (2 * k) / (δ / 2 ^ ℓ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (ratio_le ℓ p hp) hk₀k' (by positivity) (by positivity)
    have h2 : 8 * 2 ^ ℓ / p * (2 * k) / (δ / 2 ^ ℓ) = 16 * (4 : ℝ) ^ ℓ * X := by
      rw [hX, show (4 : ℝ) ^ ℓ = 2 ^ ℓ * 2 ^ ℓ by rw [← mul_pow]; norm_num]
      field_simp
      ring
    have h3 : 16 * (4 : ℝ) ^ ℓ * X ≤ X ^ (2 * ℓ + 5) := by
      have h4 : (4 : ℝ) ^ ℓ ≤ (X ^ 2) ^ ℓ := pow_le_pow_left₀ (by norm_num) (by nlinarith) ℓ
      have h5 : (16 : ℝ) ≤ X ^ 4 := by
        have : (2 : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX4 4
        norm_num at this; linarith
      calc 16 * (4 : ℝ) ^ ℓ * X ≤ X ^ 4 * (X ^ 2) ^ ℓ * X := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact mul_le_mul h5 h4 (by positivity) (by positivity)
        _ = X ^ (2 * ℓ + 5) := by ring
    linarith
  calc Real.log (8 / (p ^ 2 + p / 2 ^ ℓ) * (k₀ : ℝ) / (δ / 2 ^ ℓ)) ≤ Real.log (X ^ (2 * ℓ + 5)) :=
        Real.log_le_log hpos hle
    _ = (2 * ℓ + 5) * Real.log X := by rw [Real.log_pow]; push_cast; ring
    _ ≤ 5 * (ℓ + 1) * Real.log X := by
        have : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
        have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
        nlinarith
lemma sqrt_sq_le (x : ℝ) : Real.sqrt x ^ 2 ≤ max x 0 := by
  by_cases hx : 0 ≤ x
  · rw [Real.sq_sqrt hx]; exact le_max_left _ _
  · rw [Real.sqrt_eq_zero'.2 (by linarith)]; simp
open scoped Matrix.Norms.L2Operator in
lemma opNorm_fin_zero (A : Matrix (Fin 0) (Fin 0) ℂ) : opNorm A = 0 := by
  rw [Subsingleton.elim A 0]
  show ‖(0 : Matrix (Fin 0) (Fin 0) ℂ)‖ = 0
  exact norm_zero
end TOMO
end QuantumOnePCA369.PauliPCA
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open MeasureTheory ProbabilityTheory MITMSynthesis
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace TOMO
open scoped Matrix.Norms.L2Operator in
lemma opNorm_nonneg' {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ opNorm A := norm_nonneg _
lemma term_bound (e tr CL k Lg M : ℝ) (ℓ : ℕ) (he : 0 ≤ e) (htr : 0 < tr) (hM : 0 < M)
    (hk : 0 ≤ k)
    (h : e ≤ CL * Real.sqrt (3 * k * (tr ^ 2 + tr / 2 ^ ℓ) * Lg / M)) :
    e ^ 2 / tr ≤ CL ^ 2 * (3 * k * (tr + 1 / 2 ^ ℓ)) * max Lg 0 / M := by
  have hβ : 0 ≤ 3 * k * (tr ^ 2 + tr / 2 ^ ℓ) := by positivity
  have h1 : e ^ 2 ≤ CL ^ 2 * (3 * k * (tr ^ 2 + tr / 2 ^ ℓ) * max Lg 0 / M) := by
    calc e ^ 2 ≤ (CL * Real.sqrt (3 * k * (tr ^ 2 + tr / 2 ^ ℓ) * Lg / M)) ^ 2 :=
          pow_le_pow_left₀ he h 2
      _ = CL ^ 2 * Real.sqrt (3 * k * (tr ^ 2 + tr / 2 ^ ℓ) * Lg / M) ^ 2 := by ring
      _ ≤ CL ^ 2 * max (3 * k * (tr ^ 2 + tr / 2 ^ ℓ) * Lg / M) 0 :=
          mul_le_mul_of_nonneg_left (sqrt_sq_le _) (sq_nonneg _)
      _ ≤ CL ^ 2 * (3 * k * (tr ^ 2 + tr / 2 ^ ℓ) * max Lg 0 / M) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply max_le
          · exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ) hM.le
          · have : 0 ≤ max Lg 0 := le_max_right _ _
            positivity
  rw [div_le_iff₀ htr]
  calc e ^ 2 ≤ CL ^ 2 * (3 * k * (tr ^ 2 + tr / 2 ^ ℓ) * max Lg 0 / M) := h1
    _ = CL ^ 2 * (3 * k * (tr + 1 / 2 ^ ℓ)) * max Lg 0 / M * tr := by
        field_simp
lemma copies_eq (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (hn : ℓ + m = n) :
    ((alg3Protocol ch n ℓ m k₀ k M p δ U).copies : ℝ) = (alg3R ℓ k M p : ℝ) * 2 ^ n := by
  have : (alg3Protocol ch n ℓ m k₀ k M p δ U).copies = alg3R ℓ k M p * (2 ^ m * 2 ^ ℓ) := by
    show Fintype.card (Fin (alg3R ℓ k M p) × Bits m × Bits ℓ) = _
    simp only [Fintype.card_prod, Fintype.card_fin, card_bits]
  rw [this, ← hn]
  push_cast
  ring
lemma accuracy_main (CL C : ℝ) (hC : 30 * CL ^ 2 ≤ C) (ch : SpectralChooser)
    (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hn : ℓ + m = n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hk : (1 : ℝ) ≤ k) (hk₀ : 1 ≤ k₀)
    (hk₀k : k₀ ≤ 2 * k) (hM : 1 ≤ M) (hU : ∀ s, IsIsometry (U s)) (hρ : IsDensity ρ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hloc : ∀ (δ' : ℝ) (X X' : ℕ → Matrix (Fin k₀) (Fin k₀) ℂ),
      (∀ j < (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) + 1) * M, X j = X' j) →
        (lepskii ch k₀ M (alg3BetaMin ℓ k p) (alg3BetaMax k) δ' X).val =
          (lepskii ch k₀ M (alg3BetaMin ℓ k p) (alg3BetaMax k) δ' X').val)
    (hacc : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Fin k₀ → Fin k₀ → ℂ) (β2 δ : ℝ),
      iIndepFun X P → (∀ j, IdentDistrib (X j) (X 0) P P) → (∀ j, Measurable (X j)) →
      (∀ j ω, (Matrix.of (X j ω)).IsHermitian) →
      (∀ a b, Integrable (fun ω => X 0 ω a b) P) →
      (∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P) →
      opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) ≤ β2 →
      alg3BetaMin ℓ k p ≤ β2 → β2 ≤ alg3BetaMax k → 0 < δ →
      P {ω | ¬ opNorm ((lepskii ch k₀ M (alg3BetaMin ℓ k p) (alg3BetaMax k) δ
            (fun j => Matrix.of (X j ω))).val -
            Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P)) ≤
          CL * Real.sqrt (β2 * Real.log (alg3BetaMax k / alg3BetaMin ℓ k p * k₀ / δ) / M)} ≤
        ENNReal.ofReal δ) :
    1 - δ ≤ (alg3Protocol ch n ℓ m k₀ k M p δ U).prob ρ
      (fun rnd out =>
        ∑ s ∈ Finset.univ.filter (fun s : Bits ℓ => p ≤ prefixMass ℓ m ρ s),
            opNorm ((alg3Protocol ch n ℓ m k₀ k M p δ U).output rnd out s -
                (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 /
              prefixMass ℓ m ρ s ≤
          C * k * (ℓ + 1) * Real.log (k / (p * δ)) / M) := by
  classical
  set R := alg3R ℓ k M p with hRdef
  set L := law n ℓ m ρ hρ with hLdef
  have hk0 : 0 < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  have hI1 := lepI_pos ℓ k p hk0 hp0 hp1
  have hR : (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) + 1) * M ≤ R := by
    rw [hRdef, alg3R_eq]
    nlinarith
  have hRpos : 0 < R := by
    have : 1 * 1 ≤ (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) + 1) * M :=
      Nat.mul_le_mul (by omega) hM
    omega
  let r0 : Fin R := ⟨0, hRpos⟩
  set good := Finset.univ.filter (fun s : Bits ℓ => p ≤ prefixMass ℓ m ρ s) with hgood
  set Lg := Real.log (alg3BetaMax k / alg3BetaMin ℓ k p * k₀ / (δ / 2 ^ ℓ)) with hLg
  let F : Bits ℓ → RS n ℓ m → Fin k₀ → Fin k₀ → ℂ := fun s ω => est n ℓ m k₀ U ω.1 ω.2 s
  let β2 : Bits ℓ → ℝ := fun s => 3 * k * (prefixMass ℓ m ρ s ^ 2 + prefixMass ℓ m ρ s / 2 ^ ℓ)
  let bad : Bits ℓ → Set (ℕ → RS n ℓ m) := fun s => {ω | ¬ opNorm ((lepskii ch k₀ M
      (alg3BetaMin ℓ k p) (alg3BetaMax k) (δ / 2 ^ ℓ) (fun j => Matrix.of (F s (ω j)))).val -
        Matrix.of (fun a b => ∫ ω', F s (ω' 0) a b ∂L.P)) ≤ CL * Real.sqrt (β2 s * Lg / M)}
  have hmean : ∀ s, Matrix.of (fun a b => ∫ ω', F s (ω' 0) a b ∂L.P) =
      (U s).conjTranspose * prefixBlock ℓ m ρ s * U s := by
    intro s
    ext a b
    rw [Matrix.of_apply, L.integral_eval 0 (fun ω' => F s ω' a b)]
    exact est_mean ch n ℓ m k₀ k M p δ U ρ hn hρ r0 s a b
  have hbad : ∀ s ∈ good, L.P (bad s) ≤ ENNReal.ofReal (δ / 2 ^ ℓ) := by
    intro s hs
    have hts : p ≤ prefixMass ℓ m ρ s := (Finset.mem_filter.1 hs).2
    have htr1 := mass_le_one n ℓ m ρ hn hρ s
    have h2nd : opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (F s (ω 0)) *
        Matrix.of (F s (ω 0))) a b ∂L.P) ≤ β2 s := by
      have : (Matrix.of fun a b => ∫ ω, (Matrix.of (F s (ω 0)) *
          Matrix.of (F s (ω 0))) a b ∂L.P) =
          (alg3Protocol ch n ℓ m k₀ k M p δ U).expect ρ
            (fun (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
              (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) =>
            (alg3Rounds n ℓ m k₀ (alg3R ℓ k M p) U rnd (fun r' x j => out (r', x, j))).val r0 s *
              (alg3Rounds n ℓ m k₀ (alg3R ℓ k M p) U rnd
                (fun r' x j => out (r', x, j))).val r0 s) := by
        ext a b
        rw [Matrix.of_apply,
          L.integral_eval 0 (fun ω' => (Matrix.of (F s ω') * Matrix.of (F s ω')) a b)]
        exact est_sq ch n ℓ m k₀ k M p δ U ρ hρ r0 s a b
      rw [this]
      exact estimator_second_moment ch n ℓ m k₀ k M p δ U ρ hn hρ hk1 hk₀k hU r0 s
    have hmin : alg3BetaMin ℓ k p ≤ β2 s := by
      unfold alg3BetaMin
      have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
      have : p ^ 2 + p / 2 ^ ℓ ≤ prefixMass ℓ m ρ s ^ 2 + prefixMass ℓ m ρ s / 2 ^ ℓ := by
        have := div_le_div_of_nonneg_right hts h2.le
        nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hmax : β2 s ≤ alg3BetaMax k := by
      unfold alg3BetaMax
      have h2 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
      have h0 := mass_nonneg n ℓ m ρ hρ s
      have : prefixMass ℓ m ρ s / 2 ^ ℓ ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have : prefixMass ℓ m ρ s ^ 2 + prefixMass ℓ m ρ s / 2 ^ ℓ ≤ 8 := by nlinarith
      show 3 * k * _ ≤ 24 * (k : ℝ)
      nlinarith
    exact hacc L.P (fun j ω => F s (ω j)) (β2 s) (δ / 2 ^ ℓ) (L.iIndep (F s))
      (fun j => L.identDistrib (F s) j) (fun j => RoundLaw.measurable_eval (F s) j)
      (fun j ω => est_herm n ℓ m k₀ U (ω j).1 (ω j).2 s)
      (fun a b => L.integrable_eval 0 (fun ω' => F s ω' a b))
      (fun a b => L.integrable_eval 0 (fun ω' => (Matrix.of (F s ω') * Matrix.of (F s ω')) a b))
      h2nd hmin hmax (by positivity)
  have hunion : L.P (⋃ s ∈ good, bad s) ≤ ENNReal.ofReal δ := by
    calc L.P (⋃ s ∈ good, bad s) ≤ ∑ s ∈ good, L.P (bad s) := measure_biUnion_finset_le _ _
      _ ≤ ∑ s ∈ good, ENNReal.ofReal (δ / 2 ^ ℓ) := Finset.sum_le_sum hbad
      _ ≤ ∑ s : Bits ℓ, ENNReal.ofReal (δ / 2 ^ ℓ) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
            Finset.card_univ, card_bits, nsmul_eq_mul]
          congr 1
          push_cast
          field_simp
  set RHS := C * k * (ℓ + 1) * Real.log (k / (p * δ)) / M with hRHS
  let E' : (Fin R → RS n ℓ m) → Prop := fun v =>
    ∑ s ∈ good, opNorm ((alg3Protocol ch n ℓ m k₀ k M p δ U).output (toRun v).1 (toRun v).2 s -
        (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 / prefixMass ℓ m ρ s ≤ RHS
  have hprob : (alg3Protocol ch n ℓ m k₀ k M p δ U).prob ρ
      (fun rnd out =>
        ∑ s ∈ good, opNorm ((alg3Protocol ch n ℓ m k₀ k M p δ U).output rnd out s -
            (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 / prefixMass ℓ m ρ s ≤ RHS) =
      (L.P (RoundLaw.pre R ⁻¹' {v | E' v})).toReal := by
    refine (prob_eq ch n ℓ m k₀ k M p δ U ρ _).trans ?_
    exact L.sum_ite_eq_P R E'
  rw [hprob]
  have hsub : (RoundLaw.pre R ⁻¹' {v | E' v})ᶜ ⊆ ⋃ s ∈ good, bad s := by
    intro ω hω
    by_contra hcon
    apply hω
    simp only [Set.mem_iUnion, not_exists] at hcon
    have hgoodω : ∀ s ∈ good, ω ∉ bad s := fun s hs => hcon s hs
    show E' (RoundLaw.pre R ω)
    have hout : ∀ s, (alg3Protocol ch n ℓ m k₀ k M p δ U).output
        (toRun (RoundLaw.pre R ω)).1 (toRun (RoundLaw.pre R ω)).2 s =
        (lepskii ch k₀ M (alg3BetaMin ℓ k p) (alg3BetaMax k) (δ / 2 ^ ℓ)
          (fun j => Matrix.of (F s (ω j)))).val := by
      intro s
      rw [output_eq]
      apply hloc
      intro j hj
      have hjR : j < R := lt_of_lt_of_le hj hR
      exact dif_pos hjR
    have hΛ : 0 ≤ Real.log (k / (p * δ)) :=
      Real.log_nonneg (by linarith [Λ_ge k p δ hk hp0 hp1 hδ hδ1])
    have hLgb : max Lg 0 ≤ 5 * (ℓ + 1) * Real.log (k / (p * δ)) :=
      max_le (Lg_bound ℓ k k₀ p δ hk hk₀ hk₀k hp0 hp1 hδ hδ1) (by positivity)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hsum2 : ∑ s ∈ good, (prefixMass ℓ m ρ s + 1 / 2 ^ ℓ) ≤ 2 := by
      calc ∑ s ∈ good, (prefixMass ℓ m ρ s + 1 / 2 ^ ℓ) ≤
            ∑ s : Bits ℓ, (prefixMass ℓ m ρ s + 1 / 2 ^ ℓ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun s _ _ => by have := mass_nonneg n ℓ m ρ hρ s; positivity)
        _ = 2 := by
            rw [Finset.sum_add_distrib, mass_sum n ℓ m ρ hn hρ, Finset.sum_const,
              Finset.card_univ, card_bits, nsmul_eq_mul]
            push_cast
            field_simp
            norm_num
    calc ∑ s ∈ good, opNorm ((alg3Protocol ch n ℓ m k₀ k M p δ U).output
          (toRun (RoundLaw.pre R ω)).1 (toRun (RoundLaw.pre R ω)).2 s -
            (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 / prefixMass ℓ m ρ s
        ≤ ∑ s ∈ good, CL ^ 2 * (3 * k * (prefixMass ℓ m ρ s + 1 / 2 ^ ℓ)) * max Lg 0 / M := by
          apply Finset.sum_le_sum
          intro s hs
          have hts : p ≤ prefixMass ℓ m ρ s := (Finset.mem_filter.1 hs).2
          refine term_bound _ _ _ _ _ _ ℓ (opNorm_nonneg' _) (by linarith) hMpos hk0.le ?_
          have := hgoodω s hs
          simp only [bad, Set.mem_ofPred_eq, not_not] at this
          rw [hout s, ← hmean s]
          exact this
      _ = CL ^ 2 * 3 * k * max Lg 0 / M * ∑ s ∈ good, (prefixMass ℓ m ρ s + 1 / 2 ^ ℓ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
      _ ≤ CL ^ 2 * 3 * k * max Lg 0 / M * 2 := by
          apply mul_le_mul_of_nonneg_left hsum2
          have : 0 ≤ max Lg 0 := le_max_right _ _
          positivity
      _ ≤ RHS := by
          rw [hRHS]
          have h1 : CL ^ 2 * 3 * k * max Lg 0 / M * 2 ≤
              CL ^ 2 * 3 * k * (5 * (ℓ + 1) * Real.log (k / (p * δ))) / M * 2 := by
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            apply div_le_div_of_nonneg_right _ hMpos.le
            exact mul_le_mul_of_nonneg_left hLgb (by positivity)
          have h2 : CL ^ 2 * 3 * k * (5 * (ℓ + 1) * Real.log (k / (p * δ))) / M * 2 ≤
              C * k * (ℓ + 1) * Real.log (k / (p * δ)) / M := by
            rw [show CL ^ 2 * 3 * k * (5 * (ℓ + 1) * Real.log (k / (p * δ))) / M * 2 =
              (30 * CL ^ 2) * k * (ℓ + 1) * Real.log (k / (p * δ)) / M by ring]
            apply div_le_div_of_nonneg_right _ hMpos.le
            have : 0 ≤ (k : ℝ) * (ℓ + 1) * Real.log (k / (p * δ)) := by positivity
            nlinarith
          linarith
  have h1 : (1 : ENNReal) ≤ L.P (RoundLaw.pre R ⁻¹' {v | E' v}) + ENNReal.ofReal δ := by
    calc (1 : ENNReal) = L.P Set.univ := measure_univ.symm
      _ ≤ L.P (RoundLaw.pre R ⁻¹' {v | E' v} ∪ (RoundLaw.pre R ⁻¹' {v | E' v})ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ L.P (RoundLaw.pre R ⁻¹' {v | E' v}) + L.P (RoundLaw.pre R ⁻¹' {v | E' v})ᶜ :=
          measure_union_le _ _
      _ ≤ L.P (RoundLaw.pre R ⁻¹' {v | E' v}) + ENNReal.ofReal δ := by
          gcongr
          exact (measure_mono hsub).trans hunion
  have h2 := ENNReal.toReal_mono (by
    exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_one] at h2
  linarith
end TOMO
end QuantumOnePCA369.PauliPCA
open QuantumOnePCA369.PauliPCA in
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
        (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ),
        ℓ + m = n → 0 < p → p ≤ 1 / 2 → 1 ≤ k → k₀ ≤ 2 * k → 1 ≤ M →
        (∀ s, IsIsometry (U s)) → IsDensity ρ →
        ((alg3Protocol ch n ℓ m k₀ k M p δ U).copies : ℝ) ≤
            C * 2 ^ n * (n + 1) * M * Real.log (1 / p) ∧
          (∀ (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
              (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) (s : Bits ℓ),
            ((alg3Protocol ch n ℓ m k₀ k M p δ U).output rnd out s).IsHermitian) ∧
          (0 < δ →
            1 - δ ≤ (alg3Protocol ch n ℓ m k₀ k M p δ U).prob ρ
              (fun rnd out =>
                ∑ s ∈ Finset.univ.filter (fun s : Bits ℓ => p ≤ prefixMass ℓ m ρ s),
                    opNorm ((alg3Protocol ch n ℓ m k₀ k M p δ U).output rnd out s -
                        (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 /
                      prefixMass ℓ m ρ s ≤
                  C * k * (ℓ + 1) * Real.log (k / (p * δ)) / M)) := by
  classical
  obtain ⟨CL, aL, hCL, hL⟩ := lepskii_estimate
  refine ⟨20 + 30 * CL ^ 2, by positivity, ?_⟩
  intro ch n ℓ m k₀ k M p δ U ρ hn hp0 hp1 hK hk₀k hM hU hρ
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hK
  have hk0 : 0 < (k : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [TOMO.copies_eq ch n ℓ m k₀ k M p δ U hn]
    have hR := TOMO.R_bound n ℓ k M p hk0 hp0 hp1 (by omega)
    have ht : 0 ≤ Real.log (1 / p) :=
      Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hA : 0 ≤ (2 : ℝ) ^ n * (n + 1) * M * Real.log (1 / p) := by positivity
    calc (alg3R ℓ k M p : ℝ) * 2 ^ n ≤ 20 * M * (n + 1) * Real.log (1 / p) * 2 ^ n :=
          mul_le_mul_of_nonneg_right hR h2.le
      _ = 20 * (2 ^ n * (n + 1) * M * Real.log (1 / p)) := by ring
      _ ≤ (20 + 30 * CL ^ 2) * (2 ^ n * (n + 1) * M * Real.log (1 / p)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg CL]) hA
      _ = (20 + 30 * CL ^ 2) * 2 ^ n * (n + 1) * M * Real.log (1 / p) := by ring
  · intro rnd out s
    rw [TOMO.output_eq]
    exact TOMO.lepskii_herm _ _ _ _ _ _ _
  · intro hδ
    by_cases hδ1 : 1 ≤ δ
    · refine le_trans ?_ (le_of_eq (TOMO.prob_eq ch n ℓ m k₀ k M p δ U ρ _).symm)
      refine le_trans (by linarith : 1 - δ ≤ 0) (Finset.sum_nonneg fun v _ => ?_)
      split_ifs
      · exact Finset.prod_nonneg fun r _ => (TOMO.law n ℓ m ρ hρ).nonneg _
      · exact le_rfl
    push Not at hδ1
    rcases Nat.eq_zero_or_pos k₀ with h0 | h0
    · subst h0
      refine le_trans ?_ (le_of_eq (TOMO.prob_eq ch n ℓ m 0 k M p δ U ρ _).symm)
      have hΛ : 0 ≤ Real.log (k / (p * δ)) :=
        Real.log_nonneg (by linarith [TOMO.Λ_ge k p δ hk hp0 hp1 hδ hδ1])
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
      have hev : ∀ v : Fin (alg3R ℓ k M p) → TOMO.RS n ℓ m,
          (∑ s ∈ Finset.univ.filter (fun s : Bits ℓ => p ≤ prefixMass ℓ m ρ s),
              opNorm ((alg3Protocol ch n ℓ m 0 k M p δ U).output (TOMO.toRun v).1
                (TOMO.toRun v).2 s - (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 /
                prefixMass ℓ m ρ s ≤
              (20 + 30 * CL ^ 2) * k * (ℓ + 1) * Real.log (k / (p * δ)) / M) := by
        intro v
        simp only [TOMO.opNorm_fin_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          Finset.sum_const_zero]
        positivity
      rw [Finset.sum_congr rfl (fun v _ => if_pos (hev v))]
      have hs1 : ∑ s, TOMO.w1 n ℓ m ρ s = 1 := (TOMO.law n ℓ m ρ hρ).sum_one
      rw [← Fintype.prod_sum (fun (_ : Fin (alg3R ℓ k M p)) ω => TOMO.w1 n ℓ m ρ ω)]
      simp only [hs1, Finset.prod_const_one]
      linarith
    · obtain ⟨⟨hloc, -⟩, -, hacc⟩ := hL ch k₀ M (alg3BetaMin ℓ k p) (alg3BetaMax k) h0 hM
        (TOMO.betaMin_pos ℓ k p hk0 hp0) (TOMO.beta_ok ℓ k p hk0 hp0 hp1)
      exact TOMO.accuracy_main CL (20 + 30 * CL ^ 2) (by linarith) ch n ℓ m k₀ k M p δ U ρ hn
        hp0 hp1 hk h0 hk₀k hM hU hρ hδ hδ1 (hloc) (fun P _ X β2 δ' => hacc P X β2 δ')
