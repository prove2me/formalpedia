-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_generation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:41:14.32016+00:00
-- url     : https://prove2.me/submissions/e0a7e70c-5445-4c07-bf08-469732720991

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Definitions.hex_eb.hex_1e.Def_QEC_Coding_AlgebraicGeometry_Codes_Evaluation
import Definitions.hex_2d.hex_b1.Def_QEC_Coding_AlgebraicGeometry_Places_TwoChartGlobalPlace
import Definitions.hex_3a.hex_79.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Space
import Theorems.hex_b9.hex_47.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceField_finrank
import Theorems.hex_e4.hex_0d.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_trace_integral
import Theorems.hex_e2.hex_b1.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_taylor
import Theorems.hex_a2.hex_b2.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_mono_trace
import Theorems.hex_fb.hex_b2.Thm_MetricSelfDualCompletion_Completion_Host_AG_gram_tensor_inv
import Theorems.hex_07.hex_6d.Thm_MetricSelfDualCompletion_Completion_Host_AG_lam_frobenius_mul
import Theorems.hex_1b.hex_65.Thm_MetricSelfDualCompletion_Completion_Host_AG_f256_pow_root
open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open MetricSelfDualCompletion.Completion.Host.AG
namespace GenProof
instance charP256 : CharP F256 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2
instance charPRat : CharP (RatFunc F256) 2 :=
  charP_of_injective_algebraMap (algebraMap F256 (RatFunc F256)).injective 2
noncomputable section
def Jr {h : ℕ} (a c : Fin h → Fin 16) : RatFunc F256 :=
  ∏ r, (((if (a r : ℕ) + (c r : ℕ) = 15 then 1 else 0) +
          (if (a r : ℕ) + (c r : ℕ) = 30 then 1 else 0) : RatFunc F256))
def Jpr {h : ℕ} (a c : Fin h → Fin 16) : RatFunc F256 :=
  ∏ r, (((if (a r : ℕ) + (c r : ℕ) = 15 then 1 else 0) +
          (if (a r : ℕ) = 0 ∧ (c r : ℕ) = 0 then 1 else 0) : RatFunc F256))
theorem Jr_symm {h : ℕ} (a c : Fin h → Fin 16) : Jr a c = Jr c a := by
  unfold Jr; simp_rw [Nat.add_comm (a _ : ℕ)]
theorem gram_mul {h : ℕ} :
    (Matrix.of (fun a c : Fin h → Fin 16 => Jr a c)) *
      (Matrix.of (fun a c : Fin h → Fin 16 => Jpr a c)) = 1 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [Jr, Jpr] using gram_tensor_inv (K := RatFunc F256) h a c
theorem trace_mono (h : ℕ) (a c : Fin h → Fin 16) :
    Algebra.trace (RatFunc F256) (SourceField h) (agMono h a * agMono h c) = Jr a c :=
  ag_mono_trace h a c
theorem mono_linInd (h : ℕ) : LinearIndependent (RatFunc F256) (agMono h) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hvec : Matrix.vecMul g (Matrix.of (fun a c : Fin h → Fin 16 => Jr a c)) = 0 := by
    funext c
    have := congrArg (fun z => Algebra.trace (RatFunc F256) (SourceField h) (z * agMono h c)) hg
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, trace_mono,
      zero_mul, map_zero, smul_eq_mul] at this
    simpa [Matrix.vecMul, dotProduct] using this
  have : g = Matrix.vecMul (Matrix.vecMul g (Matrix.of (fun a c : Fin h → Fin 16 => Jr a c)))
      (Matrix.of (fun a c : Fin h → Fin 16 => Jpr a c)) := by
    rw [Matrix.vecMul_vecMul, gram_mul, Matrix.vecMul_one]
  rw [this, hvec, Matrix.zero_vecMul]; rfl
def monoBasis (h : ℕ) : Module.Basis (Fin h → Fin 16) (RatFunc F256) (SourceField h) :=
  basisOfLinearIndependentOfCardEqFinrank (mono_linInd h)
    (by rw [sourceField_finrank, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
theorem monoBasis_apply (h : ℕ) (a : Fin h → Fin 16) : monoBasis h a = agMono h a := by
  simp [monoBasis]
theorem mono_repr (h : ℕ) (z : SourceField h) :
    z = ∑ a, (∑ c, Algebra.trace (RatFunc F256) (SourceField h) (z * agMono h c) * Jpr c a) •
      agMono h a := by
  set β := fun a => (monoBasis h).repr z a
  have hz : z = ∑ a, β a • agMono h a := by
    conv_lhs => rw [← (monoBasis h).sum_repr z]
    simp [β, monoBasis_apply]
  have ht : ∀ c, Algebra.trace (RatFunc F256) (SourceField h) (z * agMono h c) =
      Matrix.vecMul β (Matrix.of (fun a c : Fin h → Fin 16 => Jr a c)) c := by
    intro c
    conv_lhs => rw [hz]
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, trace_mono, smul_eq_mul]
    simp [Matrix.vecMul, dotProduct]
  have hβ : β = Matrix.vecMul (Matrix.vecMul β (Matrix.of (fun a c : Fin h → Fin 16 => Jr a c)))
      (Matrix.of (fun a c : Fin h → Fin 16 => Jpr a c)) := by
    rw [Matrix.vecMul_vecMul, gram_mul, Matrix.vecMul_one]
  conv_lhs => rw [hz]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  conv_lhs => rw [hβ]
  simp [Matrix.vecMul, dotProduct, ht]
def Jpf {h : ℕ} (a c : Fin h → Fin 16) : F256 :=
  ∏ r, (((if (a r : ℕ) + (c r : ℕ) = 15 then 1 else 0) +
          (if (a r : ℕ) = 0 ∧ (c r : ℕ) = 0 then 1 else 0) : F256))
theorem Jpf_map {h : ℕ} (a c : Fin h → Fin 16) :
    algebraMap F256 (RatFunc F256) (Jpf a c) = Jpr a c := by
  unfold Jpf Jpr
  rw [map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [map_add]; congr 1 <;> split_ifs <;> simp
theorem fQ_expand (h : ℕ) (f : SourceField h)
    (htr : ∀ (a : Fin h → Fin 16), ∃ p : Polynomial F256, p.natDegree < 120 * Qst h ∧
      Algebra.trace (RatFunc F256) (SourceField h)
          (sourceCoordinates h 0 ^ 0 * agMono h a * f ^ Qst h) =
        algebraMap (Polynomial F256) (RatFunc F256) p) :
    ∃ Pa : (Fin h → Fin 16) → Polynomial F256, (∀ a, (Pa a).natDegree < 120 * Qst h) ∧
      f ^ Qst h = ∑ a, algebraMap (RatFunc F256) (SourceField h)
        (algebraMap (Polynomial F256) (RatFunc F256) (Pa a)) * agMono h a := by
  classical
  choose p hpdeg hp using htr
  have hQpos : 0 < 120 * Qst h := by unfold Qst; positivity
  refine ⟨fun a => ∑ c, Jpf c a • p c, fun a => ?_, ?_⟩
  · have : (∑ c, Jpf c a • p c).natDegree ≤ 120 * Qst h - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro c _
      exact (Polynomial.natDegree_smul_le _ _).trans (by have := hpdeg c; omega)
    show (∑ c, Jpf c a • p c).natDegree < _
    omega
  · conv_lhs => rw [mono_repr h (f ^ Qst h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def]
    congr 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : Algebra.trace (RatFunc F256) (SourceField h) (f ^ Qst h * agMono h c) =
        algebraMap (Polynomial F256) (RatFunc F256) (p c) := by
      rw [← hp c]; congr 1; ring
    rw [h1, Polynomial.smul_eq_C_mul, map_mul, ← Jpf_map, mul_comm, RatFunc.algebraMap_C]
    rfl
theorem polyMap_eq_aeval (h : ℕ) (p : Polynomial F256) :
    algebraMap (RatFunc F256) (SourceField h) (algebraMap (Polynomial F256) (RatFunc F256) p) =
      Polynomial.aeval (sourceCoordinates h 0) p := by
  rw [sourceCoordinates_zero, ← RatFunc.aeval_X_left_eq_algebraMap]
  have := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F256 (RatFunc F256) (SourceField h))
    (RatFunc.X : RatFunc F256) p
  simpa using this.symm
theorem sum_range_mul {M : Type} [AddCommMonoid M] (Q m : ℕ) (F : ℕ → M) :
    ∑ n ∈ Finset.range (m * Q), F n = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range Q, F (Q * i + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_comm m Q]
theorem Qst_eq (h : ℕ) : Qst h = 2 ^ (4 * kap h) := by
  unfold Qst; rw [pow_mul]; norm_num
def lamL (h : ℕ) (β : F256) : PowerSeries F256 →ₗ[F256] F256 :=
  ∑ l ∈ Finset.range (Qst h), β ^ l • PowerSeries.coeff l
theorem lamL_apply (h : ℕ) (β : F256) (y : PowerSeries F256) :
    lamL h β y = ∑ l ∈ Finset.range (Qst h), β ^ l * PowerSeries.coeff l y := by
  simp [lamL, LinearMap.sum_apply]
theorem lamL_frob (h : ℕ) (β : F256) (c y : PowerSeries F256) :
    lamL h β (c ^ Qst h * y) = (PowerSeries.constantCoeff c) ^ Qst h * lamL h β y := by
  rw [lamL_apply, lamL_apply, Qst_eq]; exact lam_frobenius_mul _ _ _ _
theorem lamL_one (h : ℕ) (β : F256) : lamL h β 1 = 1 := by
  rw [lamL_apply, Finset.sum_eq_single 0]
  · simp
  · intro l _ hl; simp [PowerSeries.coeff_one, hl]
  · intro h0; exfalso; apply h0; simp [Qst]
def rootH (h : ℕ) : F256 →+* F256 := iterateFrobenius F256 2 (4 * (kap h % 2))
theorem rootH_apply (h : ℕ) (y : F256) : rootH h y = y ^ (16 ^ (kap h % 2)) := by
  show y ^ (2 ^ (4 * (kap h % 2))) = _
  rw [pow_mul]; norm_num
theorem rootH_pow (h : ℕ) (y : F256) : rootH h (y ^ Qst h) = y := by
  rw [rootH_apply, Qst]; exact (f256_pow_root (kap h) y).2
theorem ser0_cc {h : ℕ} (P : Pt h) : PowerSeries.constantCoeff (ser P.1 0) = P.1 0 := by
  simp [ser, ptc]
theorem point_formula (h : ℕ) (P : Pt h) (ι : SourceField h →ₐ[F256] LaurentSeries F256)
    (hι : ∀ i : Fin (h + 1), ι (sourceCoordinates h i) = (ser P.1 i : LaurentSeries F256))
    (f : SourceField h) (g : PowerSeries F256) (hg : ι f = (g : LaurentSeries F256))
    (Pa : (Fin h → Fin 16) → Polynomial F256) (hdeg : ∀ a, (Pa a).natDegree < 120 * Qst h)
    (hexp : f ^ Qst h = ∑ a, algebraMap (RatFunc F256) (SourceField h)
        (algebraMap (Polynomial F256) (RatFunc F256) (Pa a)) * agMono h a) :
    PowerSeries.coeff 0 g = ∑ a, ∑ i : Fin 120, ∑ j : Fin (Qst h),
      rootH h ((Pa a).coeff (Qst h * i + j)) * agRow h (i, a, j) P := by
  set s0 := ser P.1 0 with hs0
  let E : PowerSeries F256 →ₐ[F256] LaurentSeries F256 :=
    { HahnSeries.ofPowerSeries ℤ F256 with commutes' := fun _ => rfl }
  have hE : ∀ y, E y = (y : LaurentSeries F256) := fun y => rfl
  have hx0 : ι (sourceCoordinates h 0) = E s0 := by
    rw [hE]; exact hι 0
  have hmono : ∀ a, ι (agMono h a) = E (monoS P.1 a) := by
    intro a
    unfold agMono monoS
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_pow, map_pow, hE]
    congr 1
    exact hι ⟨(r : ℕ) + 1, by omega⟩
  have hpoly : ∀ p : Polynomial F256, ι (algebraMap (RatFunc F256) (SourceField h)
      (algebraMap (Polynomial F256) (RatFunc F256) p)) = E (Polynomial.aeval s0 p) := by
    intro p
    rw [polyMap_eq_aeval, ← Polynomial.aeval_algHom_apply, hx0]
    exact Polynomial.aeval_algHom_apply E s0 p
  have hser : g ^ Qst h = ∑ a, Polynomial.aeval s0 (Pa a) * monoS P.1 a := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have := congrArg ι hexp
    rw [map_pow, hg, map_sum] at this
    simp only [map_mul, hpoly, hmono] at this
    rw [map_pow, this, ← hE, map_sum]
    simp only [map_mul, hE]
  have hlam := congrArg (lamL h (P.1 0)) hser
  have hL : lamL h (P.1 0) (g ^ Qst h) = (PowerSeries.coeff 0 g) ^ Qst h := by
    have := lamL_frob h (P.1 0) g 1
    rw [mul_one, lamL_one, mul_one] at this
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hL] at hlam
  have hR : ∀ a, lamL h (P.1 0) (Polynomial.aeval s0 (Pa a) * monoS P.1 a) =
      ∑ i ∈ Finset.range 120, ∑ j ∈ Finset.range (Qst h),
        (Pa a).coeff (Qst h * i + j) * ((P.1 0 ^ i) ^ Qst h *
          lamL h (P.1 0) (s0 ^ j * monoS P.1 a)) := by
    intro a
    rw [Polynomial.aeval_eq_sum_range' (hdeg a), Finset.sum_mul, map_sum, sum_range_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
    congr 1
    have e : s0 ^ (Qst h * i + j) * monoS P.1 a = (s0 ^ i) ^ Qst h * (s0 ^ j * monoS P.1 a) := by
      rw [pow_add, ← pow_mul, mul_comm i (Qst h)]; ring
    rw [e, lamL_frob, map_pow, hs0, ser0_cc]
  simp only [map_sum, hR] at hlam
  have := congrArg (rootH h) hlam
  rw [rootH_pow] at this
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun i => rootH h (∑ j ∈ Finset.range (Qst h), _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun j => rootH h (_ * _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, rootH_pow, rootH_apply h (lamL h (P.1 0) _), lamL_apply]
  simp only [agRow]
  ring
theorem gen_main (h : ℕ) (Q : Pt h → RationalPlace F256 (SourceField h))
    (hQ : ∀ P, IsAgPlace h P (Q P)) :
    ∃ (G : Divisor (GlobalPlace F256 (SourceField h))) (hG : ∀ P, G (Q P).place = 0),
      (80 * 16 ^ h : ℤ) ≤ Divisor.degree GlobalPlace.residueDegree G ∧
      Divisor.degree GlobalPlace.residueDegree G ≤ 119 * 16 ^ h ∧
      ∀ f : GlobalPlace.riemannRochSubmodule G, agEvaluationLinearMap G Q hG f ∈ agCode h := by
  obtain ⟨G, hG, hlo, hhi, htr⟩ := ag_trace_integral h Q hQ
  refine ⟨G, hG, hlo, hhi, fun f => ?_⟩
  have hQpos : 0 < Qst h := by unfold Qst; positivity
  obtain ⟨Pa, hdeg, hexp⟩ := fQ_expand h (f : SourceField h) (fun a => htr f f.2 a 0 hQpos)
  let c : RowIdx h → F256 := fun ρ => rootH h ((Pa ρ.2.1).coeff (Qst h * ρ.1 + ρ.2.2))
  have heq : agEvaluationLinearMap G Q hG f = ∑ ρ, c ρ • agRow h ρ := by
    funext P
    obtain ⟨ι, hι, hreg⟩ := ag_taylor h P (Q P) (hQ P)
    obtain ⟨g, hg, hg0⟩ := hreg (f : SourceField h) (evaluationRegularity G Q hG f P)
    have hev : agEvaluationLinearMap G Q hG f P =
        (Q P).evaluateRegular (f : SourceField h) (evaluationRegularity G Q hG f P) := rfl
    rw [hev, ← hg0, point_formula h P ι hι (f : SourceField h) g hg Pa hdeg hexp]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type] at *
  rw [heq]
  exact Submodule.sum_mem _ fun ρ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ρ, rfl⟩)
end
end GenProof
theorem solution (h : ℕ) (Q : Pt h → RationalPlace F256 (SourceField h))
    (hQ : ∀ P, IsAgPlace h P (Q P)) :
    ∃ (G : Divisor (GlobalPlace F256 (SourceField h))) (hG : ∀ P, G (Q P).place = 0),
      (80 * 16 ^ h : ℤ) ≤ Divisor.degree GlobalPlace.residueDegree G ∧
      Divisor.degree GlobalPlace.residueDegree G ≤ 119 * 16 ^ h ∧
      ∀ f : GlobalPlace.riemannRochSubmodule G, agEvaluationLinearMap G Q hG f ∈ agCode h :=
  GenProof.gen_main h Q hQ
