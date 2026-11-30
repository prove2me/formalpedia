-- Prove2me | solution 1 for RennerKoenig.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T11:19:40.934936+00:00
-- url     : https://prove2.me/submissions/110090ef-8bba-4a0f-8716-bb92e7039f51

import Mathlib
import Definitions.hex_64.hex_73.Def_ScutaruFid_IsDensityOperator
import Definitions.hex_88.hex_86.Def_RennerKoenig_chosenBasis
import Definitions.hex_33.hex_79.Def_RennerKoenig_nonUnif
import Definitions.hex_82.hex_d4.Def_RennerKoenig_hsNonUnif
import Definitions.hex_4e.hex_4a.Def_RennerKoenig_S0
import Theorems.hex_9d.hex_8d.Thm_RennerKoenig_lemma_A_2

open RennerKoenig QAlgorithms.Papers.Independent.Dependency50.P13
open scoped InnerProductSpace

open ContinuousLinearMap
open scoped ComplexOrder ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem parseval_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖^2) (‖x‖^2) := by
  have hh := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert hh using 1
  · ext i
    change _ = (inner ℂ x (b i) * inner ℂ (b i) x).re
    rw [mul_comm, ← inner_conj_symm x (b i), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [inner_self_eq_norm_sq_to_K]
    change ‖x‖^2 = ((Complex.ofReal ‖x‖)^2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem density_norm {ι : Type*} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (ht : ScutaruFid.IsDensityOperator b T) : ‖T‖ ≤ 1 := by
  obtain ⟨_,⟨hstar,hpos⟩,htrace⟩ := ht
  have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint T from hstar)
  have ht0 : 0 ≤ T := (nonneg_iff_isPositive _).2 ((isPositive_iff_complex _).2
    (fun x => ⟨sym.coe_re_inner_apply_self x, by have hh := hpos x; rw [← adjoint_inner_left T x x,hstar] at hh; exact hh⟩))
  let S := CFC.sqrt T
  have hs : S.adjoint = S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hs2 : S*S = T := CFC.sqrt_mul_sqrt_self T ht0
  have diag (x : H) : inner ℂ x (T x) = (‖S x‖^2 : ℝ) := by
    rw [← hs2]; change inner ℂ x (S (S x)) = _
    rw [← adjoint_inner_left, hs, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  change (∑' i, inner ℂ (b i) (T (b i))) = 1 at htrace
  have summ : Summable (fun i => inner ℂ (b i) (T (b i))) := by
    by_contra hn; simp [tsum_eq_zero_of_not_summable hn] at htrace
  have mass : HasSum (fun i => ‖S (b i)‖^2) 1 := by
    simpa only [Complex.reCLM_apply,diag,Complex.ofReal_re,Complex.one_re] using (summ.hasSum_iff.2 htrace).mapL Complex.reCLM
  have bound : ‖S‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hsq := (parseval_sq b (S x)).summable.tsum_le_tsum
      (g := fun i => ‖S (b i)‖^2*‖x‖^2) (fun i => by
        rw [← adjoint_inner_left, hs, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2) (mass.summable.mul_right _)
    simpa [(parseval_sq b (S x)).tsum_eq, tsum_mul_right, mass.tsum_eq] using hsq
  rw [← hs2]; exact (norm_mul_le _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr bound) (norm_nonneg S)])

private theorem block_norm {α : Type*} (x : α) (T : H →L[ℂ] H) : ‖block x T‖ ≤ ‖T‖ := by
  classical
  let J := lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 x
  have hj : ‖J‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun v => by
    simp [J,lp.singleContinuousLinearMap_apply,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)])
  change ‖J ∘L T ∘L J.adjoint‖ ≤ _
  calc
    _ ≤ ‖J‖ * (‖T‖ * ‖J.adjoint‖) := (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le ..) (norm_nonneg _))
    _ ≤ 1 * (‖T‖ * 1) := by rw [adjoint.norm_map]; gcongr
    _ = _ := by ring

private theorem weighted_sum {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H)
    (hF : ∀ i, ‖F i‖ ≤ 1) : Summable (fun i => ((P i).toReal : ℂ) • F i) :=
  (ENNReal.summable_toReal P.tsum_coe_ne_top).of_norm_bounded (fun i => by
    rw [norm_smul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hF i))

private theorem adj_single {α : Type*} [DecidableEq α] (i : α) (v : Reg α H) :
    (lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 i).adjoint v = v i := by
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right,lp.singleContinuousLinearMap_apply,lp.inner_single_left]

open scoped Classical in
private theorem block_action {α : Type*} (i : α) (T : H →L[ℂ] H) (v : Reg α H) :
    block i T v = lp.single 2 i (T (v i)) := by
  simp [block,comp_apply,adj_single,lp.singleContinuousLinearMap_apply]



private noncomputable def sliceOp {Ω α : Type*} (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (i : α) : H →L[ℂ] H := ∑' a : X ⁻¹' {i}, ((P a).toReal : ℂ) • F a

private theorem avg_coord {Ω α : Type*} (P : PMF Ω) (X : Ω → α)
    (F : Ω → H →L[ℂ] H) (hF : ∀ i, ‖F i‖ ≤ 1) (v : Reg α H) (i : α) :
    avg P (withReg X F) v i = sliceOp P X F i (v i) := by
  classical
  let E := X ⁻¹' {i}
  have h := ((weighted_sum P (withReg X F) (fun j => (block_norm _ _).trans (hF j))).hasSum.mapL
    (ContinuousLinearMap.apply ℂ (Reg α H) v)).mapL (lp.evalCLM ℂ (fun _ : α => H) 2 i)
  have hs : Summable (fun j : E => ((P j).toReal : ℂ) • F j) := (weighted_sum P F hF).subtype E
  have hright := hs.hasSum.mapL (ContinuousLinearMap.apply ℂ H (v i))
  rw [← show lp.evalCLM ℂ (fun _ : α => H) 2 i ((ContinuousLinearMap.apply ℂ (Reg α H) v) (avg P (withReg X F))) =
    (avg P (withReg X F) v) i from rfl, avg, ← h.tsum_eq]
  change _ = (ContinuousLinearMap.apply ℂ H (v i)) (∑' j : E, ((P j).toReal : ℂ) • F j)
  rw [← hright.tsum_eq]
  change _ = ∑' j : E, ((P j).toReal : ℂ) • F j (v i)
  rw [tsum_subtype E (fun j => ((P j).toReal : ℂ) • F j (v i))]
  apply tsum_congr; intro j
  change ((P j).toReal : ℂ) • ((block (X j) (F j) v) i) = _
  rw [block_action,lp.single_apply]
  by_cases hi : X j=i
  · simp [E,hi,Pi.single_eq_same]
  · simp [E,hi,Pi.single_eq_of_ne (Ne.symm hi)]

private theorem ideal_coord {α : Type*} [Fintype α] (T : H →L[ℂ] H) (v : Reg α H) (i : α) :
    ((ideal α T) v) i = (Fintype.card α : ℂ)⁻¹ • T (v i) := by
  classical
  simp only [ideal,smul_apply,lp.coeFn_smul,Pi.smul_apply,sum_apply,lp.coeFn_sum,Finset.sum_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [block_action,lp.single_apply]
  · intro j _ hj; simp [block_action,lp.single_apply,Pi.single_eq_of_ne hj.symm]
  · simp

private theorem positive_density {T : H →L[ℂ] H} (h : ScutaruFid.IsDensityOperator (chosenBasis H) T) : 0 ≤ T := by
  have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint T from h.2.1.1)
  exact (nonneg_iff_isPositive _).2 ((isPositive_iff_complex _).2
    (fun x => ⟨sym.coe_re_inner_apply_self x, by have hh := h.2.1.2 x; rw [← adjoint_inner_left T x x,h.2.1.1] at hh; exact hh⟩))

private theorem psd_scale {T : H →L[ℂ] H} (h : 0 ≤ T) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ (c : ℂ) • T :=
  (nonneg_iff_isPositive _).2 (((nonneg_iff_isPositive _).1 h).smul_of_nonneg (by exact_mod_cast hc))

private theorem psd_kernel {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hBA : A ≤ B) {v : H}
    (hv : B v=0) : A v=0 := by
  have hn := ((nonneg_iff_isPositive _).1 (sub_nonneg.mpr hBA)).re_inner_nonneg_right v
  simp only [sub_apply,hv,zero_sub,inner_neg_right] at hn
  change 0 ≤ (-inner ℂ v (A v)).re at hn
  rw [Complex.neg_re,neg_nonneg] at hn
  let S := CFC.sqrt A
  have hs : S.adjoint = S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have eq : S*S = A := CFC.sqrt_mul_sqrt_self _ hA
  rw [← eq] at hn ⊢
  change S (S v) = 0
  change (inner ℂ v (S (S v))).re ≤ 0 at hn
  rw [← adjoint_inner_left,hs,inner_self_eq_norm_sq_to_K] at hn
  change ((Complex.ofReal ‖S v‖)^2).re ≤ 0 at hn
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at hn
  have hz : S v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (S v)])
  simp [hz]

private theorem slice_sum {Ω α : Type*} [Fintype α] (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (hF : ∀ i, ‖F i‖ ≤ 1) : ∑ i, sliceOp P X F i = avg P F := by
  simpa only [tsum_fintype,sliceOp,avg] using ((weighted_sum P F hF).hasSum.tsum_fiberwise X).tsum_eq

private theorem slice_pos {Ω α : Type*} (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (hF : ∀ i, 0 ≤ F i) (i : α) : 0 ≤ sliceOp P X F i :=
  tsum_nonneg fun i => psd_scale (hF i) ENNReal.toReal_nonneg

theorem solution {Ω α : Type*} [Fintype α] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : PMF Ω) (X : Ω → α) (ρ : Ω → H →L[ℂ] H)
    (hρ : ∀ ω, ScutaruFid.IsDensityOperator (chosenBasis H) (ρ ω))
    (hfin : FiniteDimensional ℂ (LinearMap.range ((avg P ρ : H →L[ℂ] H) : H →ₗ[ℂ] H))) :
    nonUnif P X ρ ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (S0 (avg P ρ) / 2) * Real.sqrt ((Fintype.card α : ℝ) * hsNonUnif P X ρ) := by
  classical
  let A := avg P ρ
  let V := LinearMap.range (A : H →ₗ[ℂ] H)
  let T := avg P (withReg X ρ) - ideal α A
  let L (i : α) := sliceOp P X ρ i
  have hn i := density_norm _ (hρ i)
  have hp i := slice_pos P X ρ (fun ω => positive_density (hρ ω)) i
  have sumL : ∑ i, L i = A := slice_sum P X ρ hn
  have posA : 0 ≤ A := sumL ▸ Finset.sum_nonneg fun i _ => hp i
  have ha : A.adjoint = A := posA.isSelfAdjoint
  have incl (i : α) (x : H) : L i x ∈ V := by
    rw [← V.orthogonal_orthogonal]
    intro v hv
    change v ∈ A.rangeᗮ at hv
    rw [orthogonal_range, ha] at hv
    have hi : L i ≤ A := sumL ▸ Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    have hz := psd_kernel (hp i) hi (show A v = 0 from hv)
    have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint (L i) from (hp i).isSelfAdjoint)
    rw [show inner ℂ v (L i x) = inner ℂ (L i v) x from (sym v x).symm,hz,inner_zero_left]
  have action (v : Reg α H) (i : α) : (T v) i = L i (v i) - (Fintype.card α : ℂ)⁻¹ • A (v i) := by
    change (avg P (withReg X ρ) v) i - ((ideal α A) v) i = _
    rw [avg_coord P X ρ hn,ideal_coord]
  let W := LinearMap.range (T : Reg α H →ₗ[ℂ] Reg α H)
  have mem (w : W) (i : α) : (w : Reg α H) i ∈ V := by
    obtain ⟨v,hv⟩ := w.2
    change T v = w.val at hv
    rw [← hv,action]
    exact V.sub_mem (incl i _) (V.smul_mem _ ⟨v i,rfl⟩)
  let map : W →ₗ[ℂ] (α → V) :=
    { toFun := fun w i => ⟨(w : Reg α H) i,mem w i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective map := by
    intro a b hab; apply Subtype.ext; apply lp.ext; funext i
    exact congrArg (fun f : α → V => (f i : H)) hab
  letI : FiniteDimensional ℂ W := FiniteDimensional.of_injective map inj
  have rank : rankOp T ≤ Fintype.card α * rankOp A := by
    simpa [rankOp,Module.finrank_pi_fintype,V,W] using map.finrank_le_finrank_of_injective inj
  have symT : T.adjoint = T := by
    apply isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change inner ℂ (T x) y = inner ℂ x (T y)
    simp only [lp.inner_eq_tsum,action,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right]
    apply tsum_congr; intro i
    have hs := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint (L i) from (hp i).isSelfAdjoint)
    have hsA := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint A from ha)
    simp only [map_inv₀,map_natCast]
    exact congrArg₂ (·-·) (hs _ _) (congrArg (_ * ·) (hsA _ _))
  have bound := RennerKoenig.lemma_A_2 T (by rw [symT]) inferInstance
  rw [symT] at bound
  have ent : Real.sqrt (rankOp A) ≤ (2:ℝ)^(S0 A/2) := by
    by_cases hz : rankOp A = 0
    · simp [S0,hz]
    have pos : 0 < (rankOp A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [S0,div_eq_mul_inv,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) pos]
    rw [Real.sqrt_eq_rpow,one_div]
  change (2:ℝ)⁻¹ * traceNormValue T ≤ _
  change _ ≤ (1/2:ℝ) * (2:ℝ)^(S0 A/2) * Real.sqrt ((Fintype.card α:ℝ) * (tr (T*T)).re)
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have hrank := Real.sqrt_le_sqrt (show (rankOp T:ℝ) ≤ Fintype.card α * (rankOp A:ℝ) by exact_mod_cast rank)
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hrank
  have fin := mul_le_mul_of_nonneg_right (hrank.trans (mul_le_mul_of_nonneg_left ent (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg (tr (T*T)).re)
  linarith only [bound,fin]
