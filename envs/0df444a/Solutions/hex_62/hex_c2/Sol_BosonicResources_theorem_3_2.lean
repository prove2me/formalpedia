-- Prove2me | solution 2 for BosonicResources.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T18:46:00.455253+00:00
-- url     : https://prove2.me/submissions/9b9e0a00-3ed3-455f-bf59-4e746e45355b

import Definitions.hex_c2.hex_32.Def_BosonicLearn_FockPOVM
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_b6.hex_c7.Def_BosonicLearn_collectiveSuccess
import Definitions.hex_a9.hex_54.Def_BosonicLearn_husimiQ
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_71.hex_38.Def_WildeQIT_Schumacher_tensorPow
import Mathlib
import Theorems.hex_8e.hex_11.Thm_BosonicLearn_coherent_weyl_integral
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_ac.hex_c3.Thm_BosonicLearn_effect_matrix_operator
import Theorems.hex_c8.hex_a4.Thm_BosonicLearn_effect_trace_pairing
import Theorems.hex_01.hex_68.Thm_BosonicLearn_eq_207
import Theorems.hex_03.hex_cb.Thm_BosonicLearn_gammaFock_basic
import Theorems.hex_0c.hex_be.Thm_BosonicLearn_gammaFock_mul
import Theorems.hex_56.hex_cb.Thm_BosonicLearn_gammaFock_weyl
import Theorems.hex_66.hex_8b.Thm_BosonicLearn_gaussianAt_of_characteristic
import Theorems.hex_da.hex_9f.Thm_BosonicLearn_husimi_fourier
import Theorems.hex_c1.hex_a8.Thm_BosonicLearn_isDensity_of_posSemidef
import Theorems.hex_9b.hex_a7.Thm_BosonicLearn_isDensity_prod
import Theorems.hex_dc.hex_78.Thm_BosonicLearn_isDensity_reindex
import Theorems.hex_ef.hex_96.Thm_BosonicLearn_state_ext_characteristic
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_ff.hex_f1.Thm_BosonicResources_lemma_C1
import Theorems.hex_ce.hex_b0.Thm_BosonicResources_passive_gauge_invariance
import Theorems.hex_64.hex_98.Thm_BosonicResources_pure_iff_det
import Theorems.hex_36.hex_69.Thm_BosonicResources_theorem_S6
import Theorems.hex_8e.hex_48.Thm_LogLogJam_Supplement_squeezed_fock_realization
import Theorems.hex_b7.hex_25.Thm_LogLogJam_lemma_4_8

section
open BosonicLearn MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne IsDensity)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal
namespace PurePacking
noncomputable section
def trunc {I : Type} [DecidableEq I] (s : Finset I) (x : Hilbert I) : Hilbert I :=
  ∑ i ∈ s, lp.single 2 i (x i)

lemma sum_sq {I : Type} (v : Hilbert I) : HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp v.property
  have eq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  have hh := h.hasSum
  rw [← eq] at hh
  simpa using hh

lemma rank_density {I : Type} [Countable I] (v : Hilbert I) (hv : ‖v‖=1) : IsDensity (rankOne v) := by
  have hd (u : I) : (rankOne v u u).re = ‖v u‖^2 := by
    rw [rankOne, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hs : HasSum (fun u => (rankOne v u u).re) 1 := by simpa only [hd,hv,one_pow] using (sum_sq v)
  refine isDensity_of_posSemidef _ ?_ hs.summable hs.tsum_eq
  intro F z
  let x := ∑ i ∈ F, star (z i) * v i
  have eq : ∑ i ∈ F, ∑ j ∈ F, star (z i) * rankOne v i j * z j = x * star x := by
    simp only [x, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [rankOne, star_mul', star_star]; ring
  rw [eq, Complex.star_def, Complex.mul_conj]; exact ⟨rfl, Complex.normSq_nonneg _⟩

lemma pure_law {I O : Type} [Countable I] [DecidableEq I] [MeasurableSpace O] (P : FockPOVM I O)
    (s : Set O) (hs : MeasurableSet s) (F : Hilbert I →L[ℂ] Hilbert I)
    (hF : ∀ (z : Hilbert I) i, HasSum (fun j => P.effect s i j * z j) (F z i))
    (v : Hilbert I) (hv : ‖v‖=1) :
    P.law (rankOne v) s = ENNReal.ofReal (inner ℂ v (F v)).re := by
  rw [P.law_born _ (rank_density v hv) s hs]
  have h (i : I) : HasSum (fun j => P.effect s i j * rankOne v j i) ((F v i) * star (v i)) := by
    refine ((hF v i).mul_right _).congr_fun fun j => ?_
    rw [rankOne, mul_assoc]
  simp_rw [(h _).tsum_eq]
  congr 2

private def opRoot {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : E →L[ℂ] E := CFC.sqrt T
private lemma root_quadratic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hp : T.IsPositive) (x : E) :
    (inner ℂ x (T x)).re = ‖opRoot T x‖^2 := by
  unfold opRoot
  have hT : 0 ≤ T := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hp
  have hs (x y : E) : inner ℂ (CFC.sqrt T x) y = inner ℂ x (CFC.sqrt T y) :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg T)).isSymmetric x y
  have he : CFC.sqrt T (CFC.sqrt T x) = T x := by
    change (CFC.sqrt T * CFC.sqrt T) x = T x
    rw [CFC.sqrt_mul_sqrt_self _ hT]
  rw [← he, ← hs]; simp [← Complex.ofReal_pow]
private lemma root_contract {I : Type} [Nonempty I] (F : Hilbert I →L[ℂ] Hilbert I) (hp : F.IsPositive)
    (hF : ‖F‖ ≤ 1) (v : Hilbert I) : ‖opRoot F v‖ ≤ ‖v‖ := by
  have h1 : ‖F v‖ ≤ ‖v‖ := by simpa using (F.le_opNorm v).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  have h := (Complex.re_le_norm (inner ℂ v (F v))).trans <| (norm_inner_le_norm v (F v)).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  rw [root_quadratic hp] at h
  nlinarith [norm_nonneg v, norm_nonneg (opRoot F v)]

private lemma finite_l2 {I E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset I)
    (v : I → ℂ) (z : I → E) (h : ∑ i ∈ s, ‖v i‖^2 ≤ 1) :
    ‖∑ i ∈ s, v i • z i‖ ≤ Real.sqrt (∑ i ∈ s, ‖z i‖^2) := by
  calc ‖∑ i ∈ s, v i • z i‖ ≤ ∑ i ∈ s, ‖v i • z i‖ := norm_sum_le _ _
       _ = ∑ i ∈ s, ‖v i‖ * ‖z i‖ := Finset.sum_congr rfl (fun i _ => norm_smul _ _)
       _ ≤ Real.sqrt (∑ i ∈ s, ‖v i‖^2) * Real.sqrt _ := Real.sum_mul_le_sqrt_mul_sqrt s _ _
       _ ≤ 1 * Real.sqrt _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr h) (Real.sqrt_nonneg _)
       _ = _ := one_mul _
set_option maxHeartbeats 1000000 in
private lemma root_trunc {I : Type} [Nonempty I] [DecidableEq I] (F : Hilbert I →L[ℂ] Hilbert I) (v : Hilbert I)
    (hv : ‖v‖=1) (s : Finset I) :
    ‖opRoot F (trunc s v)‖ ≤ Real.sqrt (∑ i ∈ s, ‖opRoot F (lp.single 2 i (1:ℂ))‖^2) := by
  have hsum : (∑ i ∈ s, ‖v i‖^2) ≤ 1 := by simpa [hv] using ((sum_sq v).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq (sum_sq v).tsum_eq
  have htr : trunc s v = ∑ i ∈ s, v i • lp.single 2 i (1:ℂ) := by
    unfold trunc
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← lp.single_smul,smul_eq_mul,mul_one]
  simp only [htr, map_sum, map_smul]
  exact finite_l2 s (fun i => v i) (fun i => opRoot F (lp.single 2 i (1:ℂ))) hsum

/-- If all pure hypotheses have at most 1/4 in norm outside a common basis cutoff,
a POVM that identifies all labels with probability 2/3 has at most four times as
many hypotheses as the dimension of the cutoff. -/
theorem cutoff_count {I O A : Type} [Countable I] [Nonempty I] [DecidableEq I] [MeasurableSpace O] [Fintype A]
    (P : FockPOVM I O) (B : A → Set O) (hB : ∀ a, MeasurableSet (B a))
    (hd : Pairwise (Function.onFun Disjoint B)) (v : A → Hilbert I) (hv : ∀ a, ‖v a‖=1)
    (T : Finset I) (htail : ∀ a, ‖v a - trunc T (v a)‖ ≤ 1/4)
    (hs : ∀ a, ENNReal.ofReal (2/3) ≤ P.law (rankOne (v a)) (B a)) :
    (Fintype.card A : ℝ) ≤ 4 * T.card := by
  classical
  choose F hF hpos hrow he using fun a => effect_matrix_operator (P.effect (B a)) (P.effect_form _ (hB a))
  let e (i : I) : Hilbert I := lp.single 2 i (1:ℂ)
  have he1 i : ‖e i‖ = 1 := by unfold e; rw [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]; simp
  let d a i := ‖opRoot (F a) (e i)‖^2
  have hda (a : A) : 1/4 ≤ ∑ i ∈ T, d a i := by
    have hp := hs a
    rw [pure_law P _ (hB a) _ (hrow a) _ (hv a), root_quadratic (hpos a)] at hp
    have hq : (2/3:ℝ) ≤ ‖opRoot (F a) (v a)‖^2 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hp
    have hadd := norm_add_le (opRoot (F a) (v a - trunc T (v a))) (opRoot (F a) (trunc T (v a)))
    rw [← map_add,sub_add_cancel] at hadd
    have h := hadd.trans (add_le_add ((root_contract _ (hpos a) (hF a) _).trans (htail a)) (root_trunc _ _ (hv a) T))
    change ‖opRoot (F a) (v a)‖ ≤ 1/4 + Real.sqrt (∑ i ∈ T, d a i) at h
    have hn : 0 ≤ ∑ i ∈ T, d a i := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr := Real.sq_sqrt hn
    have hs : 3/4 ≤ ‖opRoot (F a) (v a)‖ := by nlinarith [norm_nonneg (opRoot (F a) (v a))]
    nlinarith [Real.sqrt_nonneg (∑ i ∈ T, d a i)]
  have hdi (i : I) : ∑ a, d a i ≤ 1 := by
    have hP := P.law_prob _ (rank_density (e i) (he1 i))
    have hsum : ∑ a, P.law (rankOne (e i)) (B a) ≤ 1 := by
      calc ∑ a, P.law (rankOne (e i)) (B a) = ∑' a, P.law (rankOne (e i)) (B a) := (tsum_fintype _).symm
           _ = P.law (rankOne (e i)) (⋃ a, B a) := (measure_iUnion hd hB).symm
           _ ≤ _ := prob_le_one
    have hh (a : A) : P.law (rankOne (e i)) (B a) = ENNReal.ofReal (d a i) := by
      rw [pure_law P _ (hB a) _ (hrow a) _ (he1 i), root_quadratic (hpos a)]
    simp_rw [hh] at hsum
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← ENNReal.ofReal_one] at hsum
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hsum
  have h := (Finset.sum_le_sum (fun a (_:a ∈ Finset.univ) => hda a)).trans <|
    (Finset.sum_comm ..).le.trans <| Finset.sum_le_sum (fun i (_:i∈T) => hdi i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  linarith
end
end PurePacking
end

section
namespace PurePacking
noncomputable section
open scoped BigOperators
def photons {I : Type} [Fintype I] (v : I → ℕ) : ℕ := ∑ i, v i
def cutoff (I : Type) [Fintype I] [DecidableEq I] (L : ℕ) : Finset (I → ℕ) :=
  (Fintype.piFinset fun _ : I => Finset.range (L+1)).filter (fun v => photons v ≤ L)
lemma mem_cut {I : Type} [Fintype I] [DecidableEq I] (v : I → ℕ) (L : ℕ) :
    v ∈ cutoff I L ↔ photons v ≤ L := by
  simp only [cutoff, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h i
  have h' : v i ≤ photons v := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega
lemma cut_card {I : Type} [Fintype I] [DecidableEq I] (L : ℕ) :
    (cutoff I L).card ≤ (Fintype.card I + 1)^L := by
  classical
  induction L with
  | zero =>
    have he : cutoff I 0 = {0} := by
      ext u
      rw [mem_cut, Finset.mem_singleton, Nat.le_zero, funext_iff]
      simp [photons]
    simp [he]
  | succ L ih =>
    let add (i : Option I) (v : I → ℕ) := match i with
      | none => v
      | some j => v + Pi.single j 1
    have hsub : cutoff I (L+1) ⊆ Finset.univ.biUnion (fun j : Option I => (cutoff I L).image (add j)) := by
      intro u hu
      rw [Finset.mem_biUnion]
      have hu' := (mem_cut _ _).mp hu
      by_cases h : photons u ≤ L
      · exact ⟨none, Finset.mem_univ _, Finset.mem_image.mpr ⟨u,(mem_cut _ _).mpr h,rfl⟩⟩
      have hi : ∃ i, 0 < u i := by
        by_contra! hh
        have hz : u = 0 := funext fun i => Nat.eq_zero_of_le_zero (hh i)
        simp [hz,photons] at h
      obtain ⟨i,hi⟩ := hi
      let v := Function.update u i (u i-1)
      have hv : v + Pi.single i 1 = u := by
        ext j; by_cases hj : j=i
        · subst j; simp [v]; omega
        · simp [v,Function.update_of_ne hj,Pi.single_eq_of_ne hj]
      have hvP : photons v + 1 = photons u := by
        calc photons v + 1 = photons (v + Pi.single i 1) := by simp [photons,Finset.sum_add_distrib]
             _ = _ := congrArg photons hv
      exact ⟨some i, Finset.mem_univ _, Finset.mem_image.mpr ⟨v,(mem_cut _ _).mpr (by omega),hv⟩⟩
    calc (cutoff I (L+1)).card ≤ _ := Finset.card_le_card hsub
         _ ≤ ∑ _j : Option I, (cutoff I L).card := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
         _ = (Fintype.card I + 1) * (cutoff I L).card := by simp
         _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih
end
end PurePacking
end

section
open PurePacking MeasureTheory
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne)
open scoped ENNReal
namespace PurePacking
noncomputable section
private lemma hasSum_pi_prod_of_nonneg {J : Type} (N : ℕ) : ∀ (f : Fin N → J → ℝ) (a : Fin N → ℝ),
    (∀ i k, 0 ≤ f i k) → (∀ i, HasSum (f i) (a i)) →
    HasSum (fun u : Fin N → J => ∏ i, f i (u i)) (∏ i, a i) := by
  induction N with
  | zero =>
    intro f a _ _
    simp
  | succ N ih =>
    intro f a hf0 hf
    have ih' := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i k => hf0 i.succ k) (fun i => hf i.succ)
    have hsum : Summable (fun p : J × (Fin N → J) => f 0 p.1 * ∏ i : Fin N, f i.succ (p.2 i)) :=
      Summable.mul_of_nonneg (f := f 0) (g := fun u : Fin N → J => ∏ i : Fin N, f i.succ (u i))
        (hf 0).summable ih'.summable (fun k => hf0 0 k)
        (fun u => Finset.prod_nonneg fun i _ => hf0 i.succ (u i))
    have hmul : HasSum (fun p : J × (Fin N → J) => f 0 p.1 * ∏ i : Fin N, f i.succ (p.2 i))
        (a 0 * ∏ i : Fin N, a i.succ) :=
      HasSum.mul (f := f 0) (g := fun u : Fin N → J => ∏ i : Fin N, f i.succ (u i)) (hf 0) ih' hsum
    rw [Fin.prod_univ_succ]
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) => J).hasSum_iff]
    refine hmul.congr_fun fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]


def tensorKet {I : Type} (N : ℕ) (v : Hilbert I) : Hilbert (Fin N → I) :=
  ⟨fun u => ∏ i, v (u i), (memℓp_gen_iff (p := 2) (by norm_num)).mpr (by
    have h := hasSum_pi_prod_of_nonneg N (fun _ i => ‖v i‖^2) (fun _ => ‖v‖^2)
      (fun _ _ => sq_nonneg _) (fun _ => sum_sq v)
    simpa only [norm_prod, Finset.prod_pow, ENNReal.toReal_ofNat, Real.rpow_two] using h.summable)⟩

lemma tensor_apply {I : Type} (N : ℕ) (v : Hilbert I) (u : Fin N → I) : tensorKet N v u = ∏ i, v (u i) := rfl

lemma tensor_norm {I : Type} (N : ℕ) (v : Hilbert I) (hv : ‖v‖=1) : ‖tensorKet N v‖=1 := by
  have h := hasSum_pi_prod_of_nonneg N (fun _ i => ‖v i‖^2) (fun _ => ‖v‖^2)
    (fun _ _ => sq_nonneg _) (fun _ => sum_sq v)
  have h' : HasSum (fun u => ‖tensorKet N v u‖^2) 1 := by simpa only [tensor_apply, norm_prod, Finset.prod_pow, hv, one_pow, Finset.prod_const_one] using h
  have eq := (sum_sq (tensorKet N v)).unique h'
  nlinarith [norm_nonneg (tensorKet N v)]

lemma tensor_dyad {I : Type} (N : ℕ) (v : Hilbert I) :
    WildeQIT.Schumacher.tensorPow N (rankOne v) = rankOne (tensorKet N v) := by
  ext i j; simp only [WildeQIT.Schumacher.tensorPow, Matrix.of_apply, rankOne, tensor_apply, star_prod, Finset.prod_mul_distrib]

lemma tensor_energy {I : Type} (N : ℕ) (v : Hilbert I) (hv : ‖v‖=1) (f : I → ℝ)
    (hf : ∀ x, 0 ≤ f x) (h : ℝ) (he : HasSum (fun u => f u * ‖v u‖^2) h) :
    HasSum (fun u => (∑ i, f (u i)) * ‖tensorKet N v u‖^2) ((N:ℝ)*h) := by
  classical
  have h0 : HasSum (fun u => ‖v u‖^2) 1 := by simpa only [hv,one_pow] using sum_sq v
  have hi (i : Fin N) : HasSum (fun u => f (u i) * ‖tensorKet N v u‖^2) h := by
    let F (j : Fin N) (k : I) := (if j=i then f k else 1) * ‖v k‖^2
    have hp := hasSum_pi_prod_of_nonneg N F (fun j => if j=i then h else 1) (fun j k => by
      by_cases e : j=i <;> simp [F,e,hf,mul_nonneg]) (fun j => by
      by_cases e : j=i <;> simp [F,e,he,h0])
    have e (u : Fin N→I) : (∏ j, F j (u j)) = f (u i) * ‖tensorKet N v u‖^2 := by
      simp only [F, Finset.prod_mul_distrib, tensor_apply, norm_prod, Finset.prod_pow]
      rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ i)]
    simpa only [e, Finset.prod_ite_eq', Finset.mem_univ, if_true] using hp
  have hh := hasSum_sum (s := Finset.univ) (fun i _ => hi i)
  simpa only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh

def photonCut (n N L : ℕ) : Finset (Fin N → Fin n → ℕ) :=
  (cutoff (Fin N × Fin n) L).map (Equiv.curry _ _ _).toEmbedding
lemma photonCut_card (n N L : ℕ) : (photonCut n N L).card ≤ (N*n+1)^L := by
  simpa only [photonCut, Finset.card_map, Fintype.card_prod, Fintype.card_fin] using cut_card (I := Fin N × Fin n) L
lemma photonCut_mem {n N L : ℕ} (u : Fin N → Fin n → ℕ) :
    u ∈ photonCut n N L ↔ (∑ i, photons (u i)) ≤ L := by
  classical
  unfold photonCut
  rw [Finset.mem_map_equiv, mem_cut]
  simp [photons, Fintype.sum_prod_type, Equiv.curry]

lemma trunc_apply {I : Type} [DecidableEq I] (s : Finset I) (v : Hilbert I) (i : I) :
    trunc s v i = if i ∈ s then v i else 0 := by
  unfold trunc
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply]
  exact Finset.sum_pi_single i (fun i => v i) s
lemma cutoff_tail {n N : ℕ} (v : Hilbert (Fin n → ℕ)) (hv : ‖v‖=1) (E Emax : ℝ) (hE : E ≤ Emax)
    (he : HasSum (fun u => (photons u:ℝ) * ‖v u‖^2) E) :
    let L := ⌊16*(N:ℝ)*Emax⌋₊
    ‖tensorKet N v - trunc (photonCut n N L) (tensorKet N v)‖ ≤ 1/4 := by
  classical
  let L := ⌊16*(N:ℝ)*Emax⌋₊
  let w := tensorKet N v
  let T := photonCut n N L
  change ‖w - trunc T w‖ ≤ _
  have heN := tensor_energy N v hv (fun u => (photons u:ℝ)) (fun _ => by positivity) E he
  have hf : 16*(N:ℝ)*E < (L:ℝ)+1 := (mul_le_mul_of_nonneg_left hE (by positivity)).trans_lt (Nat.lt_floor_add_one _)
  have hc (u : Fin N → Fin n → ℕ) : ‖(w-trunc T w) u‖^2 * (L+1:ℕ) ≤ (∑ i, (photons (u i):ℝ)) * ‖w u‖^2 := by
    simp only [lp.coeFn_sub, Pi.sub_apply, trunc_apply]
    by_cases h : u∈T
    · simp [h, Finset.sum_nonneg, mul_nonneg]
    · have h' := (photonCut_mem u).not.mp h
      have h'' : L+1 ≤ ∑ i, photons (u i) := by omega
      rw [if_neg h,sub_zero,mul_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h'') (sq_nonneg _)
  have H := ((sum_sq (w-trunc T w)).mul_right ((L+1:ℕ):ℝ)).summable.tsum_le_tsum hc heN.summable
  rw [((sum_sq (w-trunc T w)).mul_right ((L+1:ℕ):ℝ)).tsum_eq, heN.tsum_eq] at H
  push_cast at H
  by_contra! h
  have h2 : (1/16:ℝ) < ‖w-trunc T w‖^2 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr h2) (show 0 < (L:ℝ)+1 by positivity)]

end
end PurePacking
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open LogLogJam LogLogJam.Supplement BosonicLearn
open scoped Matrix ENNReal
namespace GaussianLearningKL

noncomputable def baseCov (n : ℕ) (a b : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (a • 1) 0 0 (b • 1)

private theorem tanh_half_log (L : ℝ) (hL : 0 < L) :
    Real.tanh (Real.log L/2) = (L-1)/(L+1) := by
  let r := Real.log L/2
  have e2 : Real.exp r * Real.exp r = L := by
    rw [← Real.exp_add, show r+r=Real.log L by dsimp [r]; ring, Real.exp_log hL]
  change Real.tanh r = _
  rw [Real.tanh_eq, Real.exp_neg]
  have hx := Real.exp_pos r
  have hden : 0 < Real.exp r + (Real.exp r)⁻¹ := by positivity
  field_simp
  nlinarith [e2]

private theorem covariance_zero_phase (n : ℕ) (L : ℝ) :
    (1/2 : ℝ) • qpMat (VsqK L 0 n) = baseCov n (L/2) (L⁻¹/2) := by
  have hr : rot 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rot, Matrix.one_apply]
  have hs : Vsq L 0 = !![L, 0; 0, L⁻¹] := by simp [Vsq, hr]
  ext i j
  cases i <;> cases j <;>
    simp [baseCov, qpMat, qpIdx, VsqK, Matrix.kroneckerMap_apply, hs,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    split_ifs <;> ring

/-- A centered one-mode squeezed vacuum with diagonal physical covariance (L/2,1/(2L)). -/
theorem single_mode_squeezed (L : ℝ) (hL : 1 ≤ L) :
    ∃ ρ : State (Occupation (Fin 1)), IsGaussianState ρ 0 (baseCov 1 (L/2) (L⁻¹/2)) := by
  let r := Real.log L/2
  have hr : 0 ≤ r := by dsimp [r]; exact div_nonneg (Real.log_nonneg hL) (by norm_num)
  obtain ⟨ρ, hρ, _⟩ := squeezed_fock_realization r 0 hr
  refine ⟨ρ, ?_⟩
  have h := hρ.2
  unfold IsGaussQP at h
  have hm : (Matrix.of fun _ _ : Fin 1 => (Real.tanh r : ℂ) * Complex.exp ((2*0 : ℝ)*Complex.I)) =
      ((((L - 1) / (L + 1) : ℝ) * Complex.exp (2 * (0:ℝ) * Complex.I)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [r, tanh_half_log L (by linarith : 0 < L)]
  rw [hm, (lemma_4_8 L 0 hL 1).2, covariance_zero_phase] at h
  simpa only [show (qpVec (0 : Q 1 → ℝ)) = 0 by funext i; cases i <;> rfl] using h

end GaussianLearningKL
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open BosonicLearn
open scoped ENNReal Matrix ComplexOrder
namespace GaussianLearningKL
noncomputable section
private def PP (α : Type) [Fintype α] : Prop :=
  ∀ (f : α → ℕ → ℂ) (s : α → ℂ),
      (∀ i, Summable fun k => ‖f i k‖) → (∀ i, HasSum (f i) (s i)) →
      Summable (fun w : α → ℕ => ‖∏ i, f i (w i)‖) ∧
      HasSum (fun w : α → ℕ => ∏ i, f i (w i)) (∏ i, s i)

private lemma PP_equiv (α β : Type) [Fintype α] [Fintype β] (e : α ≃ β) (ih : PP α) : PP β := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (e i)) (fun i => s (e i)) (fun i => hn (e i))
    (fun i => hs (e i))
  let E : (β → ℕ) ≃ (α → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  have hE : ∀ w : β → ℕ, ∏ i, f (e i) (E w i) = ∏ j, f j (w j) := by
    intro w
    exact Equiv.prod_comp e (fun j => f j (w j))
  have hsE : ∏ i, s (e i) = ∏ j, s j := Equiv.prod_comp e s
  refine ⟨?_, ?_⟩
  · have := (Equiv.summable_iff E).mpr h1
    have hfun : ((fun w : α → ℕ => ‖∏ i, f (e i) (w i)‖) ∘ E) =
        fun w : β → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      show ‖∏ i, f (e i) (E w i)‖ = _
      rw [hE]
    rw [hfun] at this
    exact this
  · have := (Equiv.hasSum_iff E).mpr h2
    have hfun : ((fun w : α → ℕ => ∏ i, f (e i) (w i)) ∘ E) =
        fun w : β → ℕ => ∏ j, f j (w j) := by
      funext w
      show ∏ i, f (e i) (E w i) = _
      rw [hE]
    rw [hfun, hsE] at this
    exact this

private lemma PP_empty : PP PEmpty := by
  intro f s _ _
  have h := hasSum_unique (fun w : PEmpty → ℕ => ∏ i, f i (w i))
  have hn := hasSum_unique (fun w : PEmpty → ℕ => ‖∏ i, f i (w i)‖)
  refine ⟨hn.summable, ?_⟩
  convert h using 1
  simp

private lemma PP_option (α : Type) [Fintype α] (ih : PP α) : PP (Option α) := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (some i)) (fun i => s (some i)) (fun i => hn (some i))
    (fun i => hs (some i))
  let E : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd (β := fun _ => ℕ)
  have hmulN : Summable fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖ :=
    Summable.mul_norm (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hn none) h1
  have hmulS : Summable fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i) :=
    hmulN.of_norm
  have hmul : HasSum (fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i))
      (s none * ∏ i, s (some i)) :=
    HasSum.mul (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hs none) h2 hmulS
  have hEw : ∀ w : Option α → ℕ, E w = (w none, fun i => w (some i)) := fun w => rfl
  refine ⟨?_, ?_⟩
  · have h3 := (Equiv.summable_iff E).mpr hmulN
    have hfun : ((fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖) ∘ E) =
        fun w : Option α → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun] at h3
    exact h3
  · have h3 := (Equiv.hasSum_iff E).mpr hmul
    have hfun : ((fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i)) ∘ E) =
        fun w : Option α → ℕ => ∏ j, f j (w j) := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun, ← Fintype.prod_option s] at h3
    exact h3

private lemma hasSum_pi_prod (I : Type) [Fintype I] : PP I := by
  refine Fintype.induction_empty_option (P := fun (α : Type) [Fintype α] => PP α) ?_ ?_ ?_ I
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact PP_equiv α β e ih
  · exact PP_empty
  · intro α _ ih
    exact PP_option α ih

private lemma tensorPow_apply {a : Type} (N : ℕ) (M : Matrix a a ℂ) (x y : Fin N → a) :
    WildeQIT.Schumacher.tensorPow N M x y = ∏ i, M (x i) (y i) := rfl

private lemma isDensity_tensorPow_zero {a : Type} (M : Matrix a a ℂ) :
    IsDensity (WildeQIT.Schumacher.tensorPow 0 M) := by
  have hX : ∀ x y : Fin 0 → a, WildeQIT.Schumacher.tensorPow 0 M x y = 1 := by
    intro x y
    rw [tensorPow_apply]
    simp
  refine isDensity_of_posSemidef _ ?_ ?_ ?_
  · intro s z
    have h : ∑ i ∈ s, ∑ j ∈ s, star (z i) * WildeQIT.Schumacher.tensorPow 0 M i j * z j =
        star (∑ i ∈ s, z i) * ∑ i ∈ s, z i := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hX, mul_one]
    rw [h]
    have h2 : star (∑ i ∈ s, z i) * ∑ i ∈ s, z i = ((Complex.normSq (∑ i ∈ s, z i) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h2]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩
  · exact (hasSum_fintype _).summable
  · rw [tsum_fintype]
    simp [hX]

private lemma isDensity_tensorPow {a : Type} (M : Matrix a a ℂ) (hM : IsDensity M) (N : ℕ) :
    IsDensity (WildeQIT.Schumacher.tensorPow N M) := by
  induction N with
  | zero => exact isDensity_tensorPow_zero M
  | succ N ih =>
    have h := isDensity_reindex (Fin.consEquiv fun _ : Fin (N + 1) => a) (isDensity_prod hM ih)
    have heq : (fun i j : Fin (N + 1) → a =>
        (fun p q : a × (Fin N → a) => M p.1 q.1 * WildeQIT.Schumacher.tensorPow N M p.2 q.2)
          ((Fin.consEquiv fun _ : Fin (N + 1) => a).symm i)
          ((Fin.consEquiv fun _ : Fin (N + 1) => a).symm j)) =
        WildeQIT.Schumacher.tensorPow (N + 1) M := by
      funext x y
      simp [tensorPow_apply, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]
    rw [heq] at h
    exact h


private def copyMatrix (n : ℕ) (ρ : State (Occupation (Fin 1))) : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ :=
  WildeQIT.Schumacher.tensorPow n (fun k l : ℕ => ρ.coefficients (fun _ => k) (fun _ => l))

private theorem copyDensity (n : ℕ) (ρ : State (Occupation (Fin 1))) : IsDensity (copyMatrix n ρ) := by
  apply isDensity_tensorPow
  exact isDensity_reindex (Equiv.funUnique (Fin 1) ℕ) ρ.density

private def tensorState (n : ℕ) (ρ : State (Occupation (Fin 1))) : State (Occupation (Fin n)) :=
  ⟨copyMatrix n ρ, copyDensity n ρ⟩

private def axis {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (i : Fin n) : Fin 1 × Fin 2 → ℝ :=
  fun a => ξ (i, a.2)

private theorem tensor_characteristic {n : ℕ} (ρ : State (Occupation (Fin 1)))
    (hconv : OscillatorCharacteristicSummable ρ.coefficients) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (tensorState n ρ).coefficients ξ =
      ∏ i, oscillatorCharacteristic ρ.coefficients (axis ξ i) := by
  let e := (Equiv.funUnique (Fin 1) ℕ).symm
  let G (i : Fin n) (u v : Occupation (Fin 1)) :=
    ρ.coefficients u v * oscillatorWeylKernel (axis ξ i) v u
  let f (i : Fin n) (u v : ℕ) := G i (e u) (e v)
  have hrow (i : Fin n) (k : ℕ) : Summable (f i k) :=
    e.summable_iff.mpr ((hconv (axis ξ i)).1 (e k))
  have hcol (i : Fin n) : Summable (fun k : ℕ => ∑' l : ℕ, f i k l) := by
    have h := e.summable_iff.mpr ((hconv (axis ξ i)).2)
    have he (k : ℕ) : ∑' l, f i k l = ∑' v, G i (e k) v := e.tsum_eq (G i (e k))
    simpa only [he, G, Function.comp_def] using h
  have hchar (i : Fin n) :
      ∑' k : ℕ, ∑' l : ℕ, f i k l = oscillatorCharacteristic ρ.coefficients (axis ξ i) := by
    have he (k : ℕ) : ∑' l, f i k l = ∑' v, G i (e k) v := e.tsum_eq (G i (e k))
    simp_rw [he]
    exact e.tsum_eq (fun u => ∑' v, G i u v)
  have hterm (u v : Occupation (Fin n)) :
      (tensorState n ρ).coefficients u v * oscillatorWeylKernel ξ v u = ∏ i, f i (u i) (v i) := by
    change (∏ i, ρ.coefficients (fun _ => u i) (fun _ => v i)) * (∏ j, _) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [f, G, e, axis, oscillatorWeylKernel]
    left
    congr 1
  have hrowPi (u : Occupation (Fin n)) :
      ∑' v : Occupation (Fin n), ∏ i, f i (u i) (v i) = ∏ i, ∑' l : ℕ, f i (u i) l :=
    (hasSum_pi_prod (Fin n) _ _ (fun i => (hrow i (u i)).norm) (fun i => (hrow i (u i)).hasSum)).2.tsum_eq
  unfold oscillatorCharacteristic
  simp_rw [hterm, hrowPi]
  have h := (hasSum_pi_prod (Fin n) (fun i k => ∑' l, f i k l) _ (fun i => (hcol i).norm)
     (fun i => (hcol i).hasSum)).2.tsum_eq
  exact h.trans (Finset.prod_congr rfl (fun i _ => hchar i))

def quadrature {n : ℕ} (x : Fin n × Fin 2) : Fin n ⊕ Fin n :=
  if x.2=0 then Sum.inl x.1 else Sum.inr x.1

def gamma (n : ℕ) (a b : ℝ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun i j => 2 * baseCov n a b (quadrature i) (quadrature j)

theorem gamma_symm (n : ℕ) (a b : ℝ) : (gamma n a b).transpose = gamma n a b := by
  have h : (baseCov n a b).transpose = baseCov n a b := by
    simp [baseCov, Matrix.fromBlocks_transpose]
  ext i j
  exact congrArg (2 * ·) (congrFun (congrFun h (quadrature i)) (quadrature j))

theorem variance_base {n : ℕ} (a b : ℝ) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm (gamma n a b) ξ =
      ∑ i, (2*a*ξ (i,0)^2 + 2*b*ξ (i,1)^2) := by
  simp [varianceForm, Fintype.sum_prod_type, Fin.sum_univ_two, gamma, quadrature,
    baseCov, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, ite_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem squeezed_base_exists (n : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∃ ρ : State (Occupation (Fin n)), IsGaussianState ρ 0 (baseCov n (L/2) (L⁻¹/2)) := by
  let a := L/2
  let b := L⁻¹/2
  obtain ⟨ρ,hρ⟩ := single_mode_squeezed L hL
  refine ⟨tensorState n ρ, gaussianAt_of_characteristic _ _ _ (gamma_symm n a b) ?_⟩
  intro ξ
  change oscillatorCharacteristic _ ξ =
    Complex.exp (((-varianceForm (gamma n a b) ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm 0 ξ : ℂ))
  rw [tensor_characteristic ρ hρ.1.2.2.1]
  have he (i : Fin n) : oscillatorCharacteristic ρ.coefficients (axis ξ i) =
      Complex.exp (((-(2*a*ξ (i,0)^2 + 2*b*ξ (i,1)^2)/4 : ℝ) : ℂ)) := by
    have hh := hρ.2 (axis ξ i)
    change _ = Complex.exp (((-varianceForm (gamma 1 a b) (axis ξ i)/4 : ℝ) : ℂ) +
      Complex.I * (meanForm 0 (axis ξ i) : ℂ)) at hh
    simpa [variance_base, axis, meanForm] using hh
  simp_rw [he]
  rw [← Complex.exp_sum]
  congr 1
  simp [variance_base, meanForm]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end GaussianLearningKL
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize IsDensity IsTraceClass
  NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory
open scoped ENNReal Matrix

open BosonicLearn

namespace GaussianLearningKL.Fock
noncomputable section

/-! ### `ℓ²` basics -/

open Classical in
/-- The basis vector `e_i` of `ℓ²(I)`. -/
def bv {I : Type} (i : I) : Hilbert I := lp.single 2 i (1 : ℂ)

lemma bv_apply_self {I : Type} (i : I) : (bv i : Hilbert I) i = 1 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp

lemma bv_apply_ne {I : Type} {i j : I} (h : j ≠ i) : (bv i : Hilbert I) j = 0 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp [h]

lemma inner_bv_left {I : Type} (i : I) (x : Hilbert I) : inner ℂ (bv i) x = x i := by
  classical
  unfold bv
  rw [lp.inner_single_left]
  simp

lemma inner_bv_right {I : Type} (i : I) (x : Hilbert I) :
    inner ℂ x (bv i) = star (x i) := by
  classical
  unfold bv
  rw [lp.inner_single_right]
  simp

lemma norm_bv {I : Type} (i : I) : ‖(bv i : Hilbert I)‖ = 1 := by
  classical
  unfold bv
  rw [lp.norm_single (by norm_num)]
  simp

lemma hasSum_bv {I : Type} (x : Hilbert I) : HasSum (fun i => x i • (bv i : Hilbert I)) x := by
  classical
  have h := lp.hasSum_single (p := 2) (E := fun _ : I => ℂ) (by norm_num) x
  refine h.congr_fun fun i => ?_
  unfold bv
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- Coordinates of the image of a vector under a bounded operator. -/
lemma clm_apply_hasSum {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I) :
    HasSum (fun w => y w * (A (bv w)) u) ((A y) u) := by
  have h := ((innerSL ℂ (bv u)).comp A).hasSum (hasSum_bv y)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_bv_left, map_smul,
    smul_eq_mul] at h
  exact h

/-- A bounded operator on `ℓ²` is determined by its matrix. -/
lemma clm_ext {I : Type} {A B : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ v u, (A (bv v)) u = (B (bv v)) u) : A = B := by
  ext y u
  refine (clm_apply_hasSum A y u).unique ?_
  refine (clm_apply_hasSum B y u).congr_fun fun w => ?_
  rw [h]

lemma lp_sum_sq_le {I : Type} (l : Hilbert I) (G : Finset I) :
    ∑ u ∈ G, ‖l u‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) l G
  simpa using h

/-- Cauchy–Schwarz in `ℓ²`, in absolute form. -/
lemma lp_cs {I : Type} (l r : Hilbert I) :
    Summable (fun u => ‖l u‖ * ‖r u‖) ∧ ∑' u, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
  have hb : ∀ s : Finset I, ∑ u ∈ s, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
    intro s
    calc ∑ u ∈ s, ‖l u‖ * ‖r u‖
        ≤ √(∑ u ∈ s, ‖l u‖ ^ 2) * √(∑ u ∈ s, ‖r u‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ √(‖l‖ ^ 2) * √(‖r‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (lp_sum_sq_le l s)) (Real.sqrt_le_sqrt (lp_sum_sq_le r s))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖l‖ * ‖r‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs := summable_of_sum_le (fun _ => by positivity) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-! ### Nuclear operators on `ℓ²` -/

/-- The matrix of a bounded operator. -/
def matOf {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Matrix I I ℂ :=
  fun u v => (A (bv v)) u

/-- `A = ∑ₖ |lₖ⟩⟨rₖ|` strongly, with `∑ₖ ‖lₖ‖‖rₖ‖ < ∞`. -/
def IsNuc {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I) : Prop :=
  Summable (fun k => ‖l k‖ * ‖r k‖) ∧ ∀ x, HasSum (fun k => inner ℂ (r k) x • l k) (A x)

/-- The operator `∑ₖ |lₖ⟩⟨rₖ|`. -/
def nucOp {I : Type} (l r : ℕ → Hilbert I) : Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, (innerSL ℂ (r k)).smulRight (l k)

lemma nucOp_isNuc {I : Type} (l r : ℕ → Hilbert I)
    (h : Summable (fun k => ‖l k‖ * ‖r k‖)) : IsNuc (nucOp l r) l r := by
  refine ⟨h, fun x => ?_⟩
  have hs : Summable (fun k => (innerSL ℂ (r k)).smulRight (l k)) := by
    refine Summable.of_norm ?_
    refine h.congr fun k => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  have h2 := (ContinuousLinearMap.apply ℂ (Hilbert I) x).hasSum hs.hasSum
  simpa [nucOp] using h2

lemma isNuc_entry {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) (u v : I) : HasSum (fun k => l k u * star (r k v)) (matOf A u v) := by
  have h2 := (innerSL ℂ (bv u)).hasSum (h.2 (bv v))
  simp only [innerSL_apply_apply, inner_bv_left, inner_bv_right, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  refine h2.congr_fun fun k => ?_
  ring

/-- The nuclear expansion of the matrix of a nuclear operator. -/
def expOf {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : NuclearExpansion (matOf A) :=
  ⟨l, r, h.1, fun i j => (isNuc_entry h i j).tsum_eq.symm⟩

/-- A nuclear expansion of the matrix of an operator is a nuclear decomposition of the operator. -/
lemma isNuc_of_exp {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (e : NuclearExpansion (matOf A)) : IsNuc A e.left e.right := by
  have h := nucOp_isNuc e.left e.right e.summable
  have hA : nucOp e.left e.right = A := by
    refine clm_ext fun v u => ?_
    have h1 := (isNuc_entry h u v).tsum_eq
    rw [← e.coefficients u v] at h1
    exact h1.symm
  rwa [hA] at h

/-- Every trace-class array is the matrix of a nuclear operator. -/
lemma exists_op {I : Type} (X : Matrix I I ℂ) (hX : IsTraceClass X) :
    ∃ (T : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I), IsNuc T l r ∧ matOf T = X := by
  obtain ⟨e⟩ := hX
  have h := nucOp_isNuc e.left e.right e.summable
  refine ⟨nucOp e.left e.right, e.left, e.right, h, ?_⟩
  funext u v
  rw [e.coefficients u v]
  exact (isNuc_entry h u v).tsum_eq.symm

lemma isNuc_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L (V.symm : Hilbert I →L[ℂ] Hilbert I))
      (fun k => V (l k)) (fun k => V (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := (V : Hilbert I →L[ℂ] Hilbert I).hasSum (h.2 (V.symm x))
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

lemma isNuc_comp {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc (A ∘L (V : Hilbert I →L[ℂ] Hilbert I)) l (fun k => V.symm (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := h.2 (V x)
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- The trace of a nuclear operator. -/
lemma isNuc_trace {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : HasSum (fun u => matOf A u u) (∑' k, inner ℂ (r k) (l k)) := by
  set f : ℕ × I → ℂ := fun p => l p.1 p.2 * star (r p.1 p.2) with hf
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, ?_⟩
    · refine (lp_cs (l k) (r k)).1.congr fun u => ?_
      simp [hf]
    · refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) h.1
      refine le_trans (le_of_eq ?_) (lp_cs (l k) (r k)).2
      refine tsum_congr fun u => ?_
      simp [hf]
  have h1 : ∀ k, HasSum (fun u => f (k, u)) (inner ℂ (r k) (l k)) := by
    intro k
    have h3 := lp.hasSum_inner (𝕜 := ℂ) (r k) (l k)
    refine h3.congr_fun fun u => ?_
    simp [hf]
  have h2 : ∀ u, HasSum (fun k => f (k, u)) (matOf A u u) := fun u => isNuc_entry h u u
  have h4 : HasSum (fun k => inner ℂ (r k) (l k)) (∑' p, f p) := hfs.hasSum.prod_fiberwise h1
  rw [h4.tsum_eq]
  have h5 : HasSum (fun p : I × ℕ => f p.swap) (∑' p, f p) :=
    (Equiv.prodComm I ℕ).hasSum_iff.mpr hfs.hasSum
  exact h5.prod_fiberwise h2

def Kd {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) : ℂ :=
  ∏ j, displacementMatrix (z j) (u j) (w j)

/-- The Weyl phase. -/
def ph {n : ℕ} (a b : Fin n → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

lemma ph_neg_self {n : ℕ} (z : Fin n → ℂ) : ph (-z) z = 1 := by
  unfold ph
  refine Finset.prod_eq_one fun j _ => ?_
  have h : ((-z) j * star (z j) - star ((-z) j) * z j) / 2 = 0 := by
    simp only [Pi.neg_apply, star_neg]
    ring
  rw [h, Complex.exp_zero]

lemma Kd_neg {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) :
    Kd (-z) w u = star (Kd z u w) := by
  unfold Kd
  rw [star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (displacementMatrix_unitary (z j) (w j) (u j)).1

lemma Kd_zero {n : ℕ} (u w : Fin n → ℕ) :
    Kd (0 : Fin n → ℂ) u w = if u = w then 1 else 0 := by
  unfold Kd
  have h : ∀ j, displacementMatrix ((0 : Fin n → ℂ) j) (u j) (w j) =
      if u j = w j then 1 else 0 := fun j => (displacementMatrix_unitary 0 (u j) (w j)).2.1
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_ite_zero]
  simp [funext_iff]

lemma Kd_mul {n : ℕ} (a b : Fin n → ℂ) (u v : Fin n → ℕ) :
    Summable (fun w : Fin n → ℕ => ‖Kd a u w‖ * ‖Kd b w v‖) ∧
    HasSum (fun w : Fin n → ℕ => Kd a u w * Kd b w v) (ph a b * Kd (a + b) u v) := by
  obtain ⟨h1, h2⟩ := displacementMatrix_prod_mul a b u v
  refine ⟨h1, ?_⟩
  unfold ph Kd
  rw [← Finset.prod_mul_distrib]
  exact h2

lemma Kd_col_memℓp {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) :
    Memℓp (fun u : Fin n → ℕ => Kd z u w) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (Kd_mul (-z) z w w).1.congr fun u => ?_
  rw [Kd_neg, norm_star]
  simp [sq]

/-- The `w`-th column of `D(z)`, as a vector of `ℓ²`. -/
def colV {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Hilbert (Fin n → ℕ) :=
  ⟨fun u => Kd z u w, Kd_col_memℓp z w⟩

lemma colV_apply {n : ℕ} (z : Fin n → ℂ) (w u : Fin n → ℕ) : colV z w u = Kd z u w := rfl

lemma colV_inner {n : ℕ} (z : Fin n → ℂ) (w w' : Fin n → ℕ) :
    inner ℂ (colV z w) (colV z w') = if w = w' then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have h := (Kd_mul (-z) z w w').2
  rw [neg_add_cancel, Kd_zero, ph_neg_self, one_mul] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Kd_neg, colV_apply, colV_apply]
  simp [mul_comm]

lemma colV_orthonormal {n : ℕ} (z : Fin n → ℂ) : Orthonormal ℂ (colV z) := by
  classical
  rw [orthonormal_iff_ite]
  intro w w'
  convert colV_inner z w w'

/-- The displacement `D(z)` as an isometry of `ℓ²`. -/
def Dop {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) →ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  (colV_orthonormal z).orthogonalFamily.linearIsometry

lemma Dop_bv {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Dop z (bv w) = colV z w := by
  classical
  unfold Dop bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

lemma Dop_apply {n : ℕ} (z : Fin n → ℂ) (y : Hilbert (Fin n → ℕ)) (u : Fin n → ℕ) :
    HasSum (fun w => y w * Kd z u w) ((Dop z y) u) := by
  have h := clm_apply_hasSum (Dop z).toContinuousLinearMap y u
  simpa [Dop_bv, colV_apply] using h

/-- The Weyl relation for the displacement operators. -/
lemma Dop_mul {n : ℕ} (a b : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop a (Dop b x) = ph a b • Dop (a + b) x := by
  have h : (Dop a).toContinuousLinearMap ∘L (Dop b).toContinuousLinearMap =
      ph a b • (Dop (a + b)).toContinuousLinearMap := by
    refine clm_ext fun v u => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, Dop_bv,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine (Dop_apply a (colV b v) u).unique ?_
    refine (Kd_mul a b u v).2.congr_fun fun w => ?_
    exact mul_comm _ _
  exact DFunLike.congr_fun h x

lemma colV_zero {n : ℕ} (w : Fin n → ℕ) : colV (0 : Fin n → ℂ) w = bv w := by
  ext u
  rw [colV_apply, Kd_zero]
  by_cases h : u = w
  · subst h
    simp [bv_apply_self]
  · simp [h, bv_apply_ne h]

lemma Dop_zero {n : ℕ} (x : Hilbert (Fin n → ℕ)) : Dop (0 : Fin n → ℂ) x = x := by
  have h : (Dop (0 : Fin n → ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Hilbert (Fin n → ℕ)) :=
    clm_ext fun v u => by simp [Dop_bv, colV_zero]
  exact DFunLike.congr_fun h x

lemma Dop_neg_cancel {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop (-z) (Dop z x) = x := by
  rw [Dop_mul, ph_neg_self, one_smul, neg_add_cancel, Dop_zero]

/-- The displacement `D(z)` as a unitary of `ℓ²`, with inverse `D(-z)`. -/
def Deq {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  { toLinearEquiv :=
      { toFun := Dop z
        map_add' := (Dop z).map_add
        map_smul' := (Dop z).map_smul
        invFun := Dop (-z)
        left_inv := Dop_neg_cancel z
        right_inv := fun x => by
          have h := Dop_neg_cancel (-z) x
          rwa [neg_neg] at h }
    norm_map' := (Dop z).norm_map }

lemma Deq_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Deq z x = Dop z x := rfl

lemma Deq_symm_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    (Deq z).symm x = Dop (-z) x := rfl

/-! ### The characteristic function -/

/-- The displacement amplitude of the Weyl operator `W(ξ)`. -/
def zetaOf {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => (-(ξ (j, 1) : ℂ) + Complex.I * (ξ (j, 0) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The displacement amplitude shifting the mean by `δ`. -/
def zOf {n : ℕ} (δ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => ((δ (j, 0) : ℂ) + Complex.I * (δ (j, 1) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The characteristic function of a nuclear operator is `∑ₖ ⟨rₖ, W(ξ) lₖ⟩`. -/
lemma char_eq {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf A) ξ = ∑' k, inner ℂ (r k) (Dop (zetaOf ξ) (l k)) := by
  have h1 : ∀ u : Fin n → ℕ, HasSum (fun v => matOf A u v * oscillatorWeylKernel ξ v u)
      (matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u) := by
    intro u
    have h := clm_apply_hasSum A (Dop (zetaOf ξ) (bv u)) u
    have h' : matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u = (A (Dop (zetaOf ξ) (bv u))) u := rfl
    rw [h']
    refine h.congr_fun fun v => ?_
    rw [Dop_bv, colV_apply, mul_comm]
    rfl
  unfold oscillatorCharacteristic
  rw [tsum_congr fun u => (h1 u).tsum_eq, (isNuc_trace (isNuc_comp (Deq (zetaOf ξ)) hA)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, Deq_apply]

end
end GaussianLearningKL.Fock
end

section
open GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory BosonicLearn BosonicResources
open scoped Matrix ENNReal
namespace GaussianLearningKL

noncomputable section

def ketOp {I : Type} (ψ : Hilbert I) := (innerSL ℂ ψ).smulRight ψ

def ketSeq {I : Type} (ψ : Hilbert I) (k : ℕ) : Hilbert I := if k=0 then ψ else 0

theorem ket_nuc {I : Type} (ψ : Hilbert I) : IsNuc (ketOp ψ) (ketSeq ψ) (ketSeq ψ) := by
  have hk (k : ℕ) : ‖ketSeq ψ k‖ * ‖ketSeq ψ k‖ = if k=0 then ‖ψ‖*‖ψ‖ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  refine ⟨by simp_rw [hk]; exact (hasSum_ite_eq 0 _).summable, fun x => ?_⟩
  have hx (k : ℕ) : inner ℂ (ketSeq ψ k) x • ketSeq ψ k =
      if k=0 then inner ℂ ψ x • ψ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  simp_rw [hx]
  exact hasSum_ite_eq 0 _

theorem ket_matrix {I : Type} (ψ : Hilbert I) : matOf (ketOp ψ) = rankOne ψ := by
  funext u v
  simp [matOf, ketOp, rankOne, inner_bv_right, mul_comm]

theorem ket_char {n : ℕ} (ψ : Hilbert (Occupation (Fin n))) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (rankOne ψ) ξ = inner ℂ ψ (Dop (zetaOf ξ) ψ) := by
  rw [← ket_matrix, char_eq (ket_nuc ψ)]
  have h (k : ℕ) : inner ℂ (ketSeq ψ k) (Dop (zetaOf ξ) (ketSeq ψ k)) =
      if k=0 then inner ℂ ψ (Dop (zetaOf ξ) ψ) else 0 := by
    by_cases hn : k=0 <;> simp [ketSeq,hn]
  simp_rw [h]
  simp

theorem squeezed_pure_base (n : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∃ (ρ : State (Occupation (Fin n))) (ψ : Hilbert (Occupation (Fin n))),
      ‖ψ‖ = 1 ∧ ρ.coefficients = rankOne ψ ∧ IsGaussianState ρ 0 (baseCov n (L/2) (L⁻¹/2)) := by
  obtain ⟨ρ,hρ⟩ := squeezed_base_exists n L hL
  have hd : (baseCov n (L/2) (L⁻¹/2)).det = (1/4 : ℝ)^n := by
    rw [baseCov, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul]
    simp only [Fintype.card_fin, Matrix.det_one, mul_one, ← mul_pow]
    congr 1
    have h : 0 < L := by linarith
    field_simp
    norm_num
  obtain ⟨ψ,h1,h2⟩ := (pure_iff_det ρ 0 _ hρ).mpr hd
  exact ⟨ρ,ψ,h1,h2,hρ⟩

end
end GaussianLearningKL
end

section
open PurePacking GaussianLearningKL GaussianLearningKL.Fock BosonicLearn
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne)
open scoped Matrix ENNReal
namespace PurePacking
noncomputable section
def sector (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (m+1)).filter (fun u => ∑i,u i = m)
lemma sector_mem {n m : ℕ} (u : Fin n → ℕ) : u∈sector n m ↔ ∑i,u i=m := by
  unfold sector
  rw [Finset.mem_filter,Fintype.mem_piFinset]
  constructor
  · exact And.right
  · intro h; refine ⟨fun i => ?_,h⟩
    rw [Finset.mem_range, ← h]; exact Nat.lt_succ_of_le (Finset.single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

abbrev Ket (n : ℕ) := Hilbert (Fin n → ℕ)
def fcol {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (k : Fin n → ℕ) : Ket n :=
  ∑ j ∈ sector n (∑ i, k i), gammaFock U j k • bv j
lemma fcol_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (k j : Fin n → ℕ) : fcol U k j = gammaFock U j k := by
  classical
  unfold fcol
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases he : ∑ i,j i = ∑ i,k i
  · rw [Finset.sum_eq_single j]
    · rw [bv_apply_self,mul_one]
    · intro b _ hne; rw [bv_apply_ne (Ne.symm hne),mul_zero]
    · exact fun hj => (hj ((sector_mem _).mpr he)).elim
  · rw [(gammaFock_basic U j k).1 he]
    apply Finset.sum_eq_zero
    intro b hb
    have hbj : j ≠ b := fun e => he (e ▸ (sector_mem _).mp hb)
    rw [bv_apply_ne hbj,mul_zero]

lemma fcol_inner {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) (j k : Fin n → ℕ) :
    inner ℂ (fcol U j) (fcol U k) = if j=k then 1 else 0 := by
  classical
  have h := gammaFock_mul Uᴴ U j k
  rw [hU, (gammaFock_basic U j k).2.2] at h
  rw [show fcol U j = ∑ i ∈ sector n (∑ a,j a), gammaFock U i j • bv i from rfl,sum_inner,h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_bv_left,fcol_apply,(gammaFock_basic U _ _).2.1]
  rfl

def rotKet {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) : Ket n →ₗᵢ[ℂ] Ket n :=
  (show Orthonormal ℂ (fcol U) by
    classical rw [orthonormal_iff_ite]; exact fun i j => fcol_inner U hU i j).orthogonalFamily.linearIsometry
lemma rot_basis {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) (k : Fin n→ℕ) :
    rotKet U hU (bv k) = fcol U k := by
  classical
  unfold rotKet bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

lemma rot_weyl_basis {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1)
    (z : Fin n → ℂ) (u v : Fin n → ℕ) :
    inner ℂ (fcol U u) (Dop z (fcol U v)) = Kd (Uᴴ*ᵥz) u v := by
  classical
  unfold fcol
  rw [map_sum,sum_inner]
  have km := gammaFock_weyl U hU z u v
  refine Eq.trans ?_ km
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,inner_smul_right,Dop_bv,inner_bv_left,colV_apply,(gammaFock_basic U _ _).2.1]
  unfold Kd
  rw [Complex.star_def]; ring

/-- Physical passive covariance of the Weyl representation on the full Fock space. -/
theorem rot_weyl {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1)
    (ψ : Ket n) (z : Fin n → ℂ) :
    inner ℂ (rotKet U hU ψ) (Dop z (rotKet U hU ψ)) = inner ℂ ψ (Dop (Uᴴ*ᵥz) ψ) := by
  let V := (rotKet U hU).toContinuousLinearMap
  have eq : V.adjoint ∘L (Dop z).toContinuousLinearMap ∘L V = (Dop (Uᴴ*ᵥz)).toContinuousLinearMap := by
    apply clm_ext
    intro v u
    rw [← inner_bv_left u]
    change inner ℂ (bv u) (V.adjoint (Dop z (V (bv v)))) = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (rotKet U hU (bv u)) (Dop z (rotKet U hU (bv v))) = (Dop (Uᴴ*ᵥz) (bv v)) u
    rw [rot_basis,rot_basis,rot_weyl_basis U hU,Dop_bv,colV_apply]
  have h := DFunLike.congr_fun eq ψ
  change V.adjoint (Dop z (V ψ)) = Dop (Uᴴ*ᵥz) ψ at h
  rw [← h,ContinuousLinearMap.adjoint_inner_right]; rfl

end
end PurePacking
end

section
open PurePacking GaussianLearningKL GaussianLearningKL.Fock BosonicLearn BosonicResources
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory
open scoped Matrix
namespace PurePacking
noncomputable section
abbrev G (n : ℕ) := Fin n ⊕ Fin n
def phaseEquiv (n : ℕ) : (Fin n × Fin 2) ≃ G n where
  toFun := quadrature
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp [quadrature]
  right_inv := by intro i; cases i <;> simp [quadrature]

def realify {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (G n) (G n) ℝ :=
  Matrix.fromBlocks (U.map Complex.re) (-(U.map Complex.im)) (U.map Complex.im) (U.map Complex.re)

def flat {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (i : G n) : ℝ := ξ ((phaseEquiv n).symm i)

lemma var_eq {n : ℕ} (S : Matrix (G n) (G n) ℝ) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm (fun a b => 2*S (quadrature a) (quadrature b)) ξ =
      2 * (flat ξ ⬝ᵥ (S *ᵥ flat ξ)) := by
  unfold varianceForm dotProduct Matrix.mulVec
  simp only [dotProduct, Finset.mul_sum]
  rw [← (phaseEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (phaseEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flat, Equiv.symm_apply_apply]
  change ξ i * (2 * S (quadrature i) (quadrature j)) * ξ j = 2 * (ξ i * (S (quadrature i) (quadrature j) * ξ j))
  ring

def transform {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n × Fin 2 → ℝ) (j : Fin n × Fin 2) : ℝ :=
  ((realify U)ᵀ *ᵥ flat ξ) (quadrature j)

lemma transform_flat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n × Fin 2 → ℝ) :
    flat (transform U ξ) = (realify U)ᵀ *ᵥ flat ξ := by
  funext i; change (_ : G n → ℝ) ((phaseEquiv n) ((phaseEquiv n).symm i)) = _; rw [Equiv.apply_symm_apply]

lemma transform_z {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n × Fin 2 → ℝ) :
    zetaOf (transform U ξ) = Uᴴ *ᵥ zetaOf ξ := by
  funext j
  have h0 : transform U ξ (j,0) = ∑ k, ((U k j).re*ξ (k,0)+(U k j).im*ξ (k,1)) := by
    simp [transform,Matrix.mulVec,dotProduct,realify,quadrature,flat,phaseEquiv,Finset.sum_add_distrib]
  have h1 : transform U ξ (j,1) = ∑ k, (-(U k j).im*ξ (k,0)+(U k j).re*ξ (k,1)) := by
    simp [transform,Matrix.mulVec,dotProduct,realify,quadrature,flat,phaseEquiv,Finset.sum_add_distrib]
  simp only [zetaOf, h0, h1, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_mul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_div_assoc]; congr 1
  have h := Complex.re_add_im (U i j)
  conv_rhs => rw [← h]
  simp only [star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]

lemma rotate_gaussian {n : ℕ} (ρ : State (Occupation (Fin n))) (ψ : Ket n) (hu : ‖ψ‖=1)
    (hp : ρ.coefficients=rankOne ψ) (S : Matrix (G n) (G n) ℝ)
    (hG : IsGaussianState ρ 0 S) (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) :
    let v := rotKet U hU ψ
    IsGaussianState (⟨rankOne v, rank_density v (by dsimp only [v]; rw [LinearIsometry.norm_map]; exact hu)⟩ :
      State (Occupation (Fin n))) 0 (realify U * S * (realify U)ᵀ) := by
  let v := rotKet U hU ψ
  let ρ' : State (Occupation (Fin n)) := ⟨rankOne v, rank_density v (by simpa [v] using hu)⟩
  let H := realify U
  let S' := H*S*Hᵀ
  change GaussianAt ρ'.coefficients 0 (fun i j => 2 * S' (quadrature i) (quadrature j))
  have hsym : Sᵀ = S := (gaussian_overlap ρ ρ 0 0 S S hG hG).1.1
  have hs' : S'ᵀ=S' := by simp only [S',Matrix.transpose_mul,Matrix.transpose_transpose,hsym,Matrix.mul_assoc]
  refine gaussianAt_of_characteristic ρ' _ _ ?_ (fun ξ => ?_)
  · ext i j; exact congrArg (2*·) (congrFun (congrFun hs' (quadrature i)) (quadrature j))
  · change oscillatorCharacteristic (rankOne v) ξ = _
    rw [ket_char,show v = rotKet U hU ψ from rfl,rot_weyl,← transform_z,← ket_char,← hp]
    rw [hG.2]
    have hv : varianceForm (fun i j => 2 * S (quadrature i) (quadrature j)) (transform U ξ) =
        varianceForm (fun i j => 2 * S' (quadrature i) (quadrature j)) ξ := by
      rw [var_eq,var_eq,transform_flat]
      unfold S' H
      simp only [← Matrix.mulVec_mulVec]
      rw [dotProduct_comm ((realify U)ᵀ *ᵥ flat ξ), Matrix.dotProduct_transpose_mulVec]
    change Complex.exp (((-varianceForm (fun i j => 2*S (quadrature i) (quadrature j)) (transform U ξ)/4:ℝ):ℂ)+
      Complex.I * (meanForm 0 (transform U ξ):ℂ)) = _
    simp only [hv,meanForm,Pi.zero_apply,Finset.sum_const_zero,Complex.ofReal_zero,mul_zero,add_zero]
end
end PurePacking
end

section
open Matrix


open scoped Matrix ComplexOrder

namespace PassiveWigner
noncomputable section

def cx {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) : Matrix (Fin n) (Fin s) ℂ :=
  U.map Complex.ofRealHom

lemma cx_mul {n s k : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (V : Matrix (Fin s) (Fin k) ℝ) :
    cx (U * V) = cx U * cx V := by
  ext i j
  simp [cx, Matrix.mul_apply]

lemma cx_transpose {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) :
    cx Uᵀ = (cx U)ᴴ := by
  ext i j
  simp [cx, Matrix.conjTranspose_apply]

lemma cx_one {n : ℕ} : cx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [cx, Matrix.one_apply, h]

lemma cx_frame {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) :
    (cx U)ᴴ * cx U = 1 := by rw [← cx_transpose, ← cx_mul, hU, cx_one]

def projector {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) := U * Uᵀ
def cprojector {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) := cx (projector U)
lemma cprojector_apply {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) :
    cprojector U = cx U * (cx U)ᴴ := by rw [cprojector, projector, cx_mul, cx_transpose]

lemma cprojector_mul {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) :
    cprojector U * cprojector U = cprojector U := by
  rw [cprojector_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (cx U)ᴴ, cx_frame _ hU, Matrix.one_mul]

lemma cprojector_psd {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) :
    (cprojector U).PosSemidef := by
  rw [cprojector_apply]
  exact Matrix.posSemidef_self_mul_conjTranspose _

end
end PassiveWigner
end

section
open scoped Matrix
namespace GaussianLearningKL

private theorem one_add_sum_le_prod {d : Type} [Fintype d] (a : d → ℝ) (ha : ∀ i, 0 ≤ a i)
    (s : Finset d) : 1+∑ i ∈ s, a i ≤ ∏ i ∈ s, (1+a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hsum : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j _ => ha j
    calc 1+(a i+∑ j ∈ s, a j) ≤ (1+a i)*(1+∑ j ∈ s, a j) := by nlinarith [mul_nonneg (ha i) hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [ha i])

/-- The trace is the first nonconstant elementary symmetric term. -/
theorem one_add_trace_le_det {d : Type} [Fintype d] [DecidableEq d] (B : Matrix d d ℝ)
    (hB : B.PosSemidef) : 1+B.trace ≤ (1+B).det := by
  let F := Unitary.conjStarAlgAut ℝ _ hB.1.eigenvectorUnitary
  let e := hB.1.eigenvalues
  have he : B = F (Matrix.diagonal e) := by simpa [F,e] using hB.1.spectral_theorem
  have htr : B.trace = ∑ i, e i := by
    rw [he]
    simp only [F,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
      Matrix.one_mul,Matrix.trace_diagonal]
  have hd : (1+B).det = ∏ i, (1+e i) := by
    rw [he, ← map_one F, ← map_add]
    have hdiag : (1 : Matrix d d ℝ)+Matrix.diagonal e = Matrix.diagonal (fun i => 1+e i) := by
      rw [← Matrix.diagonal_one,← Matrix.diagonal_add]
    rw [hdiag]
    simp only [F,Unitary.conjStarAlgAut_apply,Matrix.det_mul]
    rw [mul_right_comm,← Matrix.det_mul,← Unitary.coe_star,Unitary.coe_mul_star_self,Matrix.det_one,one_mul,
      Matrix.det_diagonal]
  rw [htr,hd]
  exact one_add_sum_le_prod e hB.eigenvalues_nonneg Finset.univ

end GaussianLearningKL
end

section
open PurePacking GaussianLearningKL PassiveWigner Matrix
open QAlgorithms.RealRegisters (Hilbert)
open scoped Matrix ENNReal ComplexOrder
namespace PurePacking
noncomputable section
def phaseGate {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + (Complex.I-1) • cprojector U
def squeezed {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) : Matrix (G n) (G n) ℝ :=
  Matrix.fromBlocks (a • (1-P)+b • P) 0 0 (b • (1-P)+a • P)

lemma phase_unitary {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ*U=1) :
    (phaseGate U)ᴴ * phaseGate U = 1 := by
  let P := cprojector U
  have hp : Pᴴ=P := (cprojector_psd U).1
  change (1+(Complex.I-1) • P)ᴴ * (1+(Complex.I-1) • P) = _
  simp only [conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_sub,star_one,hp,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, show P*P=P from cprojector_mul U hU]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]

lemma gate_real {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) :
    realify (phaseGate U) = Matrix.fromBlocks (1-projector U) (-(projector U)) (projector U) (1-projector U) := by
  have hre : (phaseGate U).map Complex.re = 1-projector U := by
    ext i j; by_cases h:i=j <;> simp [phaseGate,cprojector,cx,h,Complex.mul_re]; ring
  have him : (phaseGate U).map Complex.im = projector U := by
    ext i j; by_cases h:i=j <;> simp [phaseGate,cprojector,cx,h,Complex.mul_im]
  rw [realify,hre,him]

lemma gate_cov {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ*U=1) (a b : ℝ) :
    realify (phaseGate U) * baseCov n a b * (realify (phaseGate U))ᵀ = squeezed (projector U) a b := by
  let P := projector U
  have hp : P*P=P := by change U*Uᵀ*(U*Uᵀ)=_; rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ U,hU,Matrix.one_mul]; rfl
  have ht : Pᵀ=P := by simp [P,projector,Matrix.transpose_mul]
  have hdd : (1-P)*(1-P)=1-P := by rw [sub_mul,one_mul,mul_sub,mul_one,hp]; abel
  have hd : (1-P)*P=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hd' : P*(1-P)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  rw [gate_real]
  change Matrix.fromBlocks (1-P) (-P) P (1-P) * _ * (Matrix.fromBlocks (1-P) (-P) P (1-P))ᵀ = _
  simp [baseCov,squeezed, Matrix.fromBlocks_multiply,Matrix.fromBlocks_transpose,ht,
    hdd,hd,hd',hp,show projector U=P from rfl,add_comm]

private lemma block_psd {d : Type} [Fintype d] (A B : Matrix d d ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hB.isHermitian, ?_⟩
  intro x
  simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
    add_nonneg (hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)) (hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

lemma squeezed_cap {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ*U=1)
    (a b : ℝ) (ha : a≤2) (hb : b≤2) : ((2:ℝ) • 1 - squeezed (projector U) a b).PosSemidef := by
  let P := projector U
  have hpos : P.PosSemidef := by simpa only [P,projector,Matrix.conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose U
  have hcp : (1-P).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (1-P)
    have ht : Pᵀ=P := by simp [P,projector,Matrix.transpose_mul]
    have hp : P*P=P := by change U*Uᵀ*(U*Uᵀ)=_; rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ U,hU,Matrix.one_mul]; rfl
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial,ht,sub_mul,mul_sub,hp] using h
  have eq : (2:ℝ) • (1 : Matrix (G n) (G n) ℝ) - squeezed P a b = Matrix.fromBlocks
      ((2-a) • (1-P)+(2-b) • P) 0 0 ((2-b) • (1-P)+(2-a) • P) := by
    ext i j; cases i <;> cases j <;> simp [squeezed,Matrix.smul_apply,Matrix.one_apply] <;> split_ifs <;> ring
  rw [eq]
  exact block_psd _ _ ((hcp.smul (sub_nonneg.mpr ha)).add (hpos.smul (sub_nonneg.mpr hb)))
    ((hcp.smul (sub_nonneg.mpr hb)).add (hpos.smul (sub_nonneg.mpr ha)))

lemma squeezed_trace {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    (squeezed P a b).trace = n*(a+b) := by
  have e : (squeezed P a b).trace = (a • (1-P)+b • P).trace + (b • (1-P)+a • P).trace := by
    simp [squeezed,Matrix.trace,Fintype.sum_sum_type]
  rw [e]
  simp only [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring
end
end PurePacking
end

section
open Matrix BosonicLearn
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix ComplexOrder

namespace PassiveWigner
noncomputable section

lemma gramCrossTrace {n s : ℕ} (U V : Matrix (Fin n) (Fin s) ℝ) :
    ((projector U) * (projector V)).trace = ((Uᵀ * V) * (Uᵀ * V)ᵀ).trace := by
  unfold projector
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have e := Matrix.trace_mul_comm U (Uᵀ * (V * Vᵀ))
  rw [Matrix.mul_assoc, e]
  simp only [Matrix.mul_assoc]

end
end PassiveWigner
end

section
open PurePacking PassiveWigner Matrix GaussianLearningKL
open scoped Matrix
namespace PurePacking
noncomputable section
private lemma sum_cov_blocks {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    squeezed P a b + squeezed Q a b = Matrix.fromBlocks
      ((2*a) • 1 - (a-b) • (P+Q)) 0 0 ((2*b) • 1 + (a-b) • (P+Q)) := by
  unfold squeezed; rw [Matrix.fromBlocks_add]
  simp only [zero_add]
  congr 1 <;> module

private lemma blocks_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : 4*a*b=1) (hP : P*P=P) (hQ : Q*Q=Q) :
    ((2*a) • 1 - (a-b) • (P+Q)) * ((2*b) • 1 + (a-b) • (P+Q)) =
      1 + (a-b)^2 • ((P-Q)*(P-Q)) := by
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_mul, Matrix.mul_sub, hP,hQ]
  conv_rhs => rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), ← hab]
  module

lemma squeezed_det_bound {n s : ℕ} (U V : Matrix (Fin n) (Fin s) ℝ)
    (hU : Uᵀ*U=1) (hV : Vᵀ*V=1) (L : ℝ) (hL : 0<L) :
    1+((L-L⁻¹)/2)^2*(2*((s:ℝ) - (((Uᵀ*V)*(Uᵀ*V)ᵀ).trace))) ≤
      (squeezed (projector U) (L/2) (L⁻¹/2) + squeezed (projector V) (L/2) (L⁻¹/2)).det := by
  let P := projector U
  let Q := projector V
  have idem {V : Matrix (Fin n) (Fin s) ℝ} (hv : Vᵀ*V=1) : projector V * projector V = projector V := by
    unfold projector; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hv,Matrix.one_mul]
  have hP : P*P=P := idem hU
  have hQ : Q*Q=Q := idem hV
  have ht {V : Matrix (Fin n) (Fin s) ℝ} (hv : Vᵀ*V=1) : (projector V).trace = s := by
    rw [projector,Matrix.trace_mul_comm,hv,Matrix.trace_one,Fintype.card_fin]
  have hsym : (P-Q)ᴴ = P-Q := by simp [P,Q,projector,Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hps : ((P-Q)*(P-Q)).PosSemidef := by simpa only [hsym] using Matrix.posSemidef_self_mul_conjTranspose (P-Q)
  have htr : ((P-Q)*(P-Q)).trace = 2*((s:ℝ)-(((Uᵀ*V)*(Uᵀ*V)ᵀ).trace)) := by
    rw [sub_mul,mul_sub,mul_sub,hP,hQ,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
      show P.trace=s from ht hU,show Q.trace=s from ht hV, Matrix.trace_mul_comm Q P,
      gramCrossTrace U V]; ring
  let h := (L-L⁻¹)/2
  have hi := one_add_trace_le_det (h^2 • ((P-Q)*(P-Q))) (hps.smul (sq_nonneg h))
  rw [Matrix.trace_smul,smul_eq_mul,htr] at hi
  change _ ≤ (squeezed P _ _ + squeezed Q _ _).det
  rw [sum_cov_blocks,Matrix.det_fromBlocks_zero₂₁, ← Matrix.det_mul,
    blocks_mul _ _ _ _ (by field_simp; norm_num) hP hQ, show L/2 - L⁻¹/2 = h by dsimp [h]; ring]
  exact hi
end
end PurePacking
end

section
open Matrix BosonicResources BosonicLearn Filter MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize IsDensity IsTraceClass NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal Matrix Topology
set_option maxHeartbeats 350000
namespace PurePacking.Distance
noncomputable section


/-! ### `ℓ²` basics -/

open Classical in
/-- The basis vector `e_i` of `ℓ²(I)`. -/
private def bv {I : Type} (i : I) : Hilbert I := lp.single 2 i (1 : ℂ)

private lemma bv_apply_self {I : Type} (i : I) : (bv i : Hilbert I) i = 1 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp

private lemma bv_apply_ne {I : Type} {i j : I} (h : j ≠ i) : (bv i : Hilbert I) j = 0 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp [h]

private lemma inner_bv_left {I : Type} (i : I) (x : Hilbert I) : inner ℂ (bv i) x = x i := by
  classical
  unfold bv
  rw [lp.inner_single_left]
  simp

private lemma inner_bv_right {I : Type} (i : I) (x : Hilbert I) :
    inner ℂ x (bv i) = star (x i) := by
  classical
  unfold bv
  rw [lp.inner_single_right]
  simp

private lemma norm_bv {I : Type} (i : I) : ‖(bv i : Hilbert I)‖ = 1 := by
  classical
  unfold bv
  rw [lp.norm_single (by norm_num)]
  simp

private lemma hasSum_bv {I : Type} (x : Hilbert I) : HasSum (fun i => x i • (bv i : Hilbert I)) x := by
  classical
  have h := lp.hasSum_single (p := 2) (E := fun _ : I => ℂ) (by norm_num) x
  refine h.congr_fun fun i => ?_
  unfold bv
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- Coordinates of the image of a vector under a bounded operator. -/
private lemma clm_apply_hasSum {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I) :
    HasSum (fun w => y w * (A (bv w)) u) ((A y) u) := by
  have h := ((innerSL ℂ (bv u)).comp A).hasSum (hasSum_bv y)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_bv_left, map_smul,
    smul_eq_mul] at h
  exact h

/-- A bounded operator on `ℓ²` is determined by its matrix. -/
private lemma clm_ext {I : Type} {A B : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ v u, (A (bv v)) u = (B (bv v)) u) : A = B := by
  ext y u
  refine (clm_apply_hasSum A y u).unique ?_
  refine (clm_apply_hasSum B y u).congr_fun fun w => ?_
  rw [h]


/-- The matrix of a bounded operator. -/
private def matOf {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Matrix I I ℂ :=
  fun u v => (A (bv v)) u

/-- `A = ∑ₖ |lₖ⟩⟨rₖ|` strongly, with `∑ₖ ‖lₖ‖‖rₖ‖ < ∞`. -/
private def IsNuc {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I) : Prop :=
  Summable (fun k => ‖l k‖ * ‖r k‖) ∧ ∀ x, HasSum (fun k => inner ℂ (r k) x • l k) (A x)

/-- The operator `∑ₖ |lₖ⟩⟨rₖ|`. -/
private def nucOp {I : Type} (l r : ℕ → Hilbert I) : Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, (innerSL ℂ (r k)).smulRight (l k)

private lemma nucOp_isNuc {I : Type} (l r : ℕ → Hilbert I)
    (h : Summable (fun k => ‖l k‖ * ‖r k‖)) : IsNuc (nucOp l r) l r := by
  refine ⟨h, fun x => ?_⟩
  have hs : Summable (fun k => (innerSL ℂ (r k)).smulRight (l k)) := by
    refine Summable.of_norm ?_
    refine h.congr fun k => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  have h2 := (ContinuousLinearMap.apply ℂ (Hilbert I) x).hasSum hs.hasSum
  simpa [nucOp] using h2

private lemma isNuc_entry {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) (u v : I) : HasSum (fun k => l k u * star (r k v)) (matOf A u v) := by
  have h2 := (innerSL ℂ (bv u)).hasSum (h.2 (bv v))
  simp only [innerSL_apply_apply, inner_bv_left, inner_bv_right, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  refine h2.congr_fun fun k => ?_
  ring

/-- The nuclear expansion of the matrix of a nuclear operator. -/
private def expOf {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : NuclearExpansion (matOf A) :=
  ⟨l, r, h.1, fun i j => (isNuc_entry h i j).tsum_eq.symm⟩

/-- A nuclear expansion of the matrix of an operator is a nuclear decomposition of the operator. -/
private lemma isNuc_of_exp {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (e : NuclearExpansion (matOf A)) : IsNuc A e.left e.right := by
  have h := nucOp_isNuc e.left e.right e.summable
  have hA : nucOp e.left e.right = A := by
    refine clm_ext fun v u => ?_
    have h1 := (isNuc_entry h u v).tsum_eq
    rw [← e.coefficients u v] at h1
    exact h1.symm
  rwa [hA] at h

private noncomputable def crossOp {I : Type} (p q : Hilbert I) (c : ℝ) : Hilbert I →L[ℂ] Hilbert I :=
  (c:ℂ) • ((innerSL ℂ p).smulRight q + (innerSL ℂ q).smulRight p)
private theorem offdiag_apply {I : Type} (p q v : Hilbert I) (c : ℝ) :
    crossOp p q c v = (c:ℂ) • (inner ℂ p v • q + inner ℂ q v • p) := rfl
private theorem cross_entry {I : Type} (p q : Hilbert I) (c : ℝ) (i j : I) :
    matOf (crossOp p q c) i j = (c:ℂ) * (p i * star (q j) + q i * star (p j)) := by
  rw [matOf,offdiag_apply,inner_bv_right,inner_bv_right]
  change (c:ℂ) * (star (p j)*q i + star (q j)*p i) = _
  ring

private theorem pair_squares {I : Type} (p q u : Hilbert I) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : inner ℂ p q = 0) : ‖inner ℂ p u‖ ^ 2 + ‖inner ℂ q u‖ ^ 2 ≤ ‖u‖^2 := by
  have hqp : inner ℂ q p = 0 := by rw [← inner_conj_symm, hpq]; simp
  let f : Fin 2 → Hilbert I := ![p,q]
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]; intro i j;fin_cases i <;> fin_cases j <;>
      simp [f,hp,hq,hpq,hqp,inner_self_eq_norm_sq_to_K]
  simpa [f,Fin.sum_univ_two,← inner_conj_symm u] using (hf.sum_inner_products_le (s:=Finset.univ) u)

private theorem offdiag_bound {I : Type} (p q l r : Hilbert I) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : inner ℂ p q = 0) :
    ‖inner ℂ r q * inner ℂ p l + inner ℂ r p * inner ℂ q l‖ ≤ ‖l‖*‖r‖ := by
  have hl := pair_squares p q l hp hq hpq
  have hr := pair_squares p q r hp hq hpq
  calc _ ≤ ‖inner ℂ p l‖*‖inner ℂ r q‖ + ‖inner ℂ q l‖*‖inner ℂ r p‖ := by
          simpa [norm_mul,mul_comm] using norm_add_le (inner ℂ r q * inner ℂ p l) (inner ℂ r p * inner ℂ q l)
       _ ≤ Real.sqrt (‖inner ℂ p l‖^2+‖inner ℂ q l‖^2) * Real.sqrt (‖inner ℂ q r‖^2+‖inner ℂ p r‖^2) := by
          rw [norm_inner_symm r q,norm_inner_symm r p]
          have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 2))
            ![‖inner ℂ p l‖,‖inner ℂ q l‖] ![‖inner ℂ q r‖,‖inner ℂ p r‖]
          simpa [Fin.sum_univ_two] using h
       _ ≤ ‖l‖*‖r‖ := by
          rw [← Real.sqrt_sq (norm_nonneg l),← Real.sqrt_sq (norm_nonneg r)]
          apply mul_le_mul (Real.sqrt_le_sqrt hl) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          apply Real.sqrt_le_sqrt
          linarith

private theorem cross_lower {I : Type} (p q : Hilbert I) (c : ℝ) (hc : 0 ≤ c)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : inner ℂ p q = 0) :
    ENNReal.ofReal (2*c) ≤ traceSize (matOf (crossOp p q c)) := by
  apply le_iInf; intro e
  have he := isNuc_of_exp _ e
  have hqp : inner ℂ q p = 0 := by rw [← inner_conj_symm,hpq];simp
  have h1 := (innerSL ℂ p).hasSum (he.2 q)
  have h2 := (innerSL ℂ q).hasSum (he.2 p)
  let f (i : ℕ) := inner ℂ (e.right i) q * inner ℂ p (e.left i) + inner ℂ (e.right i) p * inner ℂ q (e.left i)
  have hf : HasSum f ((2*c:ℝ):ℂ) := by
    simpa [f,innerSL_apply_apply,inner_smul_right,offdiag_apply,hpq,hqp,inner_self_eq_norm_sq_to_K,hp,hq,two_mul] using h1.add h2
  have hb (i) := offdiag_bound p q (e.left i) (e.right i) hp hq hpq
  have hs : Summable (fun i => ‖f i‖) := e.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  apply ENNReal.ofReal_le_ofReal
  calc 2*c = ‖((2*c:ℝ):ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
       _ = ‖∑' i, f i‖ := congrArg norm hf.tsum_eq.symm
       _ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm hs
       _ ≤ _ := hs.tsum_le_tsum hb e.summable

private theorem cross_upper {I : Type} (p q : Hilbert I) (c : ℝ) (hc : 0 ≤ c)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    traceSize (matOf (crossOp p q c)) ≤ ENNReal.ofReal (2*c) := by
  classical
  let l (i : ℕ) : Hilbert I := if i = 0 then (c:ℂ) • p else if i = 1 then (c:ℂ) • q else 0
  let r (i : ℕ) : Hilbert I := if i = 0 then q else if i = 1 then p else 0
  have zero (i : ℕ) (hi : i ∉ ({0,1} : Finset ℕ)) : l i = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi; simp [l,hi.1,hi.2]
  have ht : HasSum (fun i => ‖l i‖*‖r i‖) (2*c) := by
    have h : HasSum (fun i => ‖l i‖*‖r i‖) (∑ i ∈ ({0,1}:Finset ℕ), ‖l i‖*‖r i‖) := hasSum_sum_of_ne_finset_zero (s := {0,1}) (fun i hi => by rw [zero i hi,norm_zero,zero_mul] : ∀ i ∉ _, ‖l i‖*‖r i‖=0)
    have cp : ‖(c:ℂ) • p‖ = c := by rw [norm_smul,hp,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    have cq : ‖(c:ℂ) • q‖ = c := by rw [norm_smul,hq,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    simpa only [Finset.sum_insert (by decide : (0:ℕ) ∉ ({1}:Finset ℕ)),Finset.sum_singleton,l,r,if_true,if_pos rfl,if_neg (by decide : (1:ℕ) ≠ 0),cp,cq,hp,hq,mul_one,two_mul] using h
  let e : NuclearExpansion (matOf (crossOp p q c)) := {
    left := l, right := r, summable := ht.summable, coefficients := by
      intro i j
      rw [tsum_eq_sum (s:={0,1}) (fun k hk => by rw [zero k hk];simp)]
      simp [l,r,cross_entry]
      change _ = ((c:ℂ)*p i)*star (q j) + ((c:ℂ)*q i)*star (p j)
      simp only [Complex.star_def]; ring }
  exact (iInf_le (fun e : NuclearExpansion (matOf (crossOp p q c)) => ENNReal.ofReal (∑' k, ‖e.left k‖*‖e.right k‖)) e).trans_eq (congrArg ENNReal.ofReal ht.tsum_eq)
private def dmat {I : Type} (u : Hilbert I) : Matrix I I ℂ := fun i j => u i * star (u j)

private theorem nuclear_zero {I : Type} : traceSize (0 : Matrix I I ℂ) = 0 := by
  let e : NuclearExpansion (0 : Matrix I I ℂ) := ⟨fun _ => 0,fun _ => 0,by simp,fun _ _ => by simp⟩
  refine le_antisymm ((iInf_le _ e).trans ?_) bot_le
  simp [e]

private theorem aligned_dist {I : Type} (u v : Hilbert I) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) (huv : inner ℂ u v = (t:ℂ)) :
    traceDist (dmat u) (dmat v) = ENNReal.ofReal (Real.sqrt (1-t^2)) := by
  let a := ‖u+v‖
  let b := ‖u-v‖
  have ha : a^2 = 2+2*t := by rw [show a = _ from rfl,norm_add_sq (𝕜:=ℂ),hu,hv,huv]; simp; ring
  have hb : b^2 = 2-2*t := by rw [show b = _ from rfl,norm_sub_sq (𝕜:=ℂ),hu,hv,huv]; simp; ring
  have ha0 : 0 < a := by have := norm_nonneg (u+v); change 0 ≤ a at this; nlinarith
  by_cases hb0 : b = 0
  · have eqv : u = v := sub_eq_zero.mp (norm_eq_zero.mp hb0)
    have ht1 : t = 1 := by rw [hb0] at hb; linarith
    rw [eqv,ht1]; simp [traceDist,nuclear_zero]
  have hbpos : 0 < b := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)
  let p := ((a⁻¹:ℝ):ℂ) • (u+v)
  let q := ((b⁻¹:ℝ):ℂ) • (u-v)
  have hp : ‖p‖ = 1 := by change ‖((a⁻¹:ℝ):ℂ) • (u+v)‖=1; rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha0)];exact inv_mul_cancel₀ ha0.ne'
  have hq : ‖q‖ = 1 := by change ‖((b⁻¹:ℝ):ℂ) • (u-v)‖=1; rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hbpos)];exact inv_mul_cancel₀ hb0
  have hvu : inner ℂ v u = (t:ℂ) := by rw [← inner_conj_symm,huv];simp
  have hpq : inner ℂ p q = 0 := by
    simp [p,q,inner_self_eq_norm_sq_to_K,hu,hv,huv,hvu,hb0]; ring
  let c := a*b/2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hid : dmat u - dmat v = matOf (crossOp p q c) := by
    ext i j
    rw [cross_entry]; change u i * star (u j) - v i * star (v j) = _
    have pp (i : I) : p i = ((a⁻¹:ℝ):ℂ) * (u i+v i) := rfl
    have qq (i : I) : q i = ((b⁻¹:ℝ):ℂ) * (u i-v i) := rfl
    simp only [pp,qq,c,star_mul',star_add,star_sub,Complex.star_def,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
    simp only [map_inv₀,Complex.conj_ofReal]
    field_simp [Complex.ofReal_ne_zero.mpr ha0.ne',Complex.ofReal_ne_zero.mpr hb0]; ring
  have hs : Real.sqrt (1-t^2) = c := by
    rw [← Real.sqrt_sq hc]
    congr 1; symm
    calc c^2 = (a^2*b^2)/4 := by dsimp [c]; ring
         _ = 1-t^2 := by rw [ha,hb];ring
  rw [traceDist,hid,le_antisymm (cross_upper p q c hc hp hq) (cross_lower p q c hc hp hq hpq),hs]
  rw [← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_div_of_pos zero_lt_two]
  congr 1; ring

private theorem distance_of_pure {I : Type} (u v : Hilbert I) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    traceDist (dmat u) (dmat v) = ENNReal.ofReal (Real.sqrt (1-‖inner ℂ u v‖^2)) := by
  let w := inner ℂ u v
  let a := Complex.exp ((w.arg:ℂ)*Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  let v' := a⁻¹ • v
  have hv' : ‖v'‖ = 1 := by simp only [v',norm_smul,norm_inv,ha,hv,inv_one,mul_one]
  have hi : inner ℂ u v' = (‖w‖:ℂ) := by
    rw [show v' = _ from rfl,inner_smul_right];change a⁻¹*w=_
    conv_lhs => rw [show w = (‖w‖:ℂ) * a from (Complex.norm_mul_exp_arg_mul_I w).symm]
    field_simp
  have heq : dmat v' = dmat v := by
    have hphase : a⁻¹ * star (a⁻¹) = 1 := by rw [Complex.star_def,Complex.mul_conj',norm_inv,ha]; norm_num
    ext i j
    change (a⁻¹*v i)*star (a⁻¹*v j) = v i*star (v j)
    rw [star_mul',show a⁻¹*v i*(star (a⁻¹)*star (v j)) =
       (a⁻¹*star (a⁻¹))*(v i*star (v j)) by ring,hphase,one_mul]
  rw [← heq];exact aligned_dist u v' hu hv' ‖w‖ (norm_nonneg _) hi


open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne)
open scoped InnerProductSpace
private lemma pure_overlap_sum {I : Type} (u v : Hilbert I) :
    (∑' i, ∑' j, rankOne u i j * rankOne v j i).re = ‖⟪v,u⟫_ℂ‖^2 := by
  have he : ∀ i j, rankOne u i j * rankOne v j i =
      (u i * star (v i)) * (v j * star (u j)) := by
    intro i j
    simp only [rankOne]
    ring
  simp_rw [he, tsum_mul_left]
  rw [tsum_mul_right]
  have hi (x y : Hilbert I) : (∑' i, x i * star (y i)) = ⟪y,x⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    rfl
  rw [hi, hi, ← inner_conj_symm u v, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]


theorem gaussian_pure_dist {n : ℕ} (ρ σ : State (Occupation (Fin n)))
    (S T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hρ : IsPure ρ) (hσ : IsPure σ) (hg : IsGaussianState ρ 0 S) (hg' : IsGaussianState σ 0 T) :
    traceDist ρ.coefficients σ.coefficients =
      ENNReal.ofReal (Real.sqrt (1 - 1/Real.sqrt (S+T).det)) := by
  obtain ⟨u,hu,hru⟩ := hρ
  obtain ⟨v,hv,hsv⟩ := hσ
  have h := congrArg Complex.re (gaussian_overlap ρ σ 0 0 S T hg hg').2.2.2.2
  rw [hru,hsv,pure_overlap_sum] at h
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, Real.exp_zero, mul_one, Complex.ofReal_re] at h
  rw [hru,hsv]
  change traceDist (dmat u) (dmat v) = _
  rw [distance_of_pure u v hu hv, norm_inner_symm u v, h]
end
end PurePacking.Distance
end

section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix
namespace GaussianLearningKL

private def quad {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x)

private theorem quad_sum {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    quad A x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The expected quadratic form of a centered Gaussian is the trace of the product with
its covariance, and the quadratic form is integrable. -/
theorem quadratic_moment {d : Type} [Fintype d] [DecidableEq d] (A S : Matrix d d ℝ)
    (hS : S.PosSemidef) :
    Integrable (quad A) (multivariateGaussian 0 S) ∧
    ∫ x, quad A x ∂(multivariateGaussian 0 S) = (A * S).trace := by
  let P := multivariateGaussian 0 S
  have hL (i : d) : MemLp (fun x : EuclideanSpace ℝ d => x i) 2 P :=
    by
      change MemLp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := d) i) ∘ id) 2 P
      exact ContinuousLinearMap.comp_memLp' _ IsGaussian.memLp_two_id
  have h0 (i : d) : ∫ x : EuclideanSpace ℝ d, x i ∂P = 0 := by
    have h := (EuclideanSpace.proj i).integral_comp_id_comm (μ := P) IsGaussian.integrable_id
    simpa [P] using h
  have hcov (i j : d) : ∫ x : EuclideanSpace ℝ d, x i * x j ∂P = S j i := by
    have h := covariance_eval_multivariateGaussian (μ := 0) hS i j
    rw [covariance_eq_sub (hL i) (hL j), h0, h0, zero_mul, sub_zero] at h
    exact h.trans (by simpa using hS.isHermitian.apply j i)
  have hprod (i j : d) : Integrable (fun x : EuclideanSpace ℝ d => A i j * (x i * x j)) P :=
    ((hL i).integrable_mul (hL j)).const_mul _
  have he : quad A = fun x => ∑ i, ∑ j, A i j * (x i * x j) := funext (quad_sum A)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j)), ?_⟩
  change (∫ x : EuclideanSpace ℝ d, ∑ i, ∑ j, A i j * (x i * x j) ∂P) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hprod _ j), integral_const_mul, hcov]
  rfl

end GaussianLearningKL
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize IsDensity NuclearExpansion)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory Filter
open scoped ENNReal Topology

open BosonicLearn



namespace PurePacking.AntiNormal
noncomputable section

/-! ### Products of series over multi-indices -/

/-- `PP α`: a product over the finite type `α` of absolutely convergent series over `ℕ` is an
absolutely convergent series over the multi-indices `α → ℕ`, with sum the product of the sums. -/
private def PP (α : Type) [Fintype α] : Prop :=
  ∀ (f : α → ℕ → ℂ) (s : α → ℂ),
      (∀ i, Summable fun k => ‖f i k‖) → (∀ i, HasSum (f i) (s i)) →
      Summable (fun w : α → ℕ => ‖∏ i, f i (w i)‖) ∧
      HasSum (fun w : α → ℕ => ∏ i, f i (w i)) (∏ i, s i)

private lemma PP_equiv (α β : Type) [Fintype α] [Fintype β] (e : α ≃ β) (ih : PP α) : PP β := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (e i)) (fun i => s (e i)) (fun i => hn (e i))
    (fun i => hs (e i))
  let E : (β → ℕ) ≃ (α → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  have hE : ∀ w : β → ℕ, ∏ i, f (e i) (E w i) = ∏ j, f j (w j) := by
    intro w
    exact Equiv.prod_comp e (fun j => f j (w j))
  have hsE : ∏ i, s (e i) = ∏ j, s j := Equiv.prod_comp e s
  refine ⟨?_, ?_⟩
  · have := (Equiv.summable_iff E).mpr h1
    have hfun : ((fun w : α → ℕ => ‖∏ i, f (e i) (w i)‖) ∘ E) =
        fun w : β → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      show ‖∏ i, f (e i) (E w i)‖ = _
      rw [hE]
    rw [hfun] at this
    exact this
  · have := (Equiv.hasSum_iff E).mpr h2
    have hfun : ((fun w : α → ℕ => ∏ i, f (e i) (w i)) ∘ E) =
        fun w : β → ℕ => ∏ j, f j (w j) := by
      funext w
      show ∏ i, f (e i) (E w i) = _
      rw [hE]
    rw [hfun, hsE] at this
    exact this

private lemma PP_empty : PP PEmpty := by
  intro f s _ _
  have h := hasSum_unique (fun w : PEmpty → ℕ => ∏ i, f i (w i))
  have hn := hasSum_unique (fun w : PEmpty → ℕ => ‖∏ i, f i (w i)‖)
  refine ⟨hn.summable, ?_⟩
  convert h using 1
  simp

private lemma PP_option (α : Type) [Fintype α] (ih : PP α) : PP (Option α) := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (some i)) (fun i => s (some i)) (fun i => hn (some i))
    (fun i => hs (some i))
  let E : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd (β := fun _ => ℕ)
  have hmulN : Summable fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖ :=
    Summable.mul_norm (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hn none) h1
  have hmulS : Summable fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i) :=
    hmulN.of_norm
  have hmul : HasSum (fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i))
      (s none * ∏ i, s (some i)) :=
    HasSum.mul (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hs none) h2 hmulS
  have hEw : ∀ w : Option α → ℕ, E w = (w none, fun i => w (some i)) := fun w => rfl
  refine ⟨?_, ?_⟩
  · have h3 := (Equiv.summable_iff E).mpr hmulN
    have hfun : ((fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖) ∘ E) =
        fun w : Option α → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun] at h3
    exact h3
  · have h3 := (Equiv.hasSum_iff E).mpr hmul
    have hfun : ((fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i)) ∘ E) =
        fun w : Option α → ℕ => ∏ j, f j (w j) := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun, ← Fintype.prod_option s] at h3
    exact h3

private lemma hasSum_pi_prod (I : Type) [Fintype I] : PP I := by
  refine Fintype.induction_empty_option (P := fun (α : Type) [Fintype α] => PP α) ?_ ?_ ?_ I
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact PP_equiv α β e ih
  · exact PP_empty
  · intro α _ ih
    exact PP_option α ih

/-! ### The coherent vector as an element of `ℓ²` -/

private lemma fac_norm_sq (E : ℝ) (w : ℂ) (k : ℕ) :
    ‖((E : ℝ) : ℂ) * w ^ k / ((Real.sqrt 2 : ℂ) ^ k * (Real.sqrt (Nat.factorial k) : ℂ))‖ ^ 2 =
      E ^ 2 * ((‖w‖ ^ 2 / 2) ^ k / (Nat.factorial k : ℝ)) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk : (Real.sqrt (Nat.factorial k)) ^ 2 = (Nat.factorial k : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul, h2, hk, div_pow]
  have hf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  field_simp

private lemma coherent_sq_summable {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) :
    Summable fun m : Occupation (Fin n) => ‖coherentVector β m‖ ^ 2 := by
  let fac : Fin n → ℕ → ℂ := fun j k =>
    ((Real.exp (-(β (Sum.inl j) ^ 2 + β (Sum.inr j) ^ 2) / 4) : ℝ) : ℂ) *
      ((β (Sum.inl j) : ℂ) + Complex.I * (β (Sum.inr j) : ℂ)) ^ k /
        ((Real.sqrt 2 : ℂ) ^ k * (Real.sqrt (Nat.factorial k) : ℂ))
  have hn : ∀ j, Summable fun k => ‖(((‖fac j k‖ ^ 2 : ℝ)) : ℂ)‖ := by
    intro j
    have h := (Real.summable_pow_div_factorial
      (‖(β (Sum.inl j) : ℂ) + Complex.I * (β (Sum.inr j) : ℂ)‖ ^ 2 / 2)).mul_left
        ((Real.exp (-(β (Sum.inl j) ^ 2 + β (Sum.inr j) ^ 2) / 4)) ^ 2)
    refine h.congr fun k => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (fac_norm_sq _ _ k).symm
  have key := (hasSum_pi_prod (Fin n) (fun j k => (((‖fac j k‖ ^ 2 : ℝ)) : ℂ))
    (fun j => ∑' k, (((‖fac j k‖ ^ 2 : ℝ)) : ℂ)) hn (fun j => (hn j).of_norm.hasSum)).1
  refine key.congr fun m => ?_
  rw [norm_prod]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
  rw [Finset.prod_pow, ← norm_prod]
  rfl

private lemma coherent_memℓp {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) :
    Memℓp (coherentVector β) 2 := by
  refine memℓp_gen ?_
  have h := coherent_sq_summable β
  simpa using h

/-- The conjugate coherent vector `u ↦ conj c(β)_u` as an element of `ℓ²`. -/
private def dv {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) : Hilbert (Occupation (Fin n)) :=
  ⟨fun u => star (coherentVector β u), (coherent_memℓp β).star_mem⟩

private lemma dv_apply {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) (u : Occupation (Fin n)) :
    dv β u = star (coherentVector β u) := rfl

private lemma coherent_measurable {n : ℕ} (u : Occupation (Fin n)) :
    Measurable fun β : Fin n ⊕ Fin n → ℝ => coherentVector β u := by
  unfold coherentVector
  fun_prop

/-- The transform `S z (β) = ∑_u c(β)_u z_u = ⟪conj c(β), z⟫`. -/
private def S {n : ℕ} (z : Hilbert (Occupation (Fin n))) (β : Fin n ⊕ Fin n → ℝ) : ℂ :=
  inner ℂ (dv β) z

private lemma S_hasSum {n : ℕ} (z : Hilbert (Occupation (Fin n))) (β : Fin n ⊕ Fin n → ℝ) :
    HasSum (fun u => coherentVector β u * z u) (S z β) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (dv β) z
  unfold S
  simpa [dv_apply, mul_comm] using h

private lemma S_measurable {n : ℕ} (z : Hilbert (Occupation (Fin n))) : Measurable (S z) := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Occupation (Fin n))))
    (f := fun F β => ∑ u ∈ F, coherentVector β u * z u) (fun F => ?_) ?_
  · exact Finset.measurable_sum _ fun u _ => (coherent_measurable u).mul_const _
  · rw [tendsto_pi_nhds]
    intro β
    exact S_hasSum z β

/-! ### Resolution of the identity and the Bessel inequality -/

/-- Resolution of the identity by coherent states (`coherent_weyl_integral` at `t = 0`). -/
private lemma cwi_zero {n : ℕ} (u v : Occupation (Fin n)) :
    Integrable (fun β : Fin n ⊕ Fin n → ℝ => coherentVector β v * star (coherentVector β u)) ∧
    ∫ β : Fin n ⊕ Fin n → ℝ, coherentVector β v * star (coherentVector β u) =
      if v = u then (((2 * Real.pi) ^ n : ℝ) : ℂ) else 0 := by
  obtain ⟨h1, h2⟩ := coherent_weyl_integral (0 : Fin n ⊕ Fin n → ℝ) u v
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, ite_self] at h1 h2
  have hW : oscillatorWeylKernel (fun _ : Fin n × Fin 2 => (0 : ℝ)) v u =
      if v = u then 1 else 0 := by
    unfold oscillatorWeylKernel
    simp only [Complex.ofReal_zero, neg_zero, mul_zero, add_zero, zero_div]
    simp_rw [(displacementMatrix_unitary 0 _ _).2.1]
    by_cases h : v = u
    · subst h
      simp
    · rw [if_neg h]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  refine ⟨h1, ?_⟩
  rw [h2, hW]
  split_ifs <;> simp

private lemma lp_sum_sq_le {I : Type} (l : Hilbert I) (G : Finset I) :
    ∑ u ∈ G, ‖l u‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) l G
  simpa using h

/-- Finite Bessel identity. -/
private lemma bessel_fin {n : ℕ} (F : Finset (Occupation (Fin n))) (z : Occupation (Fin n) → ℂ) :
    Integrable (fun β : Fin n ⊕ Fin n → ℝ => ‖∑ v ∈ F, coherentVector β v * z v‖ ^ 2) ∧
    ∫ β : Fin n ⊕ Fin n → ℝ, ‖∑ v ∈ F, coherentVector β v * z v‖ ^ 2 =
      (2 * Real.pi) ^ n * ∑ v ∈ F, ‖z v‖ ^ 2 := by
  have hexp : ∀ β : Fin n ⊕ Fin n → ℝ, ((‖∑ v ∈ F, coherentVector β v * z v‖ ^ 2 : ℝ) : ℂ) =
      ∑ v ∈ F, ∑ u ∈ F,
        (z v * star (z u)) * (coherentVector β v * star (coherentVector β u)) := by
    intro β
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, ← starRingEnd_apply, ← starRingEnd_apply]
    ring
  have hint : Integrable (fun β : Fin n ⊕ Fin n → ℝ => ∑ v ∈ F, ∑ u ∈ F,
      (z v * star (z u)) * (coherentVector β v * star (coherentVector β u))) :=
    integrable_finsetSum _ fun v _ => integrable_finsetSum _ fun u _ =>
      (cwi_zero u v).1.const_mul _
  have hintC : Integrable (fun β : Fin n ⊕ Fin n → ℝ =>
      ((‖∑ v ∈ F, coherentVector β v * z v‖ ^ 2 : ℝ) : ℂ)) := by
    simp_rw [hexp]
    exact hint
  have hintR : Integrable (fun β : Fin n ⊕ Fin n → ℝ =>
      ‖∑ v ∈ F, coherentVector β v * z v‖ ^ 2) := by
    exact hintC.re.congr (ae_of_all _ fun β => Complex.ofReal_re _)
  refine ⟨hintR, ?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ fun u _ =>
    (cwi_zero u v).1.const_mul _)]
  have h1 : ∀ v ∈ F, ∫ β : Fin n ⊕ Fin n → ℝ, ∑ u ∈ F,
      (z v * star (z u)) * (coherentVector β v * star (coherentVector β u)) =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) * ((‖z v‖ ^ 2 : ℝ) : ℂ) := by
    intro v hv
    rw [integral_finsetSum _ (fun u _ => (cwi_zero u v).1.const_mul _)]
    simp_rw [integral_const_mul, (cwi_zero _ v).2, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, if_pos hv, Complex.ofReal_pow ‖z v‖ 2, ← Complex.mul_conj',
      ← starRingEnd_apply]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  push_cast
  rfl

private lemma S_sq_lintegral_le {n : ℕ} (z : Hilbert (Occupation (Fin n))) :
    ∫⁻ β : Fin n ⊕ Fin n → ℝ, ‖S z β‖ₑ ^ 2 ≤ ENNReal.ofReal ((2 * Real.pi) ^ n * ‖z‖ ^ 2) := by
  have hlim : ∀ β : Fin n ⊕ Fin n → ℝ, ‖S z β‖ₑ ^ 2 =
      liminf (fun F : Finset (Occupation (Fin n)) =>
        ‖∑ u ∈ F, coherentVector β u * z u‖ₑ ^ 2) atTop := by
    intro β
    have h : Tendsto (fun F : Finset (Occupation (Fin n)) =>
        ‖∑ u ∈ F, coherentVector β u * z u‖ₑ ^ 2) atTop (𝓝 (‖S z β‖ₑ ^ 2)) :=
      (((ENNReal.continuous_pow 2).comp continuous_enorm).tendsto _).comp (S_hasSum z β)
    exact h.liminf_eq.symm
  simp_rw [hlim]
  refine (lintegral_liminf_le (fun F => ?_)).trans ?_
  · exact (Finset.measurable_sum _ fun u _ => (coherent_measurable u).mul_const _).enorm.pow_const 2
  · refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun F => ?_))
    have hb := bessel_fin F (fun u => z u)
    have heq : ∫⁻ β : Fin n ⊕ Fin n → ℝ, ‖∑ u ∈ F, coherentVector β u * z u‖ₑ ^ 2 =
        ENNReal.ofReal (∫ β : Fin n ⊕ Fin n → ℝ, ‖∑ u ∈ F, coherentVector β u * z u‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hb.1 (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr fun β => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq, hb.2]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (lp_sum_sq_le z F) (by positivity))

private lemma S_sq_integrable {n : ℕ} (z : Hilbert (Occupation (Fin n))) :
    Integrable (fun β : Fin n ⊕ Fin n → ℝ => ‖S z β‖ ^ 2) ∧
    ∫ β : Fin n ⊕ Fin n → ℝ, ‖S z β‖ ^ 2 ≤ (2 * Real.pi) ^ n * ‖z‖ ^ 2 := by
  have hle := S_sq_lintegral_le z
  have hmeas : Measurable (fun β : Fin n ⊕ Fin n → ℝ => ‖S z β‖ ^ 2) :=
    (S_measurable z).norm.pow_const 2
  have heq : ∫⁻ β : Fin n ⊕ Fin n → ℝ, ENNReal.ofReal (‖S z β‖ ^ 2) =
      ∫⁻ β : Fin n ⊕ Fin n → ℝ, ‖S z β‖ₑ ^ 2 := by
    refine lintegral_congr fun β => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hnn : 0 ≤ᵐ[volume] (fun β : Fin n ⊕ Fin n → ℝ => ‖S z β‖ ^ 2) :=
    ae_of_all _ fun _ => sq_nonneg _
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, heq]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable, heq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

private lemma S_add {n : ℕ} (z w : Hilbert (Occupation (Fin n))) (β : Fin n ⊕ Fin n → ℝ) :
    S (z + w) β = S z β + S w β := inner_add_right _ _ _

private lemma S_smul {n : ℕ} (a : ℂ) (z : Hilbert (Occupation (Fin n))) (β : Fin n ⊕ Fin n → ℝ) :
    S (a • z) β = a * S z β := inner_smul_right _ _ _

private lemma S_single {n : ℕ} (v : Occupation (Fin n)) (β : Fin n ⊕ Fin n → ℝ) :
    S (lp.single 2 v (1 : ℂ)) β = coherentVector β v := by
  unfold S
  rw [lp.inner_single_right]
  simp [dv_apply]

/-! ### Gaussian weights -/

/-- The weight `e^{-r² |β|²/2}`. -/
private def wt {n : ℕ} (r : ℝ) (β : Fin n ⊕ Fin n → ℝ) : ℝ :=
  Real.exp (-(r ^ 2 * ((∑ a, β a ^ 2) / 2)))

private lemma wt_pos {n : ℕ} (r : ℝ) (β : Fin n ⊕ Fin n → ℝ) : 0 < wt r β := Real.exp_pos _

private lemma wt_le_one {n : ℕ} (r : ℝ) (β : Fin n ⊕ Fin n → ℝ) : wt r β ≤ 1 := by
  unfold wt
  rw [Real.exp_le_one_iff]
  have : 0 ≤ ∑ a, β a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  nlinarith [sq_nonneg r]

private lemma wt_zero {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) : wt 0 β = 1 := by simp [wt]

private lemma wt_measurable {n : ℕ} (r : ℝ) :
    Measurable (fun β : Fin n ⊕ Fin n → ℝ => wt r β) := by
  unfold wt
  fun_prop

private lemma wtC_measurable {n : ℕ} (r : ℝ) :
    Measurable (fun β : Fin n ⊕ Fin n → ℝ => ((wt r β : ℝ) : ℂ)) :=
  Complex.measurable_ofReal.comp (wt_measurable r)

private lemma wtC_norm_le {n : ℕ} (r : ℝ) (β : Fin n ⊕ Fin n → ℝ) :
    ‖((wt r β : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (wt_pos r β).le]
  exact wt_le_one r β

private lemma wS_memLp {n : ℕ} (r : ℝ) (z : Hilbert (Occupation (Fin n))) :
    MemLp (fun β : Fin n ⊕ Fin n → ℝ => ((wt r β : ℝ) : ℂ) * S z β) 2 volume := by
  have hm : Measurable (fun β : Fin n ⊕ Fin n → ℝ => ((wt r β : ℝ) : ℂ) * S z β) :=
    (wtC_measurable r).mul (S_measurable z)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  refine Integrable.mono' (S_sq_integrable z).1 (hm.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun β => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
  have h1 := wtC_norm_le r β
  have h0 := norm_nonneg ((wt r β : ℝ) : ℂ)
  have h2 := norm_nonneg (S z β)
  calc (‖((wt r β : ℝ) : ℂ)‖ * ‖S z β‖) ^ 2 ≤ (1 * ‖S z β‖) ^ 2 := by gcongr
    _ = ‖S z β‖ ^ 2 := by ring

/-- `z ↦ w_r(β) S z(β)` as a linear map into `L²(ℝ²ⁿ)`. -/
private def SLlin {n : ℕ} (r : ℝ) :
    Hilbert (Occupation (Fin n)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Fin n ⊕ Fin n → ℝ)) where
  toFun z := (wS_memLp r z).toLp _
  map_add' z w := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun β => ?_)
    simp [S_add, mul_add]
  map_smul' a z := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun β => ?_)
    simp [S_smul]
    ring

private lemma inner_SLlin {n : ℕ} (s t : ℝ) (w z : Hilbert (Occupation (Fin n))) :
    inner ℂ (SLlin s w) (SLlin t z) =
      ∫ β : Fin n ⊕ Fin n → ℝ,
        star (((wt s β : ℝ) : ℂ) * S w β) * (((wt t β : ℝ) : ℂ) * S z β) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (wS_memLp s w), MemLp.coeFn_toLp (wS_memLp t z)]
    with β h1 h2
  have e1 : (SLlin s w : (Fin n ⊕ Fin n → ℝ) → ℂ) β = ((wt s β : ℝ) : ℂ) * S w β := h1
  have e2 : (SLlin t z : (Fin n ⊕ Fin n → ℝ) → ℂ) β = ((wt t β : ℝ) : ℂ) * S z β := h2
  rw [e1, e2]
  simp [mul_comm]

private lemma SLlin_norm_le {n : ℕ} (r : ℝ) (z : Hilbert (Occupation (Fin n))) :
    ‖SLlin r z‖ ≤ Real.sqrt ((2 * Real.pi) ^ n) * ‖z‖ := by
  have h1 : ‖SLlin r z‖ ^ 2 = ∫ β : Fin n ⊕ Fin n → ℝ, ‖((wt r β : ℝ) : ℂ) * S z β‖ ^ 2 := by
    have h := norm_sq_eq_re_inner (𝕜 := ℂ) (SLlin r z)
    rw [h, inner_SLlin]
    have h2 : ∀ β : Fin n ⊕ Fin n → ℝ,
        star (((wt r β : ℝ) : ℂ) * S z β) * (((wt r β : ℝ) : ℂ) * S z β) =
        ((‖((wt r β : ℝ) : ℂ) * S z β‖ ^ 2 : ℝ) : ℂ) := by
      intro β
      rw [← starRingEnd_apply, Complex.conj_mul']
      push_cast
      rfl
    simp_rw [h2]
    rw [integral_complex_ofReal]
    exact Complex.ofReal_re _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h1, mul_pow, Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (S_sq_integrable z).2
  refine integral_mono_of_nonneg (ae_of_all _ fun β => sq_nonneg _) (S_sq_integrable z).1
    (ae_of_all _ fun β => ?_)
  show ‖((wt r β : ℝ) : ℂ) * S z β‖ ^ 2 ≤ ‖S z β‖ ^ 2
  rw [norm_mul]
  have h1 := wtC_norm_le r β
  have h0 := norm_nonneg ((wt r β : ℝ) : ℂ)
  have h2 := norm_nonneg (S z β)
  calc (‖((wt r β : ℝ) : ℂ)‖ * ‖S z β‖) ^ 2 ≤ (1 * ‖S z β‖) ^ 2 := by gcongr
    _ = ‖S z β‖ ^ 2 := by ring

private def SL {n : ℕ} (r : ℝ) :
    Hilbert (Occupation (Fin n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Fin n ⊕ Fin n → ℝ)) :=
  (SLlin r).mkContinuous (Real.sqrt ((2 * Real.pi) ^ n)) (fun z => SLlin_norm_le r z)

/-- The operator `(2π)^{-n} S† M_w S`. -/
private def Fop {n : ℕ} (r : ℝ) :
    Hilbert (Occupation (Fin n)) →L[ℂ] Hilbert (Occupation (Fin n)) :=
  ((((2 * Real.pi) ^ (-(n : ℝ)) : ℝ)) : ℂ) • ((ContinuousLinearMap.adjoint (SL 0)).comp (SL r))

private lemma inner_Fop {n : ℕ} (r : ℝ) (w z : Hilbert (Occupation (Fin n))) :
    inner ℂ w (Fop r z) = ((((2 * Real.pi) ^ (-(n : ℝ)) : ℝ)) : ℂ) *
      ∫ β : Fin n ⊕ Fin n → ℝ, ((wt r β : ℝ) : ℂ) * (S z β * star (S w β)) := by
  unfold Fop
  rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  congr 1
  show inner ℂ (SLlin 0 w) (SLlin r z) = _
  rw [inner_SLlin]
  refine integral_congr_ae (ae_of_all _ fun β => ?_)
  simp only [wt_zero, Complex.ofReal_one, one_mul]
  ring


/-! ### Matrix entries of the weighted operator -/

private lemma coherent_smul {n : ℕ} (R : ℝ) (β : Fin n ⊕ Fin n → ℝ) (m : Occupation (Fin n)) :
    coherentVector (R • β) m =
      ((Real.exp (-((R ^ 2 - 1) * (∑ a, β a ^ 2)) / 4) : ℝ) : ℂ) * ((R : ℂ) ^ (∑ j, m j)) *
        coherentVector β m := by
  unfold coherentVector
  have hE : Real.exp (-((R ^ 2 - 1) * (∑ a, β a ^ 2)) / 4) =
      ∏ j : Fin n, Real.exp (-((R ^ 2 - 1) * (β (Sum.inl j) ^ 2 + β (Sum.inr j) ^ 2)) / 4) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum, neg_div, Finset.sum_div,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hE, Complex.ofReal_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : Real.exp (-((R * β (Sum.inl j)) ^ 2 + (R * β (Sum.inr j)) ^ 2) / 4) =
      Real.exp (-((R ^ 2 - 1) * (β (Sum.inl j) ^ 2 + β (Sum.inr j) ^ 2)) / 4) *
        Real.exp (-(β (Sum.inl j) ^ 2 + β (Sum.inr j) ^ 2) / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : (((R * β (Sum.inl j) : ℝ) : ℂ) + Complex.I * ((R * β (Sum.inr j) : ℝ) : ℂ)) =
      (R : ℂ) * ((β (Sum.inl j) : ℂ) + Complex.I * (β (Sum.inr j) : ℂ)) := by
    push_cast
    ring
  rw [h1, h2, mul_pow]
  push_cast
  ring

private lemma wt_entry {n : ℕ} (r : ℝ) (u v : Occupation (Fin n)) :
    ∫ β : Fin n ⊕ Fin n → ℝ,
        ((wt r β : ℝ) : ℂ) * (coherentVector β v * star (coherentVector β u)) =
      if v = u then (((2 * Real.pi) ^ n * ((1 + r ^ 2) ^ ((∑ j, u j) + n))⁻¹ : ℝ) : ℂ) else 0 := by
  set R : ℝ := Real.sqrt (1 + r ^ 2) with hR
  have hR2 : R ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  have hpt : ∀ β : Fin n ⊕ Fin n → ℝ,
      ((wt r β : ℝ) : ℂ) * (coherentVector β v * star (coherentVector β u)) =
      ((R : ℂ) ^ ((∑ j, v j) + ∑ j, u j))⁻¹ *
        (coherentVector (R • β) v * star (coherentVector (R • β) u)) := by
    intro β
    have hw : ((wt r β : ℝ) : ℂ) =
        ((Real.exp (-((R ^ 2 - 1) * (∑ a, β a ^ 2)) / 4) : ℝ) : ℂ) *
          ((Real.exp (-((R ^ 2 - 1) * (∑ a, β a ^ 2)) / 4) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, hR2]
      unfold wt
      congr 2
      ring
    rw [coherent_smul, coherent_smul, hw]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, map_pow]
    rw [pow_add]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (fun β : Fin n ⊕ Fin n → ℝ => coherentVector β v * star (coherentVector β u)) R,
    (cwi_zero u v).2]
  by_cases h : v = u
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hfr : Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) = n + n := by
      simp
    rw [hfr, abs_of_pos (by positivity), Complex.real_smul]
    have hC : ((1 : ℂ) + (r : ℂ) ^ 2) = (R : ℂ) ^ 2 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hR2
      simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one] at this
      exact this.symm
    push_cast
    rw [hC, ← pow_mul, ← two_mul, ← two_mul, ← mul_assoc, ← mul_inv, ← pow_add, ← mul_add,
      mul_comm]
  · rw [if_neg h, if_neg h]
    simp

/-- The diagonal entries `(1 + r²)^{-(|u| + n)}`. -/
private def dd {n : ℕ} (r : ℝ) (u : Occupation (Fin n)) : ℝ :=
  ((1 + r ^ 2) ^ ((∑ j, u j) + n))⁻¹

private lemma Fop_entry {n : ℕ} (r : ℝ) (u v : Occupation (Fin n)) :
    inner ℂ (lp.single 2 u (1 : ℂ) : Hilbert (Occupation (Fin n))) (Fop r (lp.single 2 v (1 : ℂ))) =
      if v = u then ((dd r u : ℝ) : ℂ) else 0 := by
  rw [inner_Fop]
  simp_rw [S_single]
  rw [wt_entry]
  by_cases h : v = u
  · rw [if_pos h, if_pos h, ← Complex.ofReal_mul]
    congr 1
    unfold dd
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_cancel_left₀ (by positivity)]
  · rw [if_neg h, if_neg h, mul_zero]

/-- A bounded operator on `ℓ²` acts through its matrix. -/
private lemma clm_apply_hasSum {I : Type} [DecidableEq I] (F : Hilbert I →L[ℂ] Hilbert I)
    (z : Hilbert I) (i : I) :
    HasSum (fun j => inner ℂ (lp.single 2 i (1 : ℂ) : Hilbert I) (F (lp.single 2 j (1 : ℂ))) * z j)
      (F z i) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (ContinuousLinearMap.adjoint F (lp.single 2 i (1 : ℂ))) z
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left] at h
  have e : ∀ j, inner ℂ (lp.single 2 i (1 : ℂ) : Hilbert I) (F (lp.single 2 j (1 : ℂ))) * z j =
      inner ℂ ((ContinuousLinearMap.adjoint F (lp.single 2 i (1 : ℂ)) : Hilbert I) j) (z j) := by
    intro j
    rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_single_right]
    simp [mul_comm]
  have e2 : inner ℂ (1 : ℂ) (F z i) = F z i := by simp
  rw [e2] at h
  simp_rw [e]
  exact h

/-! ### Nuclear expansions -/

private lemma nuc_hasSum {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) (i j : I) :
    HasSum (fun k => e.left k i * star (e.right k j)) (X i j) := by
  have hsum : Summable (fun k => e.left k i * star (e.right k j)) := by
    refine Summable.of_norm_bounded e.summable fun k => ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _)
      (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _) (norm_nonneg _)
  rw [e.coefficients i j]
  exact hsum.hasSum

/-- Nuclear expansion of the transposed array. -/
private def nucT {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    NuclearExpansion (fun i j => X j i : Matrix I I ℂ) where
  left k := star (e.right k)
  right k := star (e.left k)
  summable := by
    simpa [norm_star, mul_comm] using e.summable
  coefficients i j := by
    rw [e.coefficients j i]
    refine tsum_congr fun k => ?_
    simp [lp.star_apply, mul_comm]

/-- The quadratic form of a nuclear array on a vector of `ℓ²` is the limit of its finite
sections. -/
private lemma nuclear_form_tendsto {I : Type} [DecidableEq I] {X : Matrix I I ℂ}
    (e : NuclearExpansion X) (x : Hilbert I) :
    Tendsto (fun s : Finset I => ∑ i ∈ s, ∑ j ∈ s, star (x i) * X i j * x j) atTop
      (𝓝 (∑' k, inner ℂ x (e.left k) * inner ℂ (e.right k) x)) := by
  let xs : Finset I → Hilbert I := fun s => ∑ i ∈ s, lp.single 2 i (x i)
  have hxs : Tendsto xs atTop (𝓝 x) := lp.hasSum_single (by norm_num) x
  have hin1 : ∀ (s : Finset I) (y : Hilbert I),
      inner ℂ (xs s) y = ∑ i ∈ s, star (x i) * y i := by
    intro s y
    simp only [xs]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lp.inner_single_left]
    simp [mul_comm]
  have hin2 : ∀ (s : Finset I) (y : Hilbert I),
      inner ℂ y (xs s) = ∑ i ∈ s, star (y i) * x i := by
    intro s y
    rw [← inner_conj_symm, hin1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have key : ∀ s : Finset I, ∑ i ∈ s, ∑ j ∈ s, star (x i) * X i j * x j =
      ∑' k, inner ℂ (xs s) (e.left k) * inner ℂ (e.right k) (xs s) := by
    intro s
    have h1 : ∀ i j, HasSum (fun k => star (x i) * (e.left k i * star (e.right k j)) * x j)
        (star (x i) * X i j * x j) :=
      fun i j => ((nuc_hasSum e i j).mul_left _).mul_right _
    have h2 : HasSum
        (fun k => ∑ i ∈ s, ∑ j ∈ s, star (x i) * (e.left k i * star (e.right k j)) * x j)
        (∑ i ∈ s, ∑ j ∈ s, star (x i) * X i j * x j) :=
      hasSum_sum fun i _ => hasSum_sum fun j _ => h1 i j
    rw [← h2.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [hin1, hin2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [key]
  have hbd : ∀ᶠ s in atTop, ‖xs s‖ ≤ ‖x‖ + 1 :=
    (hxs.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))).mono fun s hs => hs.le
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k => (‖x‖ + 1) ^ 2 * (‖e.left k‖ * ‖e.right k‖)) (e.summable.mul_left _)
    (fun k => ?_) ?_
  · exact (hxs.inner tendsto_const_nhds).mul (tendsto_const_nhds.inner hxs)
  · filter_upwards [hbd] with s hs k
    rw [norm_mul]
    calc ‖inner ℂ (xs s) (e.left k)‖ * ‖inner ℂ (e.right k) (xs s)‖
        ≤ (‖xs s‖ * ‖e.left k‖) * (‖e.right k‖ * ‖xs s‖) :=
          mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _)
            (by positivity)
      _ ≤ ((‖x‖ + 1) * ‖e.left k‖) * (‖e.right k‖ * (‖x‖ + 1)) := by gcongr
      _ = (‖x‖ + 1) ^ 2 * (‖e.left k‖ * ‖e.right k‖) := by ring

/-! ### The Husimi function through the nuclear expansion -/

private lemma husimi_expansion {n : ℕ} {ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ}
    (e : NuclearExpansion ρ) (β : Fin n ⊕ Fin n → ℝ) :
    Summable (fun k => S ((nucT e).left k) β * star (S ((nucT e).right k) β)) ∧
    ∑' u, ∑' v, star (coherentVector β u) * ρ u v * coherentVector β v =
      ∑' k, S ((nucT e).left k) β * star (S ((nucT e).right k) β) := by
  let F : Hilbert (Occupation (Fin n)) →L[ℂ] Hilbert (Occupation (Fin n)) :=
    (innerSL ℂ (dv β)).smulRight (dv β)
  have hFz : ∀ z, F z = S z β • dv β := fun z => rfl
  have hF : ∀ (z : Hilbert (Occupation (Fin n))) (u : Occupation (Fin n)),
      HasSum (fun v => (star (coherentVector β u) * coherentVector β v) * z v) (F z u) := by
    intro z u
    have h := (S_hasSum z β).mul_left (star (coherentVector β u))
    have e1 : F z u = star (coherentVector β u) * S z β := by
      rw [hFz]
      simp [dv_apply, mul_comm]
    rw [e1]
    simpa [mul_assoc] using h
  obtain ⟨_, _, h3, h4⟩ := effect_trace_pairing
    (fun u v => star (coherentVector β u) * coherentVector β v) F hF (fun i j => ρ j i) (nucT e)
  have e2 : ∀ k, inner ℂ ((nucT e).right k) (F ((nucT e).left k)) =
      S ((nucT e).left k) β * star (S ((nucT e).right k) β) := by
    intro k
    rw [hFz, inner_smul_right]
    congr 1
    unfold S
    rw [← inner_conj_symm]
    rfl
  simp_rw [e2] at h3 h4
  refine ⟨h3, ?_⟩
  rw [← h4]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  ring

private lemma husimi_form_nonneg {n : ℕ} (ρ : State (Occupation (Fin n)))
    (e : NuclearExpansion ρ.coefficients) (β : Fin n ⊕ Fin n → ℝ) :
    (∑' k, S ((nucT e).left k) β * star (S ((nucT e).right k) β)).im = 0 ∧
    0 ≤ (∑' k, S ((nucT e).left k) β * star (S ((nucT e).right k) β)).re := by
  have h : Tendsto (fun s : Finset (Occupation (Fin n)) =>
      ∑ i ∈ s, ∑ j ∈ s, star (dv β i) * ρ.coefficients j i * dv β j) atTop
      (𝓝 (∑' k, inner ℂ (dv β) ((nucT e).left k) * inner ℂ ((nucT e).right k) (dv β))) :=
    nuclear_form_tendsto (nucT e) (dv β)
  have hform : ∀ s : Finset (Occupation (Fin n)),
      ∑ i ∈ s, ∑ j ∈ s, star (dv β i) * ρ.coefficients j i * dv β j =
      ∑ i ∈ s, ∑ j ∈ s, star (coherentVector β i) * ρ.coefficients i j * coherentVector β j := by
    intro s
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [dv_apply, star_star]
    ring
  have hlim : (∑' k, inner ℂ (dv β) ((nucT e).left k) * inner ℂ ((nucT e).right k) (dv β)) =
      ∑' k, S ((nucT e).left k) β * star (S ((nucT e).right k) β) := by
    refine tsum_congr fun k => ?_
    unfold S
    rw [← inner_conj_symm ((nucT e).right k)]
    rfl
  simp_rw [hform] at h
  rw [hlim] at h
  have hq := fun s => ρ.density.2.1 s (coherentVector β)
  refine ⟨?_, ?_⟩
  · have h1 := (Complex.continuous_im.tendsto _).comp h
    refine tendsto_nhds_unique h1 ?_
    have h0 : (Complex.im ∘ fun s : Finset (Occupation (Fin n)) =>
        ∑ i ∈ s, ∑ j ∈ s, star (coherentVector β i) * ρ.coefficients i j * coherentVector β j) =
        fun _ => 0 := funext fun s => (hq s).1
    rw [h0]
    exact tendsto_const_nhds
  · have h1 := (Complex.continuous_re.tendsto _).comp h
    exact ge_of_tendsto' h1 fun s => (hq s).2

/-! ### Integrability of the terms -/

private lemma S_memLp {n : ℕ} (z : Hilbert (Occupation (Fin n))) :
    MemLp (S z) 2 (volume : Measure (Fin n ⊕ Fin n → ℝ)) :=
  (memLp_two_iff_integrable_sq_norm (S_measurable z).aestronglyMeasurable).mpr
    (S_sq_integrable z).1

private lemma term_measurable {n : ℕ} (r : ℝ) (z w : Hilbert (Occupation (Fin n))) :
    Measurable (fun β : Fin n ⊕ Fin n → ℝ => ((wt r β : ℝ) : ℂ) * (S z β * star (S w β))) :=
  (wtC_measurable r).mul ((S_measurable z).mul (continuous_star.measurable.comp (S_measurable w)))

private lemma term_norm_le {n : ℕ} (r : ℝ) (z w : Hilbert (Occupation (Fin n)))
    (β : Fin n ⊕ Fin n → ℝ) :
    ‖((wt r β : ℝ) : ℂ) * (S z β * star (S w β))‖ ≤ ‖S z β‖ * ‖S w β‖ := by
  rw [norm_mul, norm_mul, norm_star]
  have h1 := wtC_norm_le r β
  have h2 := mul_nonneg (norm_nonneg (S z β)) (norm_nonneg (S w β))
  calc ‖((wt r β : ℝ) : ℂ)‖ * (‖S z β‖ * ‖S w β‖) ≤ 1 * (‖S z β‖ * ‖S w β‖) := by gcongr
    _ = ‖S z β‖ * ‖S w β‖ := one_mul _

private lemma prod_norm_integrable {n : ℕ} (z w : Hilbert (Occupation (Fin n))) :
    Integrable (fun β : Fin n ⊕ Fin n → ℝ => ‖S z β‖ * ‖S w β‖) := by
  refine Integrable.mono' ((S_sq_integrable z).1.add (S_sq_integrable w).1)
    ((S_measurable z).norm.mul (S_measurable w).norm).aestronglyMeasurable
    (ae_of_all _ fun β => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  show _ ≤ ‖S z β‖ ^ 2 + ‖S w β‖ ^ 2
  nlinarith [sq_nonneg (‖S z β‖ - ‖S w β‖), norm_nonneg (S z β), norm_nonneg (S w β)]

private lemma term_integrable {n : ℕ} (r : ℝ) (z w : Hilbert (Occupation (Fin n))) :
    Integrable (fun β : Fin n ⊕ Fin n → ℝ => ((wt r β : ℝ) : ℂ) * (S z β * star (S w β))) :=
  Integrable.mono' (prod_norm_integrable z w) (term_measurable r z w).aestronglyMeasurable
    (ae_of_all _ fun β => term_norm_le r z w β)

private lemma term_norm_integral_le {n : ℕ} (r : ℝ) (z w : Hilbert (Occupation (Fin n))) :
    ∫ β : Fin n ⊕ Fin n → ℝ, ‖((wt r β : ℝ) : ℂ) * (S z β * star (S w β))‖ ≤
      (2 * Real.pi) ^ n * (‖z‖ * ‖w‖) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure (Fin n ⊕ Fin n → ℝ)))
    Real.HolderConjugate.two_two (f := S z) (g := S w)
    (by simpa using S_memLp z) (by simpa using S_memLp w)
  have h0 : ∫ β : Fin n ⊕ Fin n → ℝ, ‖((wt r β : ℝ) : ℂ) * (S z β * star (S w β))‖ ≤
      ∫ β : Fin n ⊕ Fin n → ℝ, ‖S z β‖ * ‖S w β‖ :=
    integral_mono (term_integrable r z w).norm (prod_norm_integrable z w)
      (fun β => term_norm_le r z w β)
  refine h0.trans (h.trans ?_)
  have hz := (S_sq_integrable z).2
  have hw := (S_sq_integrable w).2
  simp only [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hc : (0 : ℝ) ≤ (2 * Real.pi) ^ n := by positivity
  calc √(∫ β : Fin n ⊕ Fin n → ℝ, ‖S z β‖ ^ 2) * √(∫ β : Fin n ⊕ Fin n → ℝ, ‖S w β‖ ^ 2)
      ≤ √((2 * Real.pi) ^ n * ‖z‖ ^ 2) * √((2 * Real.pi) ^ n * ‖w‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hz) (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = (2 * Real.pi) ^ n * (‖z‖ * ‖w‖) := by
        rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]
        have := Real.mul_self_sqrt hc
        calc √((2 * Real.pi) ^ n) * ‖z‖ * (√((2 * Real.pi) ^ n) * ‖w‖)
            = (√((2 * Real.pi) ^ n) * √((2 * Real.pi) ^ n)) * (‖z‖ * ‖w‖) := by ring
          _ = (2 * Real.pi) ^ n * (‖z‖ * ‖w‖) := by rw [this]

/-! ### The weighted Husimi integral -/

private lemma diag_pairing {n : ℕ} {ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ}
    (e : NuclearExpansion ρ) (r : ℝ) :
    Summable (fun u => ((dd r u : ℝ) : ℂ) * ρ u u) ∧
    ∑' u, ((dd r u : ℝ) : ℂ) * ρ u u =
      ∑' k, inner ℂ ((nucT e).right k) (Fop r ((nucT e).left k)) := by
  have hF : ∀ (z : Hilbert (Occupation (Fin n))) (u : Occupation (Fin n)),
      HasSum (fun v => (if v = u then ((dd r u : ℝ) : ℂ) else 0) * z v) (Fop r z u) := by
    intro z u
    have h := clm_apply_hasSum (Fop r) z u
    simp_rw [Fop_entry] at h
    exact h
  obtain ⟨_, h2, _, h4⟩ := effect_trace_pairing
    (fun u v => if v = u then ((dd r u : ℝ) : ℂ) else 0) (Fop r) hF (fun i j => ρ j i) (nucT e)
  have e1 : ∀ u, ∑' v, (if v = u then ((dd r u : ℝ) : ℂ) else 0) * ρ u v =
      ((dd r u : ℝ) : ℂ) * ρ u u := by
    intro u
    rw [tsum_eq_single u]
    · simp
    · intro v hv
      simp [hv]
  simp only [e1] at h2 h4
  exact ⟨h2, h4⟩

/-- `∫ e^{-r²|β|²/2} Q_ρ(β) dβ = ∑_u (1 + r²)^{-(|u|+n)} ρ_uu`. -/
private lemma husimi_weighted {n : ℕ} (ρ : State (Occupation (Fin n))) (r : ℝ) :
    Summable (fun u => dd r u * (ρ.coefficients u u).re) ∧
    ∫ β : Fin n ⊕ Fin n → ℝ, wt r β * husimiQ ρ.coefficients β =
      ∑' u, dd r u * (ρ.coefficients u u).re := by
  obtain ⟨e⟩ := ρ.density.1
  have hpos := fun β : Fin n ⊕ Fin n → ℝ => husimi_form_nonneg ρ e β
  have hsumI : Summable fun k => ∫ β : Fin n ⊕ Fin n → ℝ,
      ‖((wt r β : ℝ) : ℂ) * (S ((nucT e).left k) β * star (S ((nucT e).right k) β))‖ :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => term_norm_integral_le r _ _) ((nucT e).summable.mul_left _)
  have hptw : ∀ β : Fin n ⊕ Fin n → ℝ, ((wt r β * husimiQ ρ.coefficients β : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) *
        ∑' k, ((wt r β : ℝ) : ℂ) * (S ((nucT e).left k) β * star (S ((nucT e).right k) β)) := by
    intro β
    have hre : (((∑' k, S ((nucT e).left k) β * star (S ((nucT e).right k) β)).re : ℝ) : ℂ) =
        ∑' k, S ((nucT e).left k) β * star (S ((nucT e).right k) β) :=
      Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im]; exact (hpos β).1.symm)
    unfold husimiQ
    rw [(husimi_expansion e β).2, Complex.ofReal_mul, Complex.ofReal_mul, hre, tsum_mul_left]
    ring
  obtain ⟨hs, hd⟩ := diag_pairing e r
  have hC : ∫ β : Fin n ⊕ Fin n → ℝ, ((wt r β * husimiQ ρ.coefficients β : ℝ) : ℂ) =
      ∑' u, ((dd r u : ℝ) : ℂ) * ρ.coefficients u u := by
    simp_rw [hptw]
    rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm
      (fun k => term_integrable r _ _) hsumI, ← tsum_mul_left]
    simp_rw [← inner_Fop]
    exact hd.symm
  have hre : ∀ u, (((dd r u : ℝ) : ℂ) * ρ.coefficients u u).re =
      dd r u * (ρ.coefficients u u).re := fun u => Complex.re_ofReal_mul _ _
  refine ⟨?_, ?_⟩
  · have h := (Complex.hasSum_re hs.hasSum).summable
    simp_rw [hre] at h
    exact h
  · rw [integral_complex_ofReal] at hC
    have h := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.re_tsum hs] at h
    simp_rw [hre] at h
    exact h

/-! ### The theorem -/

private lemma dd_bound {n : ℕ} (r : ℝ) (u : Occupation (Fin n)) :
    r ^ 2 * (((∑ j, (u j : ℝ)) + n) / (1 + ((∑ j, (u j : ℝ)) + n) * r ^ 2)) ≤ 1 - dd r u := by
  set M : ℕ := (∑ j, u j) + n
  have hN : (∑ j, (u j : ℝ)) + n = (M : ℝ) := by simp [M]
  rw [hN]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have h1 : 1 + (M : ℝ) * r ^ 2 ≤ (1 + r ^ 2) ^ M := one_add_mul_le_pow (by linarith) M
  have h3 : 0 < 1 + (M : ℝ) * r ^ 2 := by positivity
  have h4 : dd r u ≤ (1 + (M : ℝ) * r ^ 2)⁻¹ := inv_anti₀ h3 h1
  have h5 : r ^ 2 * ((M : ℝ) / (1 + M * r ^ 2)) = 1 - (1 + (M : ℝ) * r ^ 2)⁻¹ := by
    field_simp; ring
  rw [h5]; linarith

/-- Anti-normal second moments control photon energy after subtracting one vacuum quantum for every mode. -/
theorem energy_sub_modes {n : ℕ} (ρ : State (Occupation (Fin n))) (D : ℝ) (hD : 0 ≤ D)
    (hbound : (∫⁻ β : Fin n ⊕ Fin n → ℝ, ENNReal.ofReal ((∑ a, β a ^ 2) / 2 * husimiQ ρ.coefficients β)) ≤ ENNReal.ofReal D) :
    ∃ E : ℝ, HasSum (fun u => (PurePacking.photons u : ℝ)*(ρ.coefficients u u).re) E ∧ E ≤ D-n := by
  set L : ℝ≥0∞ := ∫⁻ β : Fin n ⊕ Fin n → ℝ,
    ENNReal.ofReal ((∑ a, β a ^ 2) / 2 * husimiQ ρ.coefficients β) with hL
  have hρ : ∀ u, 0 ≤ (ρ.coefficients u u).re := by
    intro u
    have h := (ρ.density.2.1 {u} (fun _ => 1)).2
    simpa using h
  have hsum1 : Summable (fun u => (ρ.coefficients u u).re) := ρ.density.2.2.1
  have htr : ∑' u, (ρ.coefficients u u).re = 1 := ρ.density.2.2.2
  obtain ⟨e⟩ := ρ.density.1
  have hQnn : ∀ β : Fin n ⊕ Fin n → ℝ, 0 ≤ husimiQ ρ.coefficients β := by
    intro β
    unfold husimiQ
    rw [(husimi_expansion e β).2]
    exact mul_nonneg (by positivity) (husimi_form_nonneg ρ e β).2
  have hQ1 : ∫ β : Fin n ⊕ Fin n → ℝ, husimiQ ρ.coefficients β = 1 := by
    have h := (husimi_weighted ρ 0).2
    simp only [wt_zero, one_mul] at h
    rw [h]
    have h1 : ∀ u : Occupation (Fin n), dd (0 : ℝ) u = 1 := by
      intro u
      simp [dd]
    simp_rw [h1, one_mul]
    exact htr
  have hQint : Integrable (husimiQ ρ.coefficients) := integrable_of_integral_eq_one hQ1
  -- the bound at a fixed positive parameter
  have key : ∀ r : ℝ, r ≠ 0 → ∀ F : Finset (Occupation (Fin n)),
      ENNReal.ofReal (∑ u ∈ F, ((∑ j, (u j : ℝ)) + n) / (1 + ((∑ j, (u j : ℝ)) + n) * r ^ 2) *
        (ρ.coefficients u u).re) ≤ L := by
    intro r hr F
    obtain ⟨hs, hint⟩ := husimi_weighted ρ r
    have hwQ : Integrable (fun β : Fin n ⊕ Fin n → ℝ => wt r β * husimiQ ρ.coefficients β) := by
      refine Integrable.mono' hQint
        ((wt_measurable r).aestronglyMeasurable.mul hQint.aestronglyMeasurable)
        (ae_of_all _ fun β => ?_)
      rw [norm_mul, Real.norm_of_nonneg (wt_pos r β).le, Real.norm_of_nonneg (hQnn β)]
      exact mul_le_of_le_one_left (hQnn β) (wt_le_one r β)
    have hfun : (fun β : Fin n ⊕ Fin n → ℝ => (1 - wt r β) * husimiQ ρ.coefficients β) =
        fun β => husimiQ ρ.coefficients β - wt r β * husimiQ ρ.coefficients β :=
      funext fun β => by ring
    have hInt1 : Integrable
        (fun β : Fin n ⊕ Fin n → ℝ => (1 - wt r β) * husimiQ ρ.coefficients β) := by
      rw [hfun]
      exact hQint.sub hwQ
    have h1 : ∫ β : Fin n ⊕ Fin n → ℝ, (1 - wt r β) * husimiQ ρ.coefficients β =
        ∑' u, (1 - dd r u) * (ρ.coefficients u u).re := by
      have h0 : ∑' u, (1 - dd r u) * (ρ.coefficients u u).re =
          ∑' u, ((ρ.coefficients u u).re - dd r u * (ρ.coefficients u u).re) :=
        tsum_congr fun u => by ring
      rw [hfun, integral_sub hQint hwQ, hQ1, hint, h0, hsum1.tsum_sub hs, htr]
    have hsum2 : Summable (fun u => (1 - dd r u) * (ρ.coefficients u u).re) := by
      have := hsum1.sub hs
      refine this.congr fun u => by ring
    have hdd1 : ∀ u : Occupation (Fin n), 0 ≤ 1 - dd r u := by
      intro u
      refine le_trans ?_ (dd_bound r u)
      have : 0 ≤ (∑ j, (u j : ℝ)) + n := by positivity
      positivity
    have h2 : ENNReal.ofReal (∫ β : Fin n ⊕ Fin n → ℝ, (1 - wt r β) * husimiQ ρ.coefficients β) =
        ∫⁻ β : Fin n ⊕ Fin n → ℝ, ENNReal.ofReal ((1 - wt r β) * husimiQ ρ.coefficients β) :=
      ofReal_integral_eq_lintegral_ofReal hInt1
        (ae_of_all _ fun β => mul_nonneg (sub_nonneg.mpr (wt_le_one r β)) (hQnn β))
    have h3 : ∫⁻ β : Fin n ⊕ Fin n → ℝ, ENNReal.ofReal ((1 - wt r β) * husimiQ ρ.coefficients β) ≤
        ENNReal.ofReal (r ^ 2) * L := by
      rw [hL, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun β => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg r)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw : 1 - wt r β ≤ r ^ 2 * ((∑ a, β a ^ 2) / 2) := by
        unfold wt
        have := Real.add_one_le_exp (-(r ^ 2 * ((∑ a, β a ^ 2) / 2)))
        linarith
      calc (1 - wt r β) * husimiQ ρ.coefficients β
          ≤ (r ^ 2 * ((∑ a, β a ^ 2) / 2)) * husimiQ ρ.coefficients β :=
            mul_le_mul_of_nonneg_right hw (hQnn β)
        _ = r ^ 2 * ((∑ a, β a ^ 2) / 2 * husimiQ ρ.coefficients β) := by ring
    have h4 : r ^ 2 * ∑ u ∈ F, ((∑ j, (u j : ℝ)) + n) / (1 + ((∑ j, (u j : ℝ)) + n) * r ^ 2) *
        (ρ.coefficients u u).re ≤
        ∫ β : Fin n ⊕ Fin n → ℝ, (1 - wt r β) * husimiQ ρ.coefficients β := by
      rw [h1, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun u _ => ?_)
        (hsum2.sum_le_tsum F fun u _ => mul_nonneg (hdd1 u) (hρ u))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (dd_bound r u) (hρ u)
    have h5 : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (∑ u ∈ F,
        ((∑ j, (u j : ℝ)) + n) / (1 + ((∑ j, (u j : ℝ)) + n) * r ^ 2) * (ρ.coefficients u u).re) ≤
        ENNReal.ofReal (r ^ 2) * L := by
      rw [← ENNReal.ofReal_mul (sq_nonneg r)]
      exact (ENNReal.ofReal_le_ofReal h4).trans (h2.le.trans h3)
    have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
    exact (ENNReal.mul_le_mul_iff_right hr2 ENNReal.ofReal_ne_top).mp h5
  -- the limit `r → 0`
  have hlim : ∀ F : Finset (Occupation (Fin n)),
      ENNReal.ofReal (∑ u ∈ F, ((∑ j, (u j : ℝ)) + n) * (ρ.coefficients u u).re) ≤ L := by
    intro F
    have hcont : Continuous (fun r : ℝ => ∑ u ∈ F,
        ((∑ j, (u j : ℝ)) + n) / (1 + ((∑ j, (u j : ℝ)) + n) * r ^ 2) * (ρ.coefficients u u).re) := by
      refine continuous_finsetSum _ fun u _ => ?_
      have hN : 0 ≤ (∑ j, (u j : ℝ)) + n := by positivity
      refine (continuous_const.div (by fun_prop) fun r => ?_).mul continuous_const
      positivity
    have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (∑ u ∈ F,
        ((∑ j, (u j : ℝ)) + n) / (1 + ((∑ j, (u j : ℝ)) + n) * r ^ 2) * (ρ.coefficients u u).re))
        (𝓝[≠] 0) (𝓝 (ENNReal.ofReal (∑ u ∈ F, ((∑ j, (u j : ℝ)) + n) * (ρ.coefficients u u).re))) := by
      have h := ((ENNReal.continuous_ofReal.comp hcont).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
      simp only [Function.comp_def] at h
      simpa using h
    exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun r hr => key r hr F)

  let f (u : Occupation (Fin n)) := ((∑ j, (u j:ℝ)) + n)*(ρ.coefficients u u).re
  have hf0 u : 0 ≤ f u := mul_nonneg (by positivity) (hρ u)
  have hfb (F : Finset (Occupation (Fin n))) : ∑ u ∈ F, f u ≤ D :=
    (ENNReal.ofReal_le_ofReal_iff hD).mp ((hlim F).trans hbound)
  have hf := summable_of_sum_le hf0 hfb
  have hs := hf.hasSum.sub ((hsum1.hasSum.mul_left (n:ℝ)))
  refine ⟨_, hs.congr_fun (fun u => ?_), ?_⟩
  · simp [f,PurePacking.photons]; ring
  · rw [htr,mul_one]; linarith [hf.tsum_le_of_sum_le hfb]
end
end PurePacking.AntiNormal
end

section
open BosonicLearn BosonicResources MeasureTheory ProbabilityTheory
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open scoped ENNReal Matrix
namespace PurePacking
noncomputable section
/-- Mean photon energy of any centered Gaussian pure vector is bounded by the
trace of its physical covariance, with the zero-point mode count removed. -/
theorem gaussian_energy {n : ℕ} (ρ : State (Occupation (Fin n)))
    (S : Matrix (Fin n⊕Fin n) (Fin n⊕Fin n) ℝ) (hG : IsGaussianState ρ 0 S) :
    ∃ E : ℝ, HasSum (fun u => (photons u : ℝ) * (ρ.coefficients u u).re) E ∧ E ≤ (S.trace-n)/2 := by
  let d := Fin n ⊕ Fin n
  let C := S + (1/2:ℝ) • 1
  let m := multivariateGaussian (0 : EuclideanSpace ℝ d) C
  let q (x : EuclideanSpace ℝ d) : ℝ := (∑ i, (x i)^2)/2
  have hc : C.PosDef := (gaussian_overlap ρ ρ 0 0 S S hG hG).1.add_posSemidef
    (Matrix.PosSemidef.one.smul (by norm_num))
  have hq (x : EuclideanSpace ℝ d) : q x = (x ⬝ᵥ ((1:Matrix d d ℝ)*ᵥx))/2 := by
    simp [q, dotProduct,pow_two]
  have he := GaussianLearningKL.quadratic_moment (1:Matrix d d ℝ) C hc.posSemidef
  change Integrable (fun x : EuclideanSpace ℝ d => x ⬝ᵥ ((1:Matrix d d ℝ)*ᵥ x)) m ∧
    (∫ x : EuclideanSpace ℝ d, x ⬝ᵥ ((1:Matrix d d ℝ)*ᵥ x) ∂m) = ((1:Matrix d d ℝ)*C).trace at he
  have hqi : Integrable q m := by simpa only [funext hq] using he.1.div_const 2
  have hqr : ∫ x, q x ∂m = C.trace/2 := by simp_rw [hq]; rw [integral_div,he.2,Matrix.one_mul]
  have hn (x : EuclideanSpace ℝ d) : 0 ≤ q x := by unfold q; positivity
  have hC : C.trace = S.trace + n := by simp [C,Matrix.trace_add,Matrix.trace_smul]; ring
  have hpos : 0 ≤ C.trace/2 := by rw [← hqr]; exact integral_nonneg hn
  have hQ := husimi_fourier ρ
  have hqQ : Measurable (fun y : d → ℝ => ENNReal.ofReal (((∑ i, y i ^ 2)/2)*husimiQ ρ.coefficients y)) :=
    (Measurable.mul (by fun_prop) hQ.2.2.1).ennreal_ofReal
  have hL : (∫⁻ y : d → ℝ, ENNReal.ofReal (((∑ i, y i^2)/2)*husimiQ ρ.coefficients y)) =
      ENNReal.ofReal (C.trace/2) := by
    rw [← (PiLp.volume_preserving_ofLp d).lintegral_comp hqQ]
    have hH : heterodyneLaw ρ.coefficients = m := eq_207 _ 0 S hG
    rw [← hqr, ofReal_integral_eq_lintegral_ofReal hqi (Filter.Eventually.of_forall hn),← hH]
    rw [heterodyneLaw, lintegral_withDensity_eq_lintegral_mul]
    · refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change ENNReal.ofReal (q x * husimiQ ρ.coefficients _) = ENNReal.ofReal _ * ENNReal.ofReal (q x)
      rw [ENNReal.ofReal_mul (hn x),mul_comm]
    · exact (hQ.2.2.1.comp (WithLp.measurable_ofLp 2 _)).ennreal_ofReal
    · unfold q; fun_prop
  obtain ⟨E,hE,hbound⟩ := AntiNormal.energy_sub_modes ρ (C.trace/2) hpos hL.le
  exact ⟨E,hE,by rw [hC] at hbound; linarith⟩
end
end PurePacking
end

section
open scoped ENNReal
namespace PurePacking
noncomputable section
def scale (n : ℕ) (ε : ℝ) : ℝ := 1 + 120*ε/Real.sqrt n

theorem scale_bounds {n : ℕ} (hn : 100 ≤ n) {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1/1000) :
    1 ≤ scale n ε ∧ scale n ε ≤ 2 ∧
    ((n:ℝ) * (scale n ε / 2 + (scale n ε)⁻¹ / 2) - n)/2 ≤ 3600*ε^2 ∧
    3600*ε^2/(n:ℝ) ≤ ((scale n ε-(scale n ε)⁻¹)/2)^2 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hnr : 0 < (n:ℝ) := by linarith
  have hsn : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 0 < Real.sqrt n := by linarith
  have hs2 := Real.sq_sqrt hnr.le
  let L := scale n ε
  have hL : 1 ≤ L := by unfold L scale; have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 120) hε.le) hs0.le; linarith
  have hL0 : 0 < L := by linarith
  have hid : (L-1) * Real.sqrt n = 120*ε := by dsimp [L,scale]; field_simp; ring
  have hid2 : (L-1)^2*(n:ℝ) = (120*ε)^2 := by rw [← hs2, ← mul_pow, hid]
  refine ⟨hL, ?_, ?_, ?_⟩
  · change L ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hsn)]
  · change ((n:ℝ)*(L/2+L⁻¹/2)-n)/2 ≤ _
    have heq : ((n:ℝ)*(L/2+L⁻¹/2)-n)/2 = (L-1)^2*n/(4*L) := by field_simp; ring
    rw [heq,hid2]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hL)]
  · change _ ≤ ((L-L⁻¹)/2)^2
    have hi : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    have hh : (L-1)^2 ≤ (L-L⁻¹)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hi), sq_nonneg (1-L⁻¹)]
    apply (div_le_iff₀ hnr).mpr
    nlinarith [mul_le_mul_of_nonneg_right hh hnr.le]

lemma numerical_separation {D ε : ℝ} (hε : 0<ε) (hs : ε<1/1000) (hD : 1+400*ε^2≤D) :
    ENNReal.ofReal ε + ENNReal.ofReal ε < ENNReal.ofReal (Real.sqrt (1-1/Real.sqrt D)) := by
  have hε2 : 0<ε^2 := sq_pos_of_pos hε
  have hεs : ε^2 < 1/10000 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 1/1000+ε by linarith)]
  have hs2 : 1+100*ε^2 ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hε2.le (sub_nonneg.mpr hεs.le)]
  have hd0 : 0<Real.sqrt D := by linarith
  have hmul : 1 < (1-4*ε^2)*Real.sqrt D := by
    have hg := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 1-4*ε^2 by linarith)
    nlinarith [mul_pos hε2 (sub_pos.mpr hεs)]
  have hi := (div_lt_iff₀ hd0).mpr hmul
  rw [← ENNReal.ofReal_add hε.le hε.le]
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
  apply Real.lt_sqrt_of_sq_lt
  linarith only [show (ε+ε)^2 = 4*ε^2 by ring, hi]

end
end PurePacking
end

section
open Matrix
open scoped Matrix

namespace PassiveWigner
/-- Convert the exponential packing in C.1 into a logarithmic lower bound with at least eight labels. -/
lemma countFamily :
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      100 ≤ n ∧ ∃ M : ℕ, 8 ≤ M ∧ A*(n:ℝ)^2 ≤ Real.log M ∧
        ∃ U : Fin M → Matrix (Fin n) (Fin ⌈(n:ℝ)/9⌉₊) ℝ,
          (∀ a, (U a)ᵀ * U a = 1) ∧
          ∀ a b, a ≠ b → (((U a)ᵀ * U b) * ((U a)ᵀ * U b)ᵀ).trace ≤ (n:ℝ)/18 := by
  obtain ⟨c, hc, hC⟩ := BosonicResources.lemma_C1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c*Real.log 2, by positivity, max 100 ⌈3/c⌉₊, ?_⟩
  intro n hn
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hnc : ⌈3/c⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnc' : 3/c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
  have hnc3 := (div_le_iff₀ hc).mp hnc'
  have hcn : 3 ≤ c*(n:ℝ)^2 := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hc.le hn0) (sub_nonneg.mpr hnr)]
  obtain ⟨M, hM, U, hU, hO⟩ := hC n (by omega)
  have h8r : (8:ℝ) ≤ M := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hcn
    norm_num at h
    exact h.trans hM
  have hlogM := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _) hM
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at hlogM
  exact ⟨hn100, M, by exact_mod_cast h8r, by linarith, U, hU, hO⟩
end PassiveWigner
end

section
open PurePacking GaussianLearningKL PassiveWigner Matrix BosonicLearn BosonicResources
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open scoped ENNReal Matrix
namespace PurePacking
noncomputable section
/-- Rotate a uniformly squeezed pure vacuum by a quarter turn on a packed real
subspace. The resulting states have strict trace separation and photon energy
at most 3600 ε², uniformly in the mode count. -/
theorem squeezed_family {n M : ℕ} (hn : 100 ≤ n) {ε : ℝ} (hε : 0 < ε) (hs : ε < 1/1000)
    (U : Fin M → Matrix (Fin n) (Fin ⌈(n:ℝ)/9⌉₊) ℝ)
    (hU : ∀ a, (U a)ᵀ*U a=1)
    (hO : ∀ a b, a≠b → (((U a)ᵀ*U b)*((U a)ᵀ*U b)ᵀ).trace ≤ (n:ℝ)/18) :
    ∃ (ρ : Fin M → State (Occupation (Fin n))) (v : Fin M → Hilbert (Occupation (Fin n)))
      (S : Fin M → Matrix (Fin n⊕Fin n) (Fin n⊕Fin n) ℝ),
      (∀ a, ‖v a‖=1) ∧ (∀ a, (ρ a).coefficients=rankOne (v a)) ∧
      (∀ a, IsGaussianState (ρ a) 0 (S a)) ∧ (∀ a, ((2:ℝ) • 1 - S a).PosSemidef) ∧
      (∀ a b, a≠b → ENNReal.ofReal ε + ENNReal.ofReal ε < traceDist (ρ a).coefficients (ρ b).coefficients) ∧
      (∀ a, ∃ E, E≤3600*ε^2 ∧ HasSum (fun u => (photons u:ℝ)*‖v a u‖^2) E) := by
  let L := scale n ε
  obtain ⟨hL1,hL2,hEnergy,hPert⟩ := scale_bounds hn hε hs
  change 1 ≤ L at hL1
  change L ≤ 2 at hL2
  have hL0 : 0<L := by linarith
  obtain ⟨τ, ψ, hψ, hτ, hGaussian⟩ := squeezed_pure_base n L hL1
  let v (a : Fin M) := rotKet (phaseGate (U a)) (phase_unitary _ (hU a)) ψ
  have hv (a : Fin M) : ‖v a‖=1 := by simpa only [v,LinearIsometry.norm_map] using hψ
  let ρ (a : Fin M) : State (Occupation (Fin n)) := ⟨rankOne (v a), rank_density (v a) (hv a)⟩
  let S (a : Fin M) := squeezed (projector (U a)) (L/2) (L⁻¹/2)
  have hg (a : Fin M) : IsGaussianState (ρ a) 0 (S a) := by
    simpa only [gate_cov _ (hU a)] using rotate_gaussian τ ψ hψ hτ _ hGaussian
      (phaseGate (U a)) (phase_unitary _ (hU a))
  refine ⟨ρ,v,S,hv,fun _ => rfl,hg,?_,?_,?_⟩
  · intro a
    exact squeezed_cap _ (hU a) _ _ (by linarith) (by linarith [inv_le_one_of_one_le₀ hL1])
  · intro a b hab
    rw [Distance.gaussian_pure_dist _ _ _ _ ⟨v a,hv a,rfl⟩ ⟨v b,hv b,rfl⟩ (hg a) (hg b)]
    apply numerical_separation hε hs
    have hdet := squeezed_det_bound (U a) (U b) (hU a) (hU b) L hL0
    have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hgap : (n:ℝ)/9 ≤ 2*((⌈(n:ℝ)/9⌉₊:ℝ)-(((U a)ᵀ*U b)*((U a)ᵀ*U b)ᵀ).trace) := by
      linarith [Nat.le_ceil ((n:ℝ)/9), hO a b hab]
    change 3600*ε^2/n ≤ ((L-L⁻¹)/2)^2 at hPert
    have hmul := mul_le_mul hPert hgap (show 0≤(n:ℝ)/9 by positivity) (sq_nonneg _)
    have heq : 3600*ε^2/n*((n:ℝ)/9) = 400*ε^2 := by field_simp; ring
    rw [heq] at hmul
    exact (add_le_add_right hmul 1).trans hdet
  · intro a
    obtain ⟨E, he, hle⟩ := gaussian_energy (ρ a) (S a) (hg a)
    refine ⟨E,hle.trans ?_,?_⟩
    · simpa only [S,squeezed_trace,L] using hEnergy
    · refine he.congr_fun fun u => ?_
      change _ = _ * ((v a u)*star (v a u)).re
      rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
end
end PurePacking
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize NuclearExpansion IsDensity rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped ENNReal Matrix

namespace PurePacking
noncomputable section

/-- `NucRep X w`: the matrix `X` is a sum `∑ₐ |Lₐ⟩⟨Rₐ|` over a countable index set, with total weight
`∑ₐ ‖Lₐ‖‖Rₐ‖ = w`. -/
private def NucRep {I : Type} (X : Matrix I I ℂ) (w : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (L R : ι → Hilbert I),
    HasSum (fun a => ‖L a‖ * ‖R a‖) w ∧ ∀ i j, HasSum (fun a => L a i * star (R a j)) (X i j)

/-- A representation of weight `w` bounds the trace size by `w`: re-index it by `ℕ`. -/
private lemma rep_traceSize {I : Type} {X : Matrix I I ℂ} {w : ℝ} (h : NucRep X w) :
    traceSize X ≤ ENNReal.ofReal w := by
  obtain ⟨ι, hι, L, R, hw, hX⟩ := h
  obtain ⟨g, hg⟩ := exists_injective_nat ι
  have key1 : (fun n => ‖Function.extend g L 0 n‖ * ‖Function.extend g R 0 n‖) =
      Function.extend g (fun a => ‖L a‖ * ‖R a‖) 0 := by
    funext n
    by_cases hn : ∃ a, g a = n
    · obtain ⟨a, rfl⟩ := hn
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hn]
  have key2 : ∀ i j, (fun n => (Function.extend g L 0 n) i * star ((Function.extend g R 0 n) j)) =
      Function.extend g (fun a => L a i * star (R a j)) 0 := by
    intro i j
    funext n
    by_cases hn : ∃ a, g a = n
    · obtain ⟨a, rfl⟩ := hn
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hn]
  let e : NuclearExpansion X :=
    { left := Function.extend g L 0
      right := Function.extend g R 0
      summable := by
        rw [key1]
        exact (summable_extend_zero hg).mpr hw.summable
      coefficients := by
        intro i j
        rw [key2 i j, tsum_extend_zero hg]
        exact (hX i j).tsum_eq.symm }
  refine (iInf_le _ e).trans (le_of_eq ?_)
  congr 1
  show ∑' n, ‖Function.extend g L 0 n‖ * ‖Function.extend g R 0 n‖ = w
  rw [key1, tsum_extend_zero hg]
  exact hw.tsum_eq

/-- A nuclear expansion is a representation with the same weight. -/
private lemma rep_of_expansion {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    NucRep X (∑' n, ‖e.left n‖ * ‖e.right n‖) := by
  refine ⟨ℕ, inferInstance, e.left, e.right, e.summable.hasSum, fun i j => ?_⟩
  rw [e.coefficients i j]
  have h : Summable fun a => e.left a i * star (e.right a j) := by
    refine Summable.of_norm_bounded e.summable fun a => ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (e.left a) i)
      (lp.norm_apply_le_norm (by norm_num) (e.right a) j) (norm_nonneg _) (norm_nonneg _)
  exact h.hasSum

private lemma rep_neg {I : Type} {X : Matrix I I ℂ} {w : ℝ} (hX : NucRep X w) : NucRep (-X) w := by
  obtain ⟨ι, hι, L, R, hw, hX⟩ := hX
  refine ⟨ι, hι, fun a => -L a, R, ?_, fun i j => ?_⟩
  · simpa using hw
  · have h := (hX i j).neg
    simpa [neg_mul] using h

/-- Symmetry of the trace norm under negation. -/
private lemma traceSize_neg {I : Type} (X : Matrix I I ℂ) : traceSize (-X) = traceSize X := by
  have key : ∀ Y : Matrix I I ℂ, traceSize (-Y) ≤ traceSize Y := by
    intro Y
    show traceSize (-Y) ≤ ⨅ e : NuclearExpansion Y, ENNReal.ofReal (∑' n, ‖e.left n‖ * ‖e.right n‖)
    exact le_iInf fun e => rep_traceSize (rep_neg (rep_of_expansion e))
  refine le_antisymm (key X) ?_
  have h := key (-X)
  rwa [neg_neg] at h

private lemma traceDist_comm' {I : Type} (A B : Matrix I I ℂ) : traceDist A B = traceDist B A := by
  unfold traceDist
  rw [← neg_sub B A, traceSize_neg]

/-! ### Trace-distance balls -/

/-- Closed trace-distance balls around a state are Borel sets of the trace-norm topology. -/
private lemma measurableSet_traceBall {I : Type} (ρ : State I) (ε : ℝ) (hε : 0 ≤ ε) :
    MeasurableSet {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} := by
  have e : {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} =
      ⋂ k : ℕ, {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} := by
    ext σ
    rw [Set.mem_iInter]
    show traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε ↔
      ∀ k : ℕ, traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))
    unfold traceDist
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h2 : ENNReal.ofReal ε * 2 = ENNReal.ofReal (2 * ε) := by
      rw [mul_comm 2 ε, ENNReal.ofReal_mul hε]
      simp
    rw [h2]
    constructor
    · intro h k
      refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro h
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ by exact_mod_cast hδ)
      refine (h k).le.trans ?_
      have h3 : ENNReal.ofReal (2 * ε) + (δ : ℝ≥0∞) = ENNReal.ofReal (2 * ε + δ) := by
        rw [ENNReal.ofReal_add (by positivity) δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [h3]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  have ho : IsOpen {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
      ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨ρ, 2 * ε + 1 / ((k : ℝ) + 1), by positivity, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ho


/-- A separated pure-state ensemble of uniformly bounded photon number can be
decoded with collective success 2/3 only within the photon-cutoff dimension. -/
theorem pure_count_bound {n N M : ℕ} (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n))))
    (ε : ℝ) (hε : 0≤ε) (ρ : Fin M → State (Occupation (Fin n))) (ψ : Fin M → Hilbert (Occupation (Fin n)))
    (hu : ∀ a, ‖ψ a‖=1) (hr : ∀ a, (ρ a).coefficients=rankOne (ψ a))
    (hsep : ∀ a b, a≠b → ENNReal.ofReal ε + ENNReal.ofReal ε < traceDist (ρ a).coefficients (ρ b).coefficients)
    (D : ℝ) (he : ∀ a, ∃ E, E≤D ∧ HasSum (fun u => (photons u : ℝ)*‖ψ a u‖^2) E)
    (hs : ∀ a, ENNReal.ofReal (2/3) ≤ collectiveSuccess P (ρ a) ε) :
    (M:ℝ) ≤ 4*(N*n+1:ℕ)^⌊16*(N:ℝ)*D⌋₊ := by
  classical
  let B (a : Fin M) := {σ : State (Occupation (Fin n)) | traceDist σ.coefficients (ρ a).coefficients ≤ ENNReal.ofReal ε}
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro σ ha hb
    have htri := traceDist_triangle (ρ a).coefficients σ.coefficients (ρ b).coefficients
    rw [traceDist_comm' (ρ a).coefficients σ.coefficients] at htri
    exact (hsep a b hab).not_ge (htri.trans (add_le_add ha hb))
  let L := ⌊16*(N:ℝ)*D⌋₊
  let v (a : Fin M) := tensorKet N (ψ a)
  have hh (a : Fin M) : ‖v a - trunc (photonCut n N L) (v a)‖ ≤ 1/4 := by
    obtain ⟨E, hE, hsum⟩ := he a
    exact cutoff_tail (ψ a) (hu a) E D hE hsum
  have hgood (a : Fin M) : ENNReal.ofReal (2/3) ≤ P.law (rankOne (v a)) (B a) := by
    simpa only [collectiveSuccess,B,hr a,tensor_dyad,v] using hs a
  have H := cutoff_count P B (fun a => measurableSet_traceBall (ρ a) ε hε) hd v
    (fun a => tensor_norm N _ (hu a)) _ hh hgood
  rw [Fintype.card_fin] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change ((photonCut n N L).card:ℝ) ≤ ((N*n+1:ℕ):ℝ)^L
  exact_mod_cast photonCut_card n N L
end
end PurePacking
end

section
namespace PurePacking
noncomputable section
lemma sample_lower {n N M : ℕ} {A ε : ℝ} (hn : 100 ≤ n) (hM : 8≤M)
    (hε : 0<ε) (hsmall : ε<1/1000) (hsize : A*(n:ℝ)^2 ≤ Real.log M)
    (hcount : (M:ℝ) ≤ 4*(N*n+1:ℕ)^⌊16*(N:ℝ)*(3600*ε^2)⌋₊) :
    min (Real.log 2) (A/(12*57600)) * ((n:ℝ)^2/(ε^2*Real.log ((n:ℝ)/ε))) ≤ N := by
  let x := (n:ℝ)/ε
  let L := ⌊16*(N:ℝ)*(3600*ε^2)⌋₊
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hx : 2≤x := (le_div_iff₀ hε).mpr (by linarith)
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hε2 : 0<ε^2 := sq_pos_of_pos hε
  have hden : 0<ε^2*Real.log x := mul_pos hε2 hlog
  change min (Real.log 2) (A/(12*57600)) * ((n:ℝ)^2/(ε^2*Real.log x)) ≤ N
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).mpr
  by_cases hbig : x^2 ≤ (N:ℝ)
  · have hN : (n:ℝ)^2 ≤ N*ε^2 := by simpa only [x, div_pow, div_le_iff₀ hε2] using hbig
    calc min (Real.log 2) (A/(12*57600)) * (n:ℝ)^2 ≤ Real.log x * n^2 :=
          mul_le_mul_of_nonneg_right ((min_le_left ..).trans hlog2) (sq_nonneg _)
         _ ≤ Real.log x * (N*ε^2) := mul_le_mul_of_nonneg_left hN hlog.le
         _ = _ := by ring
  · have hnle : (n:ℝ) ≤ x := (le_div_iff₀ hε).mpr (by nlinarith [mul_nonneg hn0.le (show 0≤1-ε by linarith)])
    have hX : ((N*n+1:ℕ):ℝ) ≤ x^4 := by
      push_cast
      have hmul := mul_le_mul (le_of_not_ge hbig) hnle hn0.le (sq_nonneg x)
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (pow_nonneg hx0.le 3),
        show 1≤x^3 by exact one_le_pow₀ (by linarith)]
    have hb : 0<((N*n+1:ℕ):ℝ) := by positivity
    have hlogb := Real.log_le_log hb hX
    rw [Real.log_pow] at hlogb
    have hlogM := Real.log_le_log (show (0:ℝ)<M by exact_mod_cast (show 0<M by omega)) hcount
    change Real.log (M:ℝ) ≤ Real.log (4*(((N*n+1:ℕ):ℝ)^L)) at hlogM
    rw [Real.log_mul (by norm_num) (pow_pos hb _).ne',Real.log_pow] at hlogM
    have hl : (L:ℝ) ≤ 57600*N*ε^2 := by
      have h := Nat.floor_le (show 0≤16*(N:ℝ)*(3600*ε^2) by positivity)
      change (L:ℝ) ≤ _ at h
      linarith
    have h8 : (2:ℝ)^3 ≤ M := by norm_num; exact_mod_cast hM
    have hlog8 := Real.log_le_log (show (0:ℝ)<2^3 by norm_num) h8
    rw [Real.log_pow] at hlog8
    have h4 : Real.log 4 = 2*Real.log 2 := by
      simpa only [show (2:ℝ)^2=4 by norm_num, Nat.cast_ofNat] using Real.log_pow (2:ℝ) 2
    rw [h4] at hlogM
    have hp := mul_le_mul_of_nonneg_left hlogb (show 0≤(L:ℝ) by positivity)
    have hp' := mul_le_mul_of_nonneg_right hl (show 0≤4*Real.log x by positivity)
    have h := (mul_le_mul_of_nonneg_right (min_le_right (Real.log 2) (A/(12*57600))) (sq_nonneg (n:ℝ)))
    norm_num only [Nat.cast_ofNat] at hlog8 hp
    have hthree : Real.log M ≤ 3*((L:ℝ)*Real.log ((N*n+1:ℕ):ℝ)) := by linarith only [hlogM,hlog8]
    have hbnd : A*(n:ℝ)^2 ≤ 3*(57600*N*ε^2*(4*Real.log x)) := hsize.trans (hthree.trans (mul_le_mul_of_nonneg_left (hp.trans hp') (by norm_num)))
    linarith only [h,hbnd]
end
end PurePacking
end

section
open BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix
private theorem pure_collective_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
        (∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            IsPure ρ → IsGaussianState ρ 0 S →
            (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
          c * ((n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε))) ≤ N := by
  obtain ⟨A,hA,n₀,hfam⟩ := PassiveWigner.countFamily
  refine ⟨min (Real.log 2) (A/(12*57600)), lt_min (Real.log_pos (by norm_num)) (by positivity),
    1/1000,by norm_num,2,n₀,?_⟩
  intro n hn ε hε hs N P hlearn
  obtain ⟨hn100,M,hM,hmass,U,hU,hO⟩ := hfam n hn
  obtain ⟨ρ,v,S,hv,hr,hg,hcap,hsep,hE⟩ := PurePacking.squeezed_family hn100 hε hs U hU hO
  have hgood (a : Fin M) := hlearn (ρ a) (S a) ⟨v a,hv a,hr a⟩ (hg a) (hcap a)
  have hh := PurePacking.pure_count_bound P ε hε.le ρ v hv hr hsep (3600*ε^2) hE hgood
  exact PurePacking.sample_lower hn100 hM hε hs hmass hh
end

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources
private lemma bound_mono {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (E E' : ℝ) (h : E ≤ E')
    (hS : (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef) :
    (E' • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef := by
  have e : E' • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S =
      (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S) +
        (E' - E) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    rw [sub_smul]
    abel
  rw [e]
  exact hS.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr h))

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
        ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            IsGaussianState ρ 0 S →
            (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
          c * ((n : ℝ) ^ 2 / ε ^ 2) ≤ N) ∧
        ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            IsPure ρ → IsGaussianState ρ 0 S →
            (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
          c * ((n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε))) ≤ N) := by
  obtain ⟨c₁, hc₁, ε₁, hε₁, E₁, n₁, h₁⟩ := theorem_S6
  obtain ⟨c₂, hc₂, ε₂, hε₂, E₂, n₂, h₂⟩ := pure_collective_lower_bound
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, min (min ε₁ ε₂) 1, lt_min (lt_min hε₁ hε₂) one_pos,
    max E₁ E₂, max (max n₁ n₂) 1, ?_⟩
  intro n hn ε hε hεlt N P
  have hn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hεlt₁ : ε < ε₁ := hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεlt₂ : ε < ε₂ := hεlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε1 : ε < 1 := hεlt.trans_le (min_le_right _ _)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨fun H => ?_, fun H => ?_⟩
  · -- arbitrary measurements: the passive states of Theorem S6 have zero mean
    have hS6 := h₁ n hn₁ ε hε hεlt₁ N P (fun ρ μ S hpas hG hS => by
      have hμ : μ = 0 := (passive_gauge_invariance ρ hpas μ S hG).1
      rw [hμ] at hG
      exact H ρ S hG (bound_mono S E₁ _ (le_max_left _ _) hS))
    have hx : 0 ≤ (n : ℝ) ^ 2 / ε ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hx).trans hS6
  · -- pure states: Theorem S4
    have hS4 := h₂ n hn₂ ε hε hεlt₂ N P (fun ρ S hpure hG hS =>
      H ρ S hpure hG (bound_mono S E₂ _ (le_max_right _ _) hS))
    have hlog : 0 ≤ Real.log ((n : ℝ) / ε) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hε]
      linarith
    have hx : 0 ≤ (n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε)) := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hx).trans hS4
