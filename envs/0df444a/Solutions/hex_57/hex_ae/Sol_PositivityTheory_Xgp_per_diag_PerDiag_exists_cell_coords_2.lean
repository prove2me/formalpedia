-- Prove2me | solution 2 for PositivityTheory.Xgp.per_diag.PerDiag.exists_cell_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:13:48.510075+00:00
-- url     : https://prove2.me/submissions/0f1b7d6e-10f6-44c2-81b9-b6d72769e467

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCellStatement
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Theorems.hex_f8.hex_8b.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_zero
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_congr
import Theorems.hex_89.hex_72.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_sum
import Theorems.hex_f8.hex_e7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_plurRe_stepCorr
import Theorems.hex_cd.hex_56.Thm_PositivityTheory_Xgp_per_diag_PerDiag_stepPot_unitary_mul
import Theorems.hex_0f.hex_b5.Thm_PositivityTheory_Xgp_per_diag_PerDiag_stepPot_mul_triangular
import Theorems.hex_61.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_gramOf_mul
import Theorems.hex_06.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_PB_gramOf_mul
import Theorems.hex_2f.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_PB_head_conj_mul
import Theorems.hex_e4.hex_29.Thm_PositivityTheory_Xgp_per_cell_LL_apply
import Theorems.hex_e0.hex_fb.Thm_PositivityTheory_Xgp_per_cell_an_FF
import Theorems.hex_31.hex_9e.Thm_PositivityTheory_Xgp_per_cell_der_FF
import Theorems.hex_fe.hex_56.Thm_PositivityTheory_Xgp_per_cell_inj_LL
import Theorems.hex_9a.hex_6e.Thm_PositivityTheory_Xgp_per_cell_inv_an
import Theorems.hex_90.hex_be.Thm_PositivityTheory_Xgp_per_cell_key
import Theorems.hex_82.hex_0d.Thm_PositivityTheory_Xgp_per_cell_low_tri
import Theorems.hex_b5.hex_24.Thm_PositivityTheory_Xgp_per_cell_up_of_tri
import Theorems.hex_4c.hex_af.Thm_PositivityTheory_Xgp_per_cell_up_tri
import Theorems.hex_af.hex_36.Thm_ReciprocityTheory_AnForm_P_cellMat_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.Xgp.per_diag
namespace PerDiag
variable {e N : ℕ}
private theorem bilinForm_gramOf_eq_sum (hd : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ) (x y : Fin N → ℂ) :
    star x ⬝ᵥ (gramOf hd g *ᵥ y) =
      ∑ i, ((hd i : ℝ) : ℂ) * (star ((g *ᵥ x) i) * (g *ᵥ y) i) := by
  have h1 : gramOf hd g *ᵥ y =
      gᴴ *ᵥ (diagonal (fun i => ((hd i : ℝ) : ℂ)) *ᵥ (g *ᵥ y)) := by
    simp only [gramOf, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => by ring
private theorem star_quadForm_gramOf_swap (hd : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ) (x y : Fin N → ℂ) :
    star (star x ⬝ᵥ (gramOf hd g *ᵥ y)) = star y ⬝ᵥ (gramOf hd g *ᵥ x) := by
  rw [bilinForm_gramOf_eq_sum, bilinForm_gramOf_eq_sum, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring
private theorem im_quadForm_gramOf_eq_zero (hd : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) :
    (star y ⬝ᵥ (gramOf hd g *ᵥ y)).im = 0 := by
  have h := star_quadForm_gramOf_swap hd g y y
  have h2 := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith
private theorem re_quadForm_gramOf_neg_of_inFlagDomain {j : ℕ} {g : Matrix (Fin N) (Fin N) ℂ} (hg : InFlagDomain N j g)
    (w : Fin N → ℂ) (hw : ∀ m : Fin N, N - j ≤ (m : ℕ) → w m = 0) (hw0 : w ≠ 0) :
    (star w ⬝ᵥ (gramOf (sigForm N j) g *ᵥ w)).re < 0 := by
  classical
  obtain ⟨_, hP⟩ := hg
  set x : {a : Fin N // (a : ℕ) < N - j} → ℂ := fun a => w a.1 with hx
  have hx0 : x ≠ 0 := by
    intro h
    apply hw0
    funext m
    by_cases hm : (m : ℕ) < N - j
    · exact congrFun h ⟨m, hm⟩
    · exact hw m (not_lt.1 hm)
  have h1 := hP.dotProduct_mulVec_pos hx0
  have hsplit : ∀ f : Fin N → ℂ, (∀ m : Fin N, N - j ≤ (m : ℕ) → f m = 0) →
      ∑ a : {a : Fin N // (a : ℕ) < N - j}, f a.1 = ∑ m, f m := by
    intro f hf
    rw [← Fintype.sum_subtype_add_sum_subtype (fun m : Fin N => (m : ℕ) < N - j) f]
    have : ∑ m : {m : Fin N // ¬ (m : ℕ) < N - j}, f m.1 = 0 :=
      Finset.sum_eq_zero fun m _ => hf m.1 (not_lt.1 m.2)
    rw [this, add_zero]
  have key : star x ⬝ᵥ ((-gramHead (sigForm N j) (N - j) g) *ᵥ x) =
      -(star w ⬝ᵥ (gramOf (sigForm N j) g *ᵥ w)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg]
    congr 1
    simp only [dotProduct, mulVec, gramHead, Matrix.submatrix_apply, x, Pi.star_apply]
    have hin : ∀ a : Fin N, ∑ b : {b : Fin N // (b : ℕ) < N - j}, gramOf (sigForm N j) g a b.1 * w b.1 =
        ∑ b, gramOf (sigForm N j) g a b * w b := fun a =>
      hsplit (fun b => gramOf (sigForm N j) g a b * w b) (fun m hm => by rw [hw m hm, mul_zero])
    simp only [hin]
    have hout := hsplit (fun a => star (w a) * ∑ b, gramOf (sigForm N j) g a b * w b)
      (fun m hm => by rw [hw m hm]; simp)
    exact hout
  rw [key] at h1
  have h2 := (Complex.pos_iff.1 h1).1
  rw [Complex.neg_re] at h2
  linarith
private theorem quadForm_gramOf_eq_sum (hd : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) :
    star y ⬝ᵥ (gramOf hd g *ᵥ y) =
      ∑ i, ((hd i : ℝ) : ℂ) * (star ((g *ᵥ y) i) * (g *ᵥ y) i) := by
  have h1 : gramOf hd g *ᵥ y =
      gᴴ *ᵥ (diagonal (fun i => ((hd i : ℝ) : ℂ)) *ᵥ (g *ᵥ y)) := by
    simp only [gramOf, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => by ring
private theorem false_of_gramOf_orthogonal_nonpos_family {j : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hgU : IsUnit g.det)
    (V : Option {a : Fin N // (a : ℕ) < N - j} → Fin N → ℂ)
    (horth : ∀ s s', s ≠ s' → star (V s) ⬝ᵥ (gramOf (sigForm N j) g *ᵥ V s') = 0)
    (hneg : ∀ a, (star (V (some a)) ⬝ᵥ (gramOf (sigForm N j) g *ᵥ V (some a))).re < 0)
    (hk : (star (V none) ⬝ᵥ (gramOf (sigForm N j) g *ᵥ V none)).re ≤ 0)
    (hw : V none ≠ 0) : False := by
  classical
  set G := gramOf (sigForm N j) g with hG
  set M : Matrix (Option {a : Fin N // (a : ℕ) < N - j}) (Option {a : Fin N // (a : ℕ) < N - j}) ℂ :=
    Matrix.of fun r s => r.elim 0 fun i => (g *ᵥ V s) i.1 with hM
  have hdet : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero none fun s => rfl
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set y : Fin N → ℂ := ∑ s, x s • V s with hy
  have hgy : ∀ i : {a : Fin N // (a : ℕ) < N - j}, (g *ᵥ y) i.1 = 0 := by
    intro i
    have h := congrFun hMx (some i)
    rw [Matrix.mulVec, dotProduct] at h
    simp only [M, Matrix.of_apply, Option.elim, Pi.zero_apply] at h
    rw [hy, Matrix.mulVec_sum, Finset.sum_apply, ← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hexp : star y ⬝ᵥ (G *ᵥ y) =
      ∑ s, star (x s) * x s * (star (V s) ⬝ᵥ (G *ᵥ V s)) := by
    rw [hy, Matrix.mulVec_sum, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single s]
    · rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    · intro t _ hts
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, horth s t (Ne.symm hts)]
      simp
    · intro h
      exact absurd (Finset.mem_univ s) h
  have hsq : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    intro z
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  have hT : ∀ i, 0 ≤ (((sigForm N j i : ℝ) : ℂ) * (star ((g *ᵥ y) i) * (g *ᵥ y) i)).re := by
    intro i
    by_cases hi : (i : ℕ) < N - j
    · rw [hgy ⟨i, hi⟩]
      simp
    · have hs : sigForm N j i = 1 := by simp [sigForm, hi]
      rw [hs, hsq, Complex.ofReal_one, one_mul, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
  have hqf : (star y ⬝ᵥ (G *ᵥ y)).re =
      ∑ i, (((sigForm N j i : ℝ) : ℂ) * (star ((g *ᵥ y) i) * (g *ᵥ y) i)).re := by
    rw [hG, quadForm_gramOf_eq_sum, Complex.re_sum]
  have hpos : 0 ≤ (star y ⬝ᵥ (G *ᵥ y)).re := by
    rw [hqf]
    exact Finset.sum_nonneg fun i _ => hT i
  have hre : (star y ⬝ᵥ (G *ᵥ y)).re =
      ∑ s, Complex.normSq (x s) * (star (V s) ⬝ᵥ (G *ᵥ V s)).re := by
    rw [hexp, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsq, Complex.re_ofReal_mul]
  have hnp : ∀ s, Complex.normSq (x s) * (star (V s) ⬝ᵥ (G *ᵥ V s)).re ≤ 0 := by
    intro s
    cases s with
    | none => exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hk
    | some a => exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (hneg a).le
  by_cases hex : ∃ a, x (some a) ≠ 0
  · obtain ⟨a, ha⟩ := hex
    have hlt : Complex.normSq (x (some a)) * (star (V (some a)) ⬝ᵥ (G *ᵥ V (some a))).re < 0 :=
      mul_neg_of_pos_of_neg (Complex.normSq_pos.2 ha) (hneg a)
    have hle : ∑ s, Complex.normSq (x s) * (star (V s) ⬝ᵥ (G *ᵥ V s)).re ≤
        Complex.normSq (x (some a)) * (star (V (some a)) ⬝ᵥ (G *ᵥ V (some a))).re := by
      have h := Finset.single_le_sum
        (f := fun s => -(Complex.normSq (x s) * (star (V s) ⬝ᵥ (G *ᵥ V s)).re))
        (fun s _ => neg_nonneg.2 (hnp s)) (Finset.mem_univ (some a))
      simp only [Finset.sum_neg_distrib] at h
      linarith
    linarith
  · push_neg at hex
    have hxn : x none ≠ 0 := by
      intro h0
      apply hx0
      funext s
      cases s with
      | none => exact h0
      | some a => exact hex a
    have hy' : y = x none • V none := by
      rw [hy, Fintype.sum_option]
      simp [hex]
    have hzero : (star y ⬝ᵥ (G *ᵥ y)).re = 0 := by
      have : (star y ⬝ᵥ (G *ᵥ y)).re ≤ 0 := by
        rw [hre]
        exact Finset.sum_nonpos fun s _ => hnp s
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hT i).1 (by rw [← hqf]; exact hzero)
    have hgy0 : g *ᵥ y = 0 := by
      funext i
      by_cases hi : (i : ℕ) < N - j
      · exact hgy ⟨i, hi⟩
      · have hs : sigForm N j i = 1 := by simp [sigForm, hi]
        have h := hall i (Finset.mem_univ i)
        rw [hs, hsq, Complex.ofReal_one, one_mul, Complex.ofReal_re] at h
        simpa using Complex.normSq_eq_zero.1 h
    have hinj : Function.Injective g.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det g).2 hgU)
    have hy0 : y = 0 := hinj (by rw [hgy0, Matrix.mulVec_zero])
    rw [hy'] at hy0
    exact hw ((smul_eq_zero.1 hy0).resolve_left hxn)
private theorem exists_triangular_gram_orthonormal_of_inFlagDomain {j : ℕ} {g : Matrix (Fin N) (Fin N) ℂ} (hg : InFlagDomain N j g) :
    ∀ k ≤ N, ∃ v : Fin N → Fin N → ℂ, (∀ a m : Fin N, a < m → v a m = 0) ∧ (∀ a, v a a ≠ 0) ∧
      ∀ a b : Fin N, ((a : ℕ) < k ∨ (b : ℕ) < k) →
        star (v a) ⬝ᵥ (gramOf (sigForm N j) g *ᵥ v b) =
          if a = b then ((sigForm N j a : ℝ) : ℂ) else 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun a => Pi.single a 1, fun a m ham => ?_, fun a => by simp, fun a b hab => ?_⟩
    · simp [Pi.single_apply, (ne_of_lt ham).symm]
    · omega
  | succ k ih =>
    intro hk
    obtain ⟨v, hsup, hdg, hor⟩ := ih (by omega)
    set G := gramOf (sigForm N j) g with hG
    set kk : Fin N := ⟨k, by omega⟩ with hkk
    set h := star (v kk) ⬝ᵥ (G *ᵥ v kk) with hh
    have hreal : h = ((h.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hh, hG, im_quadForm_gramOf_eq_zero])
    have hw0 : v kk ≠ 0 := fun h0 => hdg kk (by rw [h0]; rfl)
    have hsgn : h.re = sigForm N j kk * |h.re| ∧ h.re ≠ 0 := by
      by_cases hkj : k < N - j
      · have hs : sigForm N j kk = -1 := by simp [sigForm, hkk, hkj]
        have hneg : h.re < 0 := re_quadForm_gramOf_neg_of_inFlagDomain hg (v kk)
          (fun m hm => hsup kk m (by rw [Fin.lt_def]; simp only [hkk]; omega)) hw0
        rw [hs, abs_of_neg hneg]
        exact ⟨by ring, hneg.ne⟩
      · have hs : sigForm N j kk = 1 := by simp [sigForm, hkk, hkj]
        have hpos : 0 < h.re := by
          by_contra hle
          push_neg at hle
          refine false_of_gramOf_orthogonal_nonpos_family g hg.1 (fun s => s.elim (v kk) fun a => v a.1) ?_ ?_ hle hw0
          · intro s s' hss
            cases s with
            | none =>
              cases s' with
              | none => exact absurd rfl hss
              | some b =>
                have hb : (b.1 : ℕ) < k := by have := b.2; omega
                have hne : kk ≠ b.1 := by
                  intro e
                  rw [← e] at hb
                  simp [hkk] at hb
                simp only [Option.elim]
                rw [hor kk b.1 (Or.inr hb)]
                simp [hne]
            | some a =>
              have ha : (a.1 : ℕ) < k := by have := a.2; omega
              cases s' with
              | none =>
                have hne : a.1 ≠ kk := by
                  intro e
                  rw [e] at ha
                  simp [hkk] at ha
                simp only [Option.elim]
                rw [hor a.1 kk (Or.inl ha)]
                simp [hne]
              | some b =>
                have hne : a.1 ≠ b.1 := fun e => hss (by rw [Subtype.ext e])
                simp only [Option.elim]
                rw [hor a.1 b.1 (Or.inl ha)]
                simp [hne]
          · intro a
            have ha : (a.1 : ℕ) < k := by have := a.2; omega
            simp only [Option.elim]
            rw [hor a.1 a.1 (Or.inl ha)]
            simp [sigForm, a.2]
        rw [hs, abs_of_pos hpos]
        exact ⟨by ring, hpos.ne'⟩
    obtain ⟨hsg, hne⟩ := hsgn
    set r := |h.re| with hr
    have hr0 : 0 < r := abs_pos.2 hne
    set t : ℝ := (Real.sqrt r)⁻¹ with ht
    have htt : t * t * r = 1 := by
      rw [ht, ← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne']
    have ht0 : (t : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, ht]
      exact inv_ne_zero (Real.sqrt_pos.2 hr0).ne'
    have hh0 : h ≠ 0 := fun e => hne (by rw [e]; simp)
    have hstar : star (t : ℂ) = t := by rw [Complex.star_def, Complex.conj_ofReal]
    set v' : Fin N → Fin N → ℂ := fun a => if a = kk then (t : ℂ) • v kk
      else if kk < a then v a - (star (v kk) ⬝ᵥ (G *ᵥ v a) / h) • v kk else v a with hv'
    have hlow : ∀ b : Fin N, ¬ b = kk → ¬ kk < b → (b : ℕ) < k := by
      intro b h1 h2
      rw [Fin.lt_def] at h2
      have : (b : ℕ) ≠ k := fun e => h1 (Fin.ext e)
      simp only [hkk] at h2
      omega
    have main : ∀ a b : Fin N, (a : ℕ) < k + 1 → star (v' a) ⬝ᵥ (G *ᵥ v' b) =
        if a = b then ((sigForm N j a : ℝ) : ℂ) else 0 := by
      intro a b ha
      by_cases ha1 : a = kk
      · subst ha1
        by_cases hb1 : b = kk
        · subst hb1
          simp only [hv', if_pos rfl, Matrix.mulVec_smul, dotProduct_smul, star_smul,
            smul_dotProduct, smul_eq_mul, hstar]
          rw [← hh, hreal, hsg]
          have : (t : ℂ) * (t * ((sigForm N j kk * r : ℝ) : ℂ)) = ((t * t * r * sigForm N j kk : ℝ) : ℂ) := by
            push_cast
            ring
          rw [this, htt, one_mul, if_pos trivial]
        · have hkb : kk ≠ b := fun e => hb1 e.symm
          by_cases hb2 : kk < b
          · simp only [hv', if_pos rfl, if_neg hb1, if_pos hb2, if_neg hkb, Matrix.mulVec_smul,
              Matrix.mulVec_sub, dotProduct_smul, dotProduct_sub, star_smul, smul_dotProduct,
              smul_eq_mul, hstar]
            rw [← hh]
            field_simp
            ring
          · have hb : (b : ℕ) < k := hlow b hb1 hb2
            simp only [hv', if_pos rfl, if_neg hb1, if_neg hb2, if_neg hkb, Matrix.mulVec_smul,
              dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, hstar]
            have h1 := hor b kk (Or.inl hb)
            rw [if_neg hb1] at h1
            rw [← star_quadForm_gramOf_swap, h1]
            simp
      · have ha2 : ¬ kk < a := by
          intro e
          rw [Fin.lt_def] at e
          simp only [hkk] at e
          omega
        have hak : (a : ℕ) < k := hlow a ha1 ha2
        by_cases hb1 : b = kk
        · subst hb1
          simp only [hv', if_neg ha1, if_neg ha2, if_pos rfl, if_neg ha1, Matrix.mulVec_smul,
            dotProduct_smul, smul_eq_mul]
          rw [hor a kk (Or.inl hak), if_neg ha1]
          simp
        · by_cases hb2 : kk < b
          · simp only [hv', if_neg ha1, if_neg ha2, if_neg hb1, if_pos hb2, Matrix.mulVec_smul,
              Matrix.mulVec_sub, dotProduct_smul, dotProduct_sub, smul_eq_mul]
            rw [hor a b (Or.inl hak), hor a kk (Or.inl hak), if_neg ha1]
            simp
          · simp only [hv', if_neg ha1, if_neg ha2, if_neg hb1, if_neg hb2]
            exact hor a b (Or.inl hak)
    refine ⟨v', fun a m ham => ?_, fun a => ?_, fun a b hab => ?_⟩
    · by_cases h1 : a = kk
      · subst h1
        simp [hv', hsup _ m ham]
      · by_cases h2 : kk < a
        · simp [hv', h1, h2, hsup a m ham, hsup kk m (h2.trans ham)]
        · simp [hv', h1, h2, hsup a m ham]
    · by_cases h1 : a = kk
      · subst h1
        simp only [hv', if_pos rfl, Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero ht0 (hdg _)
      · by_cases h2 : kk < a
        · simp [hv', h1, h2, hsup kk a h2, hdg a]
        · simp [hv', h1, h2, hdg a]
    · rcases hab with hab | hab
      · exact main a b hab
      · rw [← star_quadForm_gramOf_swap, main b a hab]
        by_cases e : b = a
        · subst e
          simp [Complex.star_def, Complex.conj_ofReal]
        · simp [e, Ne.symm e]
private theorem exists_unitary_mul_blockTriangular_of_inFlagDomain {j : ℕ} (hj : j ≤ N) {g : Matrix (Fin N) (Fin N) ℂ}
    (hg : InFlagDomain N j g) :
    ∃ u b : Matrix (Fin N) (Fin N) ℂ,
      gramOf (sigForm N j) u = diagonal (fun i => ((sigForm N j i : ℝ) : ℂ)) ∧
      IsUnit u.det ∧ b.BlockTriangular id ∧ IsUnit b.det ∧ g = u * b := by
  classical
  obtain ⟨v, hsup, hdg, hor⟩ := exists_triangular_gram_orthonormal_of_inFlagDomain hg N le_rfl
  set c : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun m a => v a m with hc
  have hct : c.BlockTriangular id := fun i j hji => hsup j i hji
  have hcU : IsUnit c.det := by
    rw [Matrix.det_of_upperTriangular hct]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => hdg a)
  have hent : ∀ a b, (cᴴ * gramOf (sigForm N j) g * c) a b =
      star (v a) ⬝ᵥ (gramOf (sigForm N j) g *ᵥ v b) := by
    intro a b
    simp only [c, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
  haveI := Matrix.invertibleOfIsUnitDet c hcU
  refine ⟨g * c, c⁻¹, ?_, ?_, Matrix.blockTriangular_inv_of_blockTriangular hct,
    Matrix.isUnit_nonsing_inv_det c hcU, ?_⟩
  · ext a b
    rw [gramOf_mul, hent, hor a b (Or.inl a.2), Matrix.diagonal_apply]
  · rw [Matrix.det_mul]
    exact hg.1.mul hcU
  · rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv c hcU, Matrix.mul_one]
private theorem inFlagDomain_inv_mul_mul {j : ℕ} {u g c : Matrix (Fin N) (Fin N) ℂ}
    (hu : gramOf (sigForm N j) u = diagonal (fun i => ((sigForm N j i : ℝ) : ℂ)))
    (huU : IsUnit u.det) (hg : InFlagDomain N j g) (hc : c.BlockTriangular id)
    (hcU : IsUnit c.det) : InFlagDomain N j (u⁻¹ * g * c) := by
  classical
  obtain ⟨hgU, hgP⟩ := hg
  have hinv : gramOf (sigForm N j) u⁻¹ = diagonal (fun i => ((sigForm N j i : ℝ) : ℂ)) := by
    have h1 := gramOf_mul (sigForm N j) u u⁻¹
    rw [Matrix.mul_nonsing_inv u huU, hu] at h1
    have h2 : gramOf (sigForm N j) (1 : Matrix (Fin N) (Fin N) ℂ) =
        diagonal (fun i => ((sigForm N j i : ℝ) : ℂ)) := by
      simp [gramOf]
    rw [h2] at h1
    exact h1.symm
  have hG : gramOf (sigForm N j) (u⁻¹ * g * c) = cᴴ * gramOf (sigForm N j) g * c := by
    rw [gramOf_mul, gramOf_mul, hinv]
    rfl
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact ((Matrix.isUnit_nonsing_inv_det u huU).mul hgU).mul hcU
  · have hv1 : Function.Injective (Subtype.val : {a : Fin N // (a : ℕ) < N - j} → Fin N) :=
      Subtype.val_injective
    have hv2 : ∀ (i : Fin N) (c' : {a : Fin N // (a : ℕ) < N - j}),
        (∀ a : {a : Fin N // (a : ℕ) < N - j}, i ≠ a.1) → c'.1 < i := by
      intro i c' hi
      have h3 : ¬ ((i : ℕ) < N - j) := fun h => hi ⟨i, h⟩ rfl
      have h4 := c'.2
      rw [Fin.lt_def]
      omega
    have hsub := head_conj_mul (Subtype.val : {a : Fin N // (a : ℕ) < N - j} → Fin N) hv1 hv2
      (gramOf (sigForm N j) g) c hc
    have hcd : ∀ a, c a a ≠ 0 := by
      intro a
      have h := hcU.ne_zero
      rw [Matrix.det_of_upperTriangular hc] at h
      exact Finset.prod_ne_zero_iff.1 h a (Finset.mem_univ a)
    show (-(gramOf (sigForm N j) (u⁻¹ * g * c)).submatrix Subtype.val Subtype.val).PosDef
    rw [hG, hsub]
    have hneg : ∀ (A B : Matrix {a : Fin N // (a : ℕ) < N - j} {a : Fin N // (a : ℕ) < N - j} ℂ),
        -(Bᴴ * A * B) = Bᴴ * (-A) * B := by
      intro A B
      simp [Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg]
    refine Matrix.PosDef.conjTranspose_mul_mul_same hgP ?_
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    have hCt : (c.submatrix (Subtype.val : {a : Fin N // (a : ℕ) < N - j} → Fin N)
        Subtype.val).BlockTriangular id := hc.submatrix
    rw [Matrix.det_of_upperTriangular hCt]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => hcd a)
end PerDiag
end PositivityTheory.Xgp.per_diag
end
end

set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_diag
open PositivityTheory.Xgp.per_diag.PerDiag
variable {e N : ℕ}
namespace PositivityTheory.Xgp.per_diag.PerDiag
theorem _root_.solution {j : ℕ} (hj : j ≤ N) (gc : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (z0 : Fin e → ℂ) (han : ∀ a b, AnalyticAt ℂ (fun w => gc w a b) z0)
    (hdom : ∀ᶠ w in 𝓝 z0, InFlagDomain N j (gc w)) :
    ∃ z : (Fin e → ℂ) → Pairs N → ℂ, AnalyticAt ℂ z z0 ∧ z z0 = 0 ∧
      (∀ i, PlurRe z0 fun w => stepPot N j i (gc w) - stepPot N j i (cellMat N (z w))) ∧
      ∀ v, fderiv ℂ z z0 v = 0 ↔
        ((gc z0)⁻¹ * Matrix.of fun a b => fderiv ℂ (fun w => gc w a b) z0 v).BlockTriangular id := by
  have hg0 : InFlagDomain N j (gc z0) := hdom.self_of_nhds
  obtain ⟨u, b0, hu, huU, hb0, hb0U, hgu⟩ := exists_unitary_mul_blockTriangular_of_inFlagDomain hj hg0
  have hinvu : u⁻¹ * u = 1 := Matrix.nonsing_inv_mul u huU
  have huinv : u * u⁻¹ = 1 := Matrix.mul_nonsing_inv u huU
  set bf : Fin N → Fin N → ℂ := fun a b => b0 a b with hbf
  set M : (Fin e → ℂ) → (Fin N → Fin N → ℂ) := fun w a b => (u⁻¹ * gc w) a b with hM
  have hMab : ∀ a b, AnalyticAt ℂ (fun w => M w a b) z0 := by
    intro a b
    have h : AnalyticAt ℂ (∑ c, fun w => u⁻¹ a c * gc w c b) z0 :=
      Finset.analyticAt_sum _ fun c _ => analyticAt_const.mul (han c b)
    convert h using 1
    ext w
    simp [M, Matrix.mul_apply, Finset.sum_apply]
  have hMan : AnalyticAt ℂ M z0 := AnalyticAt.pi fun a => AnalyticAt.pi fun b => hMab a b
  have hF0 : PositivityTheory.Xgp.per_cell.FF bf = bf := by
    funext a b
    simp [PositivityTheory.Xgp.per_cell.FF, bf, PositivityTheory.Xgp.per_cell.low_tri hb0, PositivityTheory.Xgp.per_cell.up_of_tri hb0,
      cellMat_zero N]
  have hMz0 : M z0 = PositivityTheory.Xgp.per_cell.FF bf := by
    rw [hF0]
    funext a b
    simp only [M, bf, hgu, ← Matrix.mul_assoc, hinvu, Matrix.one_mul]
  obtain ⟨ψ, hψ, hψ0, hψinv, hψd⟩ := PositivityTheory.Xgp.per_cell.inv_an PositivityTheory.Xgp.per_cell.FF bf
    (PositivityTheory.Xgp.per_cell.LL b0) (PositivityTheory.Xgp.per_cell.an_FF _) (PositivityTheory.Xgp.per_cell.der_FF hb0)
    (PositivityTheory.Xgp.per_cell.inj_LL hb0 hb0U)
  have hψ' : AnalyticAt ℂ ψ (M z0) := hMz0 ▸ hψ
  set P : (Fin e → ℂ) → (Fin N → Fin N → ℂ) := fun w => ψ (M w) with hP
  have hPan : AnalyticAt ℂ P z0 := hψ'.comp hMan
  have hP0 : P z0 = bf := by simp only [P, hMz0, hψ0]
  have hev : ∀ᶠ w in 𝓝 z0, PositivityTheory.Xgp.per_cell.FF (P w) = M w := by
    have ht : Tendsto M (𝓝 z0) (𝓝 (PositivityTheory.Xgp.per_cell.FF bf)) := hMz0 ▸ hMan.continuousAt.tendsto
    exact ht.eventually hψinv
  have hdiag : ∀ a, b0 a a ≠ 0 := by
    intro a
    have h := hb0U.ne_zero
    rw [Matrix.det_of_upperTriangular hb0] at h
    exact Finset.prod_ne_zero_iff.1 h a (Finset.mem_univ a)
  have hB0 : Matrix.of (PositivityTheory.Xgp.per_cell.up (P z0)) = b0 := by
    rw [hP0, PositivityTheory.Xgp.per_cell.up_of_tri hb0]
    rfl
  refine ⟨fun w => PositivityTheory.Xgp.per_cell.low (P w), ?_, ?_, ?_, ?_⟩
  · exact (PositivityTheory.Xgp.per_cell.low.analyticAt _).comp hPan
  · simp only [hP0, bf]
    exact PositivityTheory.Xgp.per_cell.low_tri hb0
  · intro i
    have hBan : ∀ a, AnalyticAt ℂ (fun w => Matrix.of (PositivityTheory.Xgp.per_cell.up (P w)) a a) z0 := by
      intro a
      exact ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) a).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin N → ℂ) a)).comp
          PositivityTheory.Xgp.per_cell.up).analyticAt _).comp hPan
    have hB0ne : ∀ a, Matrix.of (PositivityTheory.Xgp.per_cell.up (P z0)) a a ≠ 0 := by
      intro a
      rw [hB0]
      exact hdiag a
    have hdetB : ∀ᶠ w in 𝓝 z0, IsUnit (Matrix.of (PositivityTheory.Xgp.per_cell.up (P w))).det := by
      have hc : ContinuousAt (fun w => (Matrix.of (PositivityTheory.Xgp.per_cell.up (P w))).det) z0 :=
        (Continuous.matrix_det continuous_id).continuousAt.comp
          (PositivityTheory.Xgp.per_cell.up.continuous.continuousAt.comp hPan.continuousAt)
      have h0 : (Matrix.of (PositivityTheory.Xgp.per_cell.up (P z0))).det ≠ 0 := by
        rw [hB0]
        exact hb0U.ne_zero
      filter_upwards [hc.eventually_ne h0] with w hw
      exact isUnit_iff_ne_zero.2 hw
    have hfac : ∀ᶠ w in 𝓝 z0, gc w = u * (cellMat N (PositivityTheory.Xgp.per_cell.low (P w)) *
        Matrix.of (PositivityTheory.Xgp.per_cell.up (P w))) := by
      filter_upwards [hev] with w hw
      have hw' : cellMat N (PositivityTheory.Xgp.per_cell.low (P w)) * Matrix.of (PositivityTheory.Xgp.per_cell.up (P w)) =
          u⁻¹ * gc w := by
        ext a b
        exact congrFun (congrFun hw a) b
      rw [hw', ← Matrix.mul_assoc, huinv, Matrix.one_mul]
    refine PlurRe.congr (plurRe_stepCorr (b := fun w => Matrix.of (PositivityTheory.Xgp.per_cell.up (P w)))
      hBan hB0ne j i) ?_
    filter_upwards [hfac, hdetB, hdom] with w hw hdw hdom'
    have hcell : InFlagDomain N j (cellMat N (PositivityTheory.Xgp.per_cell.low (P w))) := by
      haveI := Matrix.invertibleOfIsUnitDet _ hdw
      have := inFlagDomain_inv_mul_mul hu huU hdom' (c := (Matrix.of (PositivityTheory.Xgp.per_cell.up (P w)))⁻¹)
        (Matrix.blockTriangular_inv_of_blockTriangular (PositivityTheory.Xgp.per_cell.up_tri _))
        (Matrix.isUnit_nonsing_inv_det _ hdw)
      convert this using 1
      rw [hw, ← Matrix.mul_assoc, hinvu, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdw, Matrix.mul_one]
    rw [hw, stepPot_unitary_mul hu, stepPot_mul_triangular hj hcell (PositivityTheory.Xgp.per_cell.up_tri _) hdw]
    ring
  · intro v
    have hz : HasFDerivAt (fun w => PositivityTheory.Xgp.per_cell.low (P w))
        (PositivityTheory.Xgp.per_cell.low.comp ((fderiv ℂ ψ (M z0)).comp (fderiv ℂ M z0))) z0 :=
      PositivityTheory.Xgp.per_cell.low.hasFDerivAt.comp z0
        (hψ'.differentiableAt.hasFDerivAt.comp z0 hMan.differentiableAt.hasFDerivAt)
    rw [hz.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    have hcomp : ∀ a b, fderiv ℂ M z0 v a b = fderiv ℂ (fun w => M w a b) z0 v := by
      intro a b
      have h : HasFDerivAt (fun w => M w a b)
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) b).comp
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin N → ℂ) a)).comp
              (fderiv ℂ M z0)) z0 :=
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) b).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin N → ℂ) a)).hasFDerivAt).comp z0
            hMan.differentiableAt.hasFDerivAt
      rw [h.fderiv]
      rfl
    have hent : ∀ a b, fderiv ℂ (fun w => M w a b) z0 v =
        ∑ c, u⁻¹ a c * fderiv ℂ (fun w => gc w c b) z0 v := by
      intro a b
      have h : HasFDerivAt (fun w => M w a b) (∑ c, u⁻¹ a c • fderiv ℂ (fun w => gc w c b) z0) z0 := by
        have := HasFDerivAt.sum (u := Finset.univ)
          (fun c _ => ((han c b).differentiableAt.hasFDerivAt).const_mul (u⁻¹ a c))
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
        simp [M, Matrix.mul_apply, Finset.sum_apply]
      rw [h.fderiv]
      simp
    have hy : Matrix.of (fderiv ℂ M z0 v) =
        u⁻¹ * Matrix.of fun a b => fderiv ℂ (fun w => gc w a b) z0 v := by
      ext a b
      rw [Matrix.of_apply, hcomp, hent, Matrix.mul_apply]
      rfl
    rw [hMz0]
    have hL := hψd (fderiv ℂ M z0 v)
    have hLL := PositivityTheory.Xgp.per_cell.LL_apply b0 (fderiv ℂ ψ (PositivityTheory.Xgp.per_cell.FF bf) (fderiv ℂ M z0 v))
    rw [hL, hy] at hLL
    rw [hgu, Matrix.mul_inv_rev, Matrix.mul_assoc, hLL]
    exact PositivityTheory.Xgp.per_cell.key b0 _ hb0 hb0U (PositivityTheory.Xgp.per_cell.up_tri _) _
end PositivityTheory.Xgp.per_diag.PerDiag
