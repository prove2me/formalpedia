-- Prove2me | solution 1 for SuperactivatedCheating.StateConversion.localValue_attained
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:03:23.276045+00:00
-- url     : https://prove2.me/submissions/8d064850-6aae-45ab-8e61-b213c8260f0d

import Mathlib
import Definitions.hex_fc.hex_3a.Def_SuperactivatedCheating_StateConversion_QuantumGames

namespace SuperactivatedCheating.StateConversion.AttC

open scoped Matrix ComplexConjugate ComplexOrder
open SuperactivatedCheating.StateConversion

variable {A B R a b : Type*} [Fintype A] [Fintype B] [Fintype R] [Fintype a] [Fintype b]
  [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq a] [DecidableEq b]

/-- Choi-like matrix of a Kraus family. -/
noncomputable def choi {K o i : Type*} [Fintype K] (E : K → Matrix o i ℂ) :
    Matrix (o × i) (o × i) ℂ :=
  Matrix.of fun x y => ∑ k, E k x.1 x.2 * conj (E k y.1 y.2)

theorem krausApply_tensor_formula {K L : Type*} [Fintype K] [Fintype L]
    (E : K → Matrix a A ℂ) (F : L → Matrix b B ℂ) (ρ : Matrix (A × B × R) (A × B × R) ℂ) :
    QAlgorithms.krausApply (fun jk : K × L => tensorKraus R (E jk.1) (F jk.2)) ρ =
      Matrix.of fun o o' => ∑ x, ∑ y, ρ x y * ((if o.2.2 = x.2.2 then 1 else 0) *
        (if o'.2.2 = y.2.2 then 1 else 0)) * (choi E (o.1, x.1) (o'.1, y.1) *
          choi F (o.2.1, x.2.1) (o'.2.1, y.2.1)) := by
  ext o o'
  simp only [QAlgorithms.krausApply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, tensorKraus, Matrix.of_apply, choi, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun t : K × L × A × B × R × A × B × R => (t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
        t.2.2.2.2.2.2.2, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.1, t.1)
      invFun := fun u : A × B × R × A × B × R × L × K => (u.2.2.2.2.2.2.2, u.2.2.2.2.2.2.1,
        u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, u.1, u.2.1, u.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ ?_
  intro t
  simp only [Equiv.coe_fn_mk, star_mul', apply_ite star, star_one, star_zero, Complex.star_def]
  split_ifs <;> ring


theorem outputState_eq_of_choi (ψ : A × B × R → ℂ) (S S' : LocalStrategy A B a b)
    (hE : choi S.E = choi S'.E) (hF : choi S.F = choi S'.F) :
    outputState ψ S = outputState ψ S' := by
  unfold outputState
  rw [krausApply_tensor_formula, krausApply_tensor_formula, hE, hF]

theorem sum_conjTranspose_mul_eq_of_choi {K K' o i : Type*} [Fintype K] [Fintype K'] [Fintype o]
    [Fintype i] (E : K → Matrix o i ℂ) (E' : K' → Matrix o i ℂ) (h : choi E = choi E') :
    ∑ k, (E k)ᴴ * E k = ∑ k, (E' k)ᴴ * E' k := by
  ext x y
  have key : ∀ (F : K → Matrix o i ℂ), (∑ k, (F k)ᴴ * F k) x y = ∑ u, choi F (u, y) (u, x) := by
    intro F
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, choi,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.star_def, mul_comm]
  have key' : ∀ (F : K' → Matrix o i ℂ), (∑ k, (F k)ᴴ * F k) x y = ∑ u, choi F (u, y) (u, x) := by
    intro F
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, choi,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.star_def, mul_comm]
  rw [key, key', h]

theorem isKraus_of_choi {K K' o i : Type*} [Fintype K] [Fintype K'] [Fintype o]
    [Fintype i] [DecidableEq i] (E : K → Matrix o i ℂ) (E' : K' → Matrix o i ℂ)
    (h : choi E = choi E') (hE : QAlgorithms.IsKrausFamily E) : QAlgorithms.IsKrausFamily E' := by
  unfold QAlgorithms.IsKrausFamily at *
  rw [← sum_conjTranspose_mul_eq_of_choi E E' h, hE]

theorem exists_choi_eq {K o i : Type*} [Fintype K] [Fintype o] [Fintype i] [DecidableEq o]
    [DecidableEq i] (E : K → Matrix o i ℂ) :
    ∃ E' : Fin (Fintype.card (o × i)) → Matrix o i ℂ, choi E' = choi E := by
  let M : Matrix (o × i) K ℂ := Matrix.of fun x k => E k x.1 x.2
  have hC : choi E = M * Mᴴ := by
    ext x y
    simp [choi, M, Matrix.mul_apply, Complex.star_def]
  have hpsd : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  have hH := hpsd.1
  let U : Matrix (o × i) (o × i) ℂ := (hH.eigenvectorUnitary : Matrix (o × i) (o × i) ℂ)
  let D : Matrix (o × i) (o × i) ℂ :=
    Matrix.diagonal fun t => (Real.sqrt (hH.eigenvalues t) : ℂ)
  let W : Matrix (o × i) (o × i) ℂ := U * D
  have hDD : D * Dᴴ = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext t
    have h0 : 0 ≤ hH.eigenvalues t := hpsd.eigenvalues_nonneg t
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Function.comp_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
    rfl
  have hW : W * Wᴴ = M * Mᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D, hDD]
    conv_rhs => rw [hs]
    simp only [U, Matrix.mul_assoc]
    rfl
  let e := Fintype.equivFin (o × i)
  refine ⟨fun t => Matrix.of fun u v => W (u, v) (e.symm t), ?_⟩
  rw [hC, ← hW]
  ext x y
  simp only [choi, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← e.symm.sum_comp]
  simp [Complex.star_def]


theorem isCompact_entry_ball {o i : Type*} [Fintype o] [Fintype i] :
    IsCompact {M : Matrix o i ℂ | ∀ u v, ‖M u v‖ ≤ 1} := by
  have h : IsCompact (Set.univ.pi fun _ : o => Set.univ.pi fun _ : i => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have e : (Set.univ.pi fun _ : o => Set.univ.pi fun _ : i => Metric.closedBall (0 : ℂ) 1) =
      {M : o → i → ℂ | ∀ u v, ‖M u v‖ ≤ 1} := by
    ext M; simp [Set.mem_pi]
  rw [e] at h
  exact h

theorem kraus_entry_le {K o i : Type*} [Fintype K] [Fintype o] [Fintype i] [DecidableEq i]
    (E : K → Matrix o i ℂ) (hE : QAlgorithms.IsKrausFamily E) (t : K) (u : o) (v : i) :
    ‖E t u v‖ ≤ 1 := by
  have h1 := congrFun (congrFun hE v) v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq]
    at h1
  have h2 : ∀ k w, star (E k w v) * E k w v = ((‖E k w v‖ ^ 2 : ℝ) : ℂ) := by
    intro k w
    rw [Complex.star_def, Complex.conj_mul']
    push_cast; ring
  simp only [h2] at h1
  have h3' : ((∑ k, ∑ w, ‖E k w v‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast at h1 ⊢; exact h1
  have h3 : ∑ k, ∑ w, ‖E k w v‖ ^ 2 = 1 := by exact_mod_cast h3'
  have h4 : ‖E t u v‖ ^ 2 ≤ ∑ k, ∑ w, ‖E k w v‖ ^ 2 := by
    calc ‖E t u v‖ ^ 2 ≤ ∑ w, ‖E t w v‖ ^ 2 :=
          Finset.single_le_sum (f := fun w => ‖E t w v‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ u)
      _ ≤ ∑ k, ∑ w, ‖E k w v‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ∑ w, ‖E k w v‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ t)
  have h5 := norm_nonneg (E t u v)
  nlinarith

/-- A rank-`card A` Kraus family: the replacement channel onto `|o0⟩`. -/
theorem exists_kraus (o i : Type*) [Fintype o] [Fintype i] [DecidableEq o] [DecidableEq i]
    (o0 : o) : ∃ E : Fin (Fintype.card (o × i)) → Matrix o i ℂ, QAlgorithms.IsKrausFamily E := by
  let E0 : i → Matrix o i ℂ := fun k => Matrix.of fun u v => if u = o0 ∧ v = k then 1 else 0
  have hE0 : QAlgorithms.IsKrausFamily E0 := by
    unfold QAlgorithms.IsKrausFamily
    ext x y
    simp only [E0, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    simp [ite_and, apply_ite star]
  obtain ⟨E1, hE1⟩ := exists_choi_eq E0
  exact ⟨E1, isKraus_of_choi E0 E1 hE1.symm hE0⟩

section attain

variable (A B R a b)

abbrev ParamSp := (Fin (Fintype.card (a × A)) → Matrix a A ℂ) × (Fin (Fintype.card (b × B)) → Matrix b B ℂ)

def krausSet : Set (ParamSp A B a b) :=
  {x | QAlgorithms.IsKrausFamily x.1 ∧ QAlgorithms.IsKrausFamily x.2}

variable {A B R a b}

def mkStrat (x : ParamSp A B a b) (hx : x ∈ krausSet A B a b) : LocalStrategy A B a b :=
  ⟨_, _, x.1, x.2, hx.1, hx.2⟩

noncomputable def valFn (G : QuantumGame A B R a b) (x : ParamSp A B a b) : ℝ :=
  (Matrix.trace (G.acc * QAlgorithms.krausApply
    (fun jk : Fin (Fintype.card (a × A)) × Fin (Fintype.card (b × B)) =>
      tensorKraus R (x.1 jk.1) (x.2 jk.2)) (pureState G.ψ))).re

theorem valFn_continuous (G : QuantumGame A B R a b) : Continuous (valFn G) := by
  unfold valFn
  simp only [krausApply_tensor_formula, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.of_apply, choi]
  fun_prop

theorem krausSet_isCompact : IsCompact (krausSet A B a b) := by
  have hK : IsCompact (((Set.univ.pi fun _ => {M : Matrix a A ℂ | ∀ u v, ‖M u v‖ ≤ 1}) ×ˢ
      (Set.univ.pi fun _ => {M : Matrix b B ℂ | ∀ u v, ‖M u v‖ ≤ 1})) : Set (ParamSp A B a b)) :=
    (isCompact_univ_pi fun _ => isCompact_entry_ball).prod
      (isCompact_univ_pi fun _ => isCompact_entry_ball)
  refine hK.of_isClosed_subset ?_ ?_
  · refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
    · exact continuous_finsetSum _ fun t _ =>
        ((continuous_apply t).comp continuous_fst).matrix_conjTranspose.matrix_mul
          ((continuous_apply t).comp continuous_fst)
    · exact continuous_finsetSum _ fun t _ =>
        ((continuous_apply t).comp continuous_snd).matrix_conjTranspose.matrix_mul
          ((continuous_apply t).comp continuous_snd)
  · rintro x ⟨h1, h2⟩
    exact ⟨fun t _ => fun u v => kraus_entry_le _ h1 t u v,
      fun t _ => fun u v => kraus_entry_le _ h2 t u v⟩

theorem attained (G : QuantumGame A B R a b) (hG : IsQuantumGame G) :
    ∃ S : LocalStrategy A B a b,
      (∀ S' : LocalStrategy A B a b, winProb G S' ≤ winProb G S) ∧
        winProb G S = localValue G := by
  obtain ⟨-, -, -, ⟨o0⟩, ⟨p0⟩⟩ := hG
  obtain ⟨E1, hE1⟩ := exists_kraus a A o0
  obtain ⟨F1, hF1⟩ := exists_kraus b B p0
  have hne : (krausSet A B a b).Nonempty := ⟨(E1, F1), hE1, hF1⟩
  obtain ⟨x0, hx0, hmax⟩ := krausSet_isCompact.exists_isMaxOn hne (valFn_continuous G).continuousOn
  have hle : ∀ S' : LocalStrategy A B a b, winProb G S' ≤ winProb G (mkStrat x0 hx0) := by
    intro S'
    obtain ⟨E', hE'⟩ := exists_choi_eq S'.E
    obtain ⟨F', hF'⟩ := exists_choi_eq S'.F
    have hx : ((E', F') : ParamSp A B a b) ∈ krausSet A B a b :=
      ⟨isKraus_of_choi _ _ hE'.symm S'.isKraus_E, isKraus_of_choi _ _ hF'.symm S'.isKraus_F⟩
    have heq : winProb G S' = valFn G (E', F') := by
      show winProb G S' = winProb G (mkStrat (E', F') hx)
      unfold winProb
      rw [outputState_eq_of_choi G.ψ S' (mkStrat (E', F') hx) hE'.symm hF'.symm]
    rw [heq]
    exact hmax hx
  refine ⟨mkStrat x0 hx0, hle, ?_⟩
  have hgr : IsGreatest (Set.range fun S : LocalStrategy A B a b => winProb G S)
      (winProb G (mkStrat x0 hx0)) := ⟨⟨_, rfl⟩, by rintro _ ⟨S, rfl⟩; exact hle S⟩
  exact hgr.csSup_eq.symm

end attain

end SuperactivatedCheating.StateConversion.AttC

open SuperactivatedCheating.StateConversion in
theorem solution {A B R a b : Type*} [Fintype A] [Fintype B] [Fintype R]
    [Fintype a] [Fintype b] [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq a]
    [DecidableEq b] (G : QuantumGame A B R a b) (hG : IsQuantumGame G) :
    ∃ S : LocalStrategy A B a b,
      (∀ S' : LocalStrategy A B a b, winProb G S' ≤ winProb G S) ∧
        winProb G S = localValue G :=
  SuperactivatedCheating.StateConversion.AttC.attained G hG
