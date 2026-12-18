-- Prove2me | solution 1 for SuperaddPerm.theorem_4_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:36:44.230658+00:00
-- url     : https://prove2.me/submissions/d36904fb-17a2-4426-9db8-9599a232e315
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_4c.hex_c7.Thm_SuperaddPerm_lemma_4_2

set_option autoImplicit false

open SuperaddPerm
open Matrix
open scoped InnerProductSpace

namespace W3T48

section Adj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma ampOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (T : H →L[ℂ] H)
    (x : PiLp 2 (fun _ : ι => H)) (a : ι) :
    (ampOp A T x) a = ∑ b, A a b • T (x b) := by
  simp [ampOp, Finset.sum_apply, Pi.single_apply]

lemma inner_ampOp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (T : H →L[ℂ] H)
    (x y : PiLp 2 (fun _ : ι => H)) :
    ⟪ampOp A T x, y⟫_ℂ = ⟪x, ampOp Aᴴ (ContinuousLinearMap.adjoint T) y⟫_ℂ := by
  simp only [PiLp.inner_apply, ampOp_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp

lemma star_ampOp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (T : H →L[ℂ] H) :
    star (ampOp A T) = ampOp Aᴴ (star T) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [inner_ampOp]
  simp

lemma star_list_prod' {R : Type*} [Monoid R] [StarMul R] (l : List R) :
    star l.prod = (l.map star).reverse.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_cons, star_mul, ih]

lemma star_wordOp {Θ : Type*} [DecidableEq Θ] (W : Θ → H →L[ℂ] H) (w : FreeGroup Θ) :
    star (wordOp W w) = wordOp W w⁻¹ := by
  unfold wordOp
  rw [star_list_prod', FreeGroup.toWord_inv, FreeGroup.invRev]
  simp only [List.map_reverse, List.map_map]
  congr 2
  apply List.map_congr_left
  intro p _
  rcases p with ⟨θ, b⟩
  cases b <;> simp

lemma isSelfAdjoint_eval {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ]
    (p : GPoly ι Θ) (hp : p.IsSelfAdjoint) (W : Θ → H →L[ℂ] H) :
    IsSelfAdjoint (p.eval W) := by
  unfold IsSelfAdjoint GPoly.eval
  erw [star_sum]
  simp only [star_ampOp, star_wordOp]
  refine Finset.sum_nbij' (fun w => w⁻¹) (fun w => w⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finsupp.mem_support_iff] at hw ⊢
    rw [hp w]
    intro h
    apply hw
    have := congrArg Matrix.conjTranspose h
    simpa using this
  · intro w hw
    simp only [Finsupp.mem_support_iff] at hw ⊢
    rw [hp w]
    intro h
    apply hw
    have := congrArg Matrix.conjTranspose h
    simpa using this
  · intro w _; simp
  · intro w _; simp
  · intro w _
    rw [← hp w]

end Adj


section Reidx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Reindex the coefficient matrices of a group polynomial along `e : ι ≃ κ`. -/
noncomputable def reidx {ι κ Θ : Type*} (e : ι ≃ κ) (p : GPoly ι Θ) : GPoly κ Θ :=
  Finsupp.mapRange (fun B => Matrix.reindex e e B) (by simp) p

lemma reidx_apply {ι κ Θ : Type*} (e : ι ≃ κ) (p : GPoly ι Θ) (w : FreeGroup Θ) :
    reidx e p w = Matrix.reindex e e (p w) := by
  simp [reidx]

lemma reidx_support {ι κ Θ : Type*} (e : ι ≃ κ) (p : GPoly ι Θ) :
    (reidx e p).support = p.support := by
  ext w
  simp only [Finsupp.mem_support_iff, reidx_apply, ne_eq]
  constructor
  · intro h h'; apply h; rw [h']; simp
  · intro h h'; apply h
    have := congrArg (Matrix.reindex e e).symm h'
    simpa using this

/-- The isometric reindexing `ℓ²(ι; H) ≃ ℓ²(κ; H)`. -/
noncomputable def piE {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    PiLp 2 (fun _ : ι => H) ≃L[ℂ] PiLp 2 (fun _ : κ => H) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ H e).toContinuousLinearEquiv

omit [CompleteSpace H] in
lemma ampOp_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (B : Matrix ι ι ℂ) (T : H →L[ℂ] H) :
    ampOp (Matrix.reindex e e B) T = (piE (H := H) e).conjContinuousAlgEquiv (ampOp B T) := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
  simp only [piE, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_apply, ampOp_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [Equiv.piCongrLeft'_apply]
  change _ = (ampOp B T _) (e.symm a)
  rw [ampOp_apply, ← LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Equiv.piCongrLeft'_apply]

lemma eval_reidx {ι κ Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq Θ] (e : ι ≃ κ) (p : GPoly ι Θ) (W : Θ → H →L[ℂ] H) :
    (reidx e p).eval W = (piE (H := H) e).conjContinuousAlgEquiv (p.eval W) := by
  unfold GPoly.eval
  rw [reidx_support, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [reidx_apply, ampOp_reindex]

lemma spectrum_reidx {ι κ Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq Θ] (e : ι ≃ κ) (p : GPoly ι Θ) (W : Θ → H →L[ℂ] H) :
    spectrum ℝ ((reidx e p).eval W) = spectrum ℝ (p.eval W) := by
  rw [eval_reidx]
  exact AlgEquiv.spectrum_eq
    (((piE (H := H) e).conjContinuousAlgEquiv.toAlgEquiv).restrictScalars ℝ) (p.eval W)

lemma frob_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (B : Matrix ι ι ℂ) :
    frob (Matrix.reindex e e B) = frob B := by
  unfold frob
  congr 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  simp

lemma isSelfAdjoint_reidx {ι κ Θ : Type*} [DecidableEq Θ] (e : ι ≃ κ) (p : GPoly ι Θ)
    (hp : p.IsSelfAdjoint) : (reidx e p).IsSelfAdjoint := by
  intro w
  rw [reidx_apply, reidx_apply, hp w]
  simp [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]

lemma degree_reidx {ι κ Θ : Type*} [DecidableEq Θ] (e : ι ≃ κ) (p : GPoly ι Θ) :
    (reidx e p).degree = p.degree := by
  unfold GPoly.degree
  rw [reidx_support]

end Reidx

section PA

variable {k m ℓ : ℕ}

lemma pA_apply (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (w : FreeGroup (Theta k m)) :
    pA q R A w = ∑ ξ, ∑ η,
      if (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w then Ccoef q R ξ η A else 0 := by
  simp [pA, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma Ahat_conjTranspose (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    (Ahat m ℓ A)ᴴ = Ahat m ℓ A := by
  ext x y
  simp only [Ahat, conjTranspose_apply]
  by_cases h : x.2 = y.2
  · rw [if_pos h.symm, if_pos h]
    have := congrFun (congrFun hA x.1) y.1
    rw [conjTranspose_apply] at this
    exact this
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma Ccoef_swap (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (ξ η : Theta k m)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    Ccoef q R η ξ A = (Ccoef q R ξ η A)ᴴ := by
  ext g g'
  simp only [Ccoef, conjTranspose_apply]
  have h : ((Vmat R ξ)ᴴ * Ahat m ℓ A * Vmat R η)ᴴ = (Vmat R η)ᴴ * Ahat m ℓ A * Vmat R ξ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Ahat_conjTranspose A hA, Matrix.mul_assoc]
  rw [← h, conjTranspose_apply]

lemma pA_selfAdjoint (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) : (pA q R A).IsSelfAdjoint := by
  intro w
  rw [pA_apply, pA_apply, conjTranspose_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hiff : (FreeGroup.of η)⁻¹ * FreeGroup.of ξ = w⁻¹ ↔
      (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w := by
    constructor
    · intro h
      have := congrArg (fun x => x⁻¹) h
      simpa [_root_.mul_inv_rev] using this
    · intro h
      rw [← h]
      simp [_root_.mul_inv_rev]
  by_cases h : (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w
  · rw [if_pos (hiff.2 h), if_pos h, Ccoef_swap q R ξ η A hA]
  · rw [if_neg (mt hiff.1 h), if_neg h, conjTranspose_zero]

lemma pA_degree (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) : (pA q R A).degree ≤ 2 := by
  unfold GPoly.degree
  apply Finset.sup_le
  intro w hw
  rw [Finsupp.mem_support_iff, pA_apply] at hw
  have hex : ∃ ξ η, (if (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w then Ccoef q R ξ η A
      else 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw
    exact Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun η _ => hcon ξ η
  obtain ⟨ξ, η, hne⟩ := hex
  by_cases h : (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w
  · rw [← h]
    calc FreeGroup.norm ((FreeGroup.of ξ)⁻¹ * FreeGroup.of η)
        ≤ FreeGroup.norm (FreeGroup.of ξ)⁻¹ + FreeGroup.norm (FreeGroup.of η) :=
          FreeGroup.norm_mul_le _ _
      _ = 2 := by rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of, FreeGroup.norm_of]
  · rw [if_neg h] at hne
    exact absurd rfl hne

end PA

section Aux

/-- `Gidx k m q ℓ ≃ [k] × [k] × [q] × [m] × [ℓ]`. -/
def gEquiv (k m q ℓ : ℕ) (hqm : q ≤ m) :
    Gidx k m q ℓ ≃ Fin k × Fin k × Fin q × Fin m × Fin ℓ where
  toFun x := (x.1.1, x.1.2.1, ⟨x.1.2.2.1.val, x.2⟩, x.1.2.2.2.1, x.1.2.2.2.2)
  invFun y := ⟨(y.1, y.2.1, Fin.castLE hqm y.2.2.1, y.2.2.2.1, y.2.2.2.2), by
    show (Fin.castLE hqm y.2.2.1).val < q
    simp⟩
  left_inv x := by
    rcases x with ⟨⟨a, b, c, d, e⟩, h⟩
    apply Subtype.ext
    simp [Fin.ext_iff]
  right_inv y := by
    rcases y with ⟨a, b, c, d, e⟩
    simp [Fin.ext_iff]

lemma card_Gidx (k m q ℓ : ℕ) (hqm : q ≤ m) :
    Fintype.card (Gidx k m q ℓ) = k ^ 2 * q * m * ℓ := by
  rw [Fintype.card_congr (gEquiv k m q ℓ hqm)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

lemma ell_pos {k m ℓ : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (hR : IsPhaseFamily R) : 1 ≤ ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · subst h
    have := hR.2 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩)
      (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩)
    simp [ntr] at this
  · exact h

lemma onesVec_ne_zero (N : ℕ) (hN : 1 ≤ N) : StrongConv.onesVec N ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℂ (Fin N) => v ⟨0, by omega⟩) h
  simp [StrongConv.onesVec] at this

lemma onesPerp_nontrivial (N : ℕ) (hN : 2 ≤ N) : Nontrivial (StrongConv.OnesPerp N) := by
  haveI : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = (N - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace, Fintype.card_fin]; omega⟩
  have h := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℂ) (n := N - 1)
    (onesVec_ne_zero N (by omega))
  apply Module.nontrivial_of_finrank_pos (R := ℂ)
  rw [StrongConv.OnesPerp, h]
  omega

lemma l2_nontrivial (G : Type*) [DecidableEq G] [Group G] : Nontrivial (L2G G) := by
  refine ⟨⟨deltaG (1 : G), 0, ?_⟩⟩
  intro h
  have := congrArg (fun f : L2G G => f 1) h
  simp [deltaG] at this

lemma piLp_nontrivial {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [Nontrivial E] : Nontrivial (PiLp 2 (fun _ : ι => E)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  refine ⟨⟨WithLp.toLp 2 (fun _ => x), 0, ?_⟩⟩
  intro h
  have := congrArg (fun v : PiLp 2 (fun _ : ι => E) => v i) h
  simp at this
  exact hx this

lemma spec_nonempty_bdd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    (spectrum ℝ T).Nonempty ∧ Bornology.IsBounded (spectrum ℝ T) := by
  refine ⟨ContinuousFunctionalCalculus.spectrum_nonempty T hT, ?_⟩
  exact (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) T).isBounded

lemma sSup_le_sSup_add_hd {s t : Set ℝ} (hs : s.Nonempty) (ht : t.Nonempty) (htb : BddAbove t)
    (fin : Metric.hausdorffEDist s t ≠ ⊤) : sSup s ≤ sSup t + Metric.hausdorffDist s t := by
  apply csSup_le hs
  intro x hx
  have h1 : Metric.infDist x t ≤ Metric.hausdorffDist s t :=
    Metric.infDist_le_hausdorffDist_of_mem hx fin
  have h2 : x - sSup t ≤ Metric.infDist x t := by
    rw [Metric.le_infDist ht]
    intro y hy
    have : y ≤ sSup t := le_csSup htb hy
    rw [Real.dist_eq]
    calc x - sSup t ≤ x - y := by linarith
      _ ≤ |x - y| := le_abs_self _
  linarith

lemma abs_sSup_sub_le {s t : Set ℝ} (hs : s.Nonempty) (ht : t.Nonempty)
    (hsb : Bornology.IsBounded s) (htb : Bornology.IsBounded t) {δ : ℝ}
    (h : Metric.hausdorffDist s t ≤ δ) : |sSup s - sSup t| ≤ δ := by
  have fin : Metric.hausdorffEDist s t ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht hsb htb
  have fin' : Metric.hausdorffEDist t s ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm]; exact fin
  have a1 := sSup_le_sSup_add_hd hs ht htb.bddAbove fin
  have a2 := sSup_le_sSup_add_hd ht hs hsb.bddAbove fin'
  rw [Metric.hausdorffDist_comm] at a2
  rw [abs_le]
  constructor <;> linarith

end Aux

end W3T48

/-- Theorem 4.8 (Deterministic permutations), arXiv:2608.25961v2, pp. 24-25. -/
theorem solution (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R)
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 2 ≤ N) (σ : Theta k m → Equiv.Perm (Fin N))
    (hσ : SpectralApprox (k ^ 2 * q * m * ℓ) 2 (((k ^ 2 * m ^ 2 : ℕ) : ℝ) * Real.sqrt ℓ) δ σ) :
    supErrN q R σ ≤ δ ∧ errN q R σ ≤ δ := by
  obtain ⟨h1, h2, h3⟩ := lemma_4_2 k m q ℓ hk hm hq hqm R hR
  have hℓ : 1 ≤ ℓ := W3T48.ell_pos (by omega) (by omega) R hR
  have key : ∀ A ∈ unitBallSA k,
      |lamMaxN q R σ (GammaN q R σ A) - supportFn (Kbody k ((q : ℝ) / m)) A| ≤ δ := by
    intro A hA
    obtain ⟨hAh, hAn⟩ := hA
    rw [h1 N hN σ A hAh, h2 A hAh]
    have hpsa := W3T48.pA_selfAdjoint q R A hAh
    have hcard := W3T48.card_Gidx k m q ℓ hqm.le
    let e : Gidx k m q ℓ ≃ Fin (k ^ 2 * q * m * ℓ) := Fintype.equivFinOfCardEq hcard
    have hsa : (W3T48.reidx e (pA q R A)).IsSelfAdjoint :=
      W3T48.isSelfAdjoint_reidx e (pA q R A) hpsa
    have hdeg : (W3T48.reidx e (pA q R A)).degree ≤ 2 := by
      rw [W3T48.degree_reidx]; exact W3T48.pA_degree q R A
    have hfrob : ∀ w, frob (W3T48.reidx e (pA q R A) w) ≤
        ((k ^ 2 * m ^ 2 : ℕ) : ℝ) * Real.sqrt ℓ := by
      intro w
      rw [W3T48.reidx_apply, W3T48.frob_reindex]
      exact h3 A hAh hAn w
    have hr : 1 ≤ k ^ 2 * q * m * ℓ := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow 2 k (by omega)) hq)
        (show 1 ≤ m by omega)) hℓ
      simpa using this
    have hH := hσ (k ^ 2 * q * m * ℓ) hr le_rfl (W3T48.reidx e (pA q R A)) hsa hdeg hfrob
    have e1 := W3T48.spectrum_reidx e (pA q R A) (Utuple σ)
    have e2 := W3T48.spectrum_reidx e (pA q R A) (Ltuple (Theta k m))
    rw [e1] at hH
    erw [e2] at hH
    haveI : Nonempty (Gidx k m q ℓ) :=
      ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), by
        show (0 : ℕ) < q
        omega⟩⟩
    haveI := W3T48.onesPerp_nontrivial N hN
    haveI := W3T48.l2_nontrivial (FreeGroup (Theta k m))
    haveI : Nontrivial (PiLp 2 (fun _ : Gidx k m q ℓ => StrongConv.OnesPerp N)) :=
      W3T48.piLp_nontrivial
    haveI : Nontrivial (PiLp 2 (fun _ : Gidx k m q ℓ => L2G (FreeGroup (Theta k m)))) :=
      W3T48.piLp_nontrivial
    obtain ⟨hU1, hU2⟩ := W3T48.spec_nonempty_bdd _
      (W3T48.isSelfAdjoint_eval (pA q R A) hpsa (Utuple σ))
    obtain ⟨hL1, hL2⟩ := W3T48.spec_nonempty_bdd _
      (W3T48.isSelfAdjoint_eval (pA q R A) hpsa (Ltuple (Theta k m)))
    exact W3T48.abs_sSup_sub_le hU1 hL1 hU2 hL2 hH
  have hne : (unitBallSA k).Nonempty := ⟨0, by simp [unitBallSA, opNorm]⟩
  constructor
  · apply csSup_le (hne.image _)
    rintro _ ⟨A, hA, rfl⟩
    exact key A hA
  · apply csSup_le (hne.image _)
    rintro _ ⟨A, hA, rfl⟩
    exact (le_abs_self _).trans (key A hA)
