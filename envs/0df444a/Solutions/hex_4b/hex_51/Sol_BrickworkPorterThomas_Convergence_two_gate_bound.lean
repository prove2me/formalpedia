-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.two_gate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:51.318501+00:00
-- url     : https://prove2.me/submissions/b9b4367b-13ff-40e7-9b07-55d751469662

import Theorems.hex_43.hex_58.Thm_BrickworkPorterThomas_Convergence_haar_mass_law
open MeasureTheory BrickworkPorterThomas.Convergence
open scoped ComplexConjugate
namespace BPT_F7
lemma rot {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℂ)
    (horth : ∀ i j, i ≠ j → ∑ a, conj (f i a) * f j a = 0) (t2 : ι) (ht2 : f t2 = 0) :
    ∃ W : SU ι, ∀ i a, f i a = (Real.sqrt (∑ a, ‖f i a‖ ^ 2) : ℂ) * W.val a i := by
  classical
  let E := EuclideanSpace ℂ ι
  let fE : ι → E := fun i => WithLp.toLp 2 (f i)
  let vE : ι → E := fun i => ((‖fE i‖ : ℂ)⁻¹) • fE i
  have hnorm : ∀ i, ‖fE i‖ = Real.sqrt (∑ a, ‖f i a‖ ^ 2) := by
    intro i; rw [EuclideanSpace.norm_eq]
  have hinner : ∀ i j, inner ℂ (fE i) (fE j) = ∑ a, conj (f i a) * f j a := by
    intro i j
    simp only [fE, PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  let s : Set ι := {i | f i ≠ 0}
  have hfE0 : ∀ i, fE i = 0 ↔ f i = 0 := by
    intro i; constructor
    · intro h; have := congrArg WithLp.ofLp h; simpa [fE] using this
    · intro h; simp [fE, h]
  have hon : Orthonormal ℂ (s.restrict vE) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : fE i ≠ 0 := fun h => hi ((hfE0 i).1 h)
    have hni : (‖fE i‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hi')
    change inner ℂ (vE i) (vE j) = if (⟨i, hi⟩ : s) = ⟨j, hj⟩ then 1 else 0
    simp only [vE, inner_smul_left, inner_smul_right, Subtype.mk.injEq]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
      simp only [map_inv₀, Complex.conj_ofReal]
      field_simp
      norm_cast
    · rw [if_neg hij, hinner, horth i j hij]; simp
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  let W0 : Matrix ι ι ℂ := fun a j => (b j) a
  have hW0 : W0 ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [PiLp.inner_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    show star ((b i).ofLp a) * (b j).ofLp a = _
    rw [RCLike.inner_apply, mul_comm]; rfl
  have hcol : ∀ i a, f i a = (Real.sqrt (∑ a, ‖f i a‖ ^ 2) : ℂ) * W0 a i := by
    intro i a
    by_cases hi : f i = 0
    · simp [hi]
    · have hbi : b i = vE i := hb i hi
      have hi' : fE i ≠ 0 := fun h => hi ((hfE0 i).1 h)
      have hni : (‖fE i‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hi')
      simp only [W0, hbi, vE, ← hnorm]
      change f i a = (‖fE i‖ : ℂ) * ((‖fE i‖ : ℂ)⁻¹ * f i a)
      rw [← mul_assoc, mul_inv_cancel₀ hni, one_mul]
  set d0 := W0.det with hd0
  have hd0n : star d0 * d0 = 1 := by
    have := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp hW0)
    rwa [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at this
  let v : ι → ℂ := fun j => if j = t2 then star d0 else 1
  let D : Matrix ι ι ℂ := Matrix.diagonal v
  have hv : ∀ j, star (v j) * v j = 1 := by
    intro j
    by_cases h : j = t2
    · simp only [v, h, if_true, star_star]; rw [mul_comm]; exact hd0n
    · simp [v, h]
  have hD : D ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [D, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
    split_ifs with hij
    · subst hij; exact hv i
    · rfl
  refine ⟨⟨W0 * D, ?_⟩, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Submonoid.mul_mem _ hW0 hD, ?_⟩
    rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_single t2]
    · simp only [v, if_true]; rw [← hd0, mul_comm]; exact hd0n
    · intro j _ hj; simp [v, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i a
    by_cases hit : i = t2
    · subst hit; simp [ht2]
    · simp only [Matrix.mul_diagonal, D, v, if_neg hit, mul_one]
      exact hcol i a
instance sc_mat (ι : Type) [Fintype ι] : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
instance sc_su (ι : Type) [Fintype ι] [DecidableEq ι] : SecondCountableTopology (SU ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance haar_prob (ι : Type) [Fintype ι] [DecidableEq ι] : IsProbabilityMeasure (haarSU ι) :=
  ⟨Measure.haarMeasure_self⟩
instance haar_isHaar (ι : Type) [Fintype ι] [DecidableEq ι] : (haarSU ι).IsHaarMeasure := by
  unfold haarSU; infer_instance
instance haar_rinv (ι : Type) [Fintype ι] [DecidableEq ι] : Measure.IsMulRightInvariant (haarSU ι) := by
  constructor
  intro g
  set μ := haarSU ι
  have hmeas : Measurable (fun x : SU ι => x * g) := measurable_mul_const g
  haveI : IsProbabilityMeasure (μ.map (fun x => x * g)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  haveI : Measure.IsMulLeftInvariant (μ.map (fun x => x * g)) := ⟨fun h => by
    rw [Measure.map_map (measurable_const_mul h) hmeas]
    have : (fun x : SU ι => h * x) ∘ (fun x => x * g) = (fun x => x * g) ∘ (fun x => h * x) := by
      funext x; simp [mul_assoc]
    rw [this, ← Measure.map_map hmeas (measurable_const_mul h), map_mul_left_eq_self]⟩
  have hc := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (fun x => x * g)) μ
  have h1 := congrArg (fun ν : Measure (SU ι) => ν Set.univ) hc
  simp only [measure_univ, Measure.smul_apply] at h1
  have h2 : Measure.haarScalarFactor (μ.map (fun x => x * g)) μ = 1 := by
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  rw [hc, h2, one_smul]
noncomputable def nrm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ a, ‖v a‖ ^ 2
lemma nrm_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ nrm v :=
  Finset.sum_nonneg fun _ _ => by positivity
lemma nrm_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) : nrm (U.mulVec v) = nrm v := by
  have key : ∀ w : ι → ℂ, ((nrm w : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    simp only [nrm, dotProduct, Pi.star_apply]; push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.conj_mul']; rfl
  have h : star (U.mulVec v) ⬝ᵥ U.mulVec v = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.vecMul_one]
  exact_mod_cast (key _).trans (h.trans (key v).symm)
lemma nrm_smul {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : nrm (c • v) = ‖c‖ ^ 2 * nrm v := by
  simp only [nrm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
lemma sum_bits1 {M : Type} [AddCommMonoid M] (f : Bits 1 → M) :
    ∑ γ, f γ = ∑ c : Fin 2, f (fun _ => c) :=
  (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun γ => by
    congr 1; funext i; rw [Subsingleton.elim i default]; rfl))
lemma sum_bits2 {M : Type} [AddCommMonoid M] (f : Bits 2 → M) :
    ∑ y, f y = ∑ a : Fin 2, ∑ b : Fin 2, f ![a, b] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 2) _ _ fun y => ?_
  congr 1; funext i; fin_cases i <;> rfl
lemma sum_bits3 {M : Type} [AddCommMonoid M] (f : Bits 3 → M) :
    ∑ y, f y = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_bits2]
  rfl
end BPT_F7
namespace BPT_F7
lemma liftGate_cont {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Continuous fun G : QMat 2 => liftGate e G := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  unfold liftGate
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
lemma integrable_bdd {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (φ : ℝ → ℝ) (hm : Measurable φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) (f : α → ℝ)
    (hf : Measurable f) : Integrable (fun a => φ (f a)) μ :=
  Integrable.of_bound (hm.comp hf).aestronglyMeasurable C
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hC _)
noncomputable def Zf (v : Bits 1 → ℂ) (u : Bits 2 → ℂ) : ℝ :=
  ∑ b1 : Fin 2, ‖∑ γ : Bits 1, u ![b1, γ 0] * v γ‖ ^ 2
def Tset : Finset (Bits 2) := Finset.univ.filter fun y => y 1 = 0
lemma Tset_card : Tset.card = 2 := by decide
lemma sum_Tset {M : Type} [AddCommMonoid M] (g : Bits 2 → M) :
    ∑ y ∈ Tset, g y = ∑ b1 : Fin 2, g ![b1, 0] := by
  unfold Tset
  rw [Finset.sum_filter, sum_bits2]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp
lemma cont_mass (u : Bits 2 → ℂ) :
    Continuous fun G : SU (Bits 2) => ∑ y ∈ Tset, ‖(G.val.mulVec u) y‖ ^ 2 :=
  continuous_finsetSum _ fun y _ =>
    ((continuous_apply y).comp (continuous_subtype_val.matrix_mulVec continuous_const)).norm.pow 2
lemma mass_beta (u : Bits 2 → ℂ) (hu : nrm u = 1) (F : ℝ → ℝ) (hF : Measurable F) :
    ∫ G, F (∑ y ∈ Tset, ‖(G.val.mulVec u) y‖ ^ 2) ∂haarSU (Bits 2) =
      ∫ x, F x ∂ProbabilityTheory.betaMeasure 2 2 := by
  have h := (haar_mass_law 2 u hu Tset (by rw [Tset_card]; norm_num)
    (by rw [Tset_card]; norm_num)).1
  rw [Tset_card] at h
  norm_num at h
  rw [← h, integral_map (cont_mass u).measurable.aemeasurable hF.aestronglyMeasurable]
lemma zf_rot (v : Bits 1 → ℂ) (hv : nrm v = 1) :
    ∃ W : SU (Bits 2), ∀ u, Zf v u = ∑ y ∈ Tset, ‖(W.val.mulVec u) y‖ ^ 2 := by
  classical
  let F : Bits 2 → Bits 2 → ℂ := fun i a =>
    if i 1 = 0 then (if a 0 = i 0 then conj (v (fun _ => a 1)) else 0) else 0
  have horth : ∀ i j, i ≠ j → ∑ a, conj (F i a) * F j a = 0 := by
    intro i j hij
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [F]
    by_cases hi : i 1 = 0
    · by_cases hj : j 1 = 0
      · have h0 : i 0 ≠ j 0 := by
          intro h; apply hij; funext q; fin_cases q
          · exact h
          · simp [hi, hj]
        by_cases ha : a 0 = i 0
        · have : a 0 ≠ j 0 := by rw [ha]; exact h0
          rw [if_pos hi, if_pos hj, if_neg this, mul_zero]
        · simp [hi, hj, ha]
      · simp [hj]
    · simp [hi]
  obtain ⟨W0, hW0⟩ := rot F horth ![0, 1] (by funext a; simp [F])
  have hn : ∀ i, i 1 = 0 → Real.sqrt (∑ a, ‖F i a‖ ^ 2) = 1 := by
    intro i hi
    rw [Real.sqrt_eq_one]
    rw [sum_bits2]
    have hF : ∀ a b : Fin 2, ‖F i ![a, b]‖ ^ 2 = if a = i 0 then ‖v fun _ => b‖ ^ 2 else 0 := by
      intro a b
      simp only [F, if_pos hi]
      by_cases hab : a = i 0
      · rw [if_pos (by simpa using hab), if_pos hab]; simp
      · rw [if_neg (by simpa using hab), if_neg hab]; simp
    simp only [hF]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hv, nrm, sum_bits1]
  refine ⟨W0⁻¹, fun u => ?_⟩
  rw [sum_Tset, Zf]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  congr 2
  have hval : (W0⁻¹ : SU (Bits 2)).val = star W0.val := rfl
  rw [hval, Matrix.mulVec, dotProduct, sum_bits2, sum_bits1]
  have hcol : ∀ a : Bits 2, W0.val a ![b1, 0] = F ![b1, 0] a := by
    intro a
    rw [hW0 ![b1, 0] a, hn _ (by simp)]; simp
  simp only [Matrix.star_apply, hcol, F]
  simp only [Matrix.cons_val_one, Matrix.head_cons, if_true, Matrix.cons_val_zero]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases b1 <;> simp [mul_comm]
end BPT_F7
namespace BPT_F7
lemma range23 (q : Fin 3) : q ∉ Set.range pair23 ↔ q = 0 := by
  constructor
  · intro h; by_contra hq
    apply h
    fin_cases q
    · exact absurd rfl hq
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro rfl ⟨i, hi⟩
    fin_cases i <;> revert hi <;> decide
lemma range12 (q : Fin 3) : q ∉ Set.range pair12 ↔ q = 2 := by
  constructor
  · intro h; by_contra hq
    apply h
    fin_cases q
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact absurd rfl hq
  · rintro rfl ⟨i, hi⟩
    fin_cases i <;> revert hi <;> decide
lemma lift23_entry (G : QMat 2) (a b c a' b' c' : Fin 2) :
    liftGate pair23 G ![a, b, c] ![a', b', c'] = if a = a' then G ![b, c] ![b', c'] else 0 := by
  unfold liftGate
  have hc : (∀ q, q ∉ Set.range pair23 → (![a, b, c] : Bits 3) q = ![a', b', c'] q) ↔ a = a' := by
    constructor
    · intro h; exact h 0 ((range23 0).2 rfl)
    · intro h q hq; rw [(range23 q).1 hq]; simpa using h
  have e1 : (![a, b, c] : Bits 3) ∘ pair23 = ![b, c] := by funext i; fin_cases i <;> rfl
  have e2 : (![a', b', c'] : Bits 3) ∘ pair23 = ![b', c'] := by funext i; fin_cases i <;> rfl
  by_cases h : a = a'
  · rw [if_pos (hc.2 h), if_pos h, e1, e2]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]
lemma lift12_entry (G : QMat 2) (a b c a' b' c' : Fin 2) :
    liftGate pair12 G ![a, b, c] ![a', b', c'] = if c = c' then G ![a, b] ![a', b'] else 0 := by
  unfold liftGate
  have hc : (∀ q, q ∉ Set.range pair12 → (![a, b, c] : Bits 3) q = ![a', b', c'] q) ↔ c = c' := by
    constructor
    · intro h; exact h 2 ((range12 2).2 rfl)
    · intro h q hq; rw [(range12 q).1 hq]; simpa using h
  have e1 : (![a, b, c] : Bits 3) ∘ pair12 = ![a, b] := by funext i; fin_cases i <;> rfl
  have e2 : (![a', b', c'] : Bits 3) ∘ pair12 = ![a', b'] := by funext i; fin_cases i <;> rfl
  by_cases h : c = c'
  · rw [if_pos (hc.2 h), if_pos h, e1, e2]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]
lemma lift23_apply (G : QMat 2) (ψ : Bits 3 → ℂ) (a b c : Fin 2) :
    (liftGate pair23 G).mulVec ψ ![a, b, c] = ∑ w : Bits 2, G ![b, c] w * ψ ![a, w 0, w 1] := by
  rw [Matrix.mulVec, dotProduct, sum_bits3, sum_bits2]
  simp only [lift23_entry, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp
lemma lift12_apply (G : QMat 2) (ψ : Bits 3 → ℂ) (a b c : Fin 2) :
    (liftGate pair12 G).mulVec ψ ![a, b, c] = ∑ w : Bits 2, G ![a, b] w * ψ ![w 0, w 1, c] := by
  rw [Matrix.mulVec, dotProduct, sum_bits3, sum_bits2]
  simp only [lift12_entry, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single c (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp
noncomputable def nz {ι : Type} [Fintype ι] (e : ι → ℂ) (u : ι → ℂ) : ι → ℂ :=
  if nrm u = 0 then e else ((Real.sqrt (nrm u) : ℂ)⁻¹) • u
lemma nrm_eq_zero {ι : Type} [Fintype ι] (u : ι → ℂ) (h : nrm u = 0) : u = 0 := by
  funext a
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)).1 h a (Finset.mem_univ a)
  simpa using this
lemma nz_nrm {ι : Type} [Fintype ι] (e u : ι → ℂ) (he : nrm e = 1) : nrm (nz e u) = 1 := by
  unfold nz
  split_ifs with h
  · exact he
  · rw [nrm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (nrm_nonneg u)]
    exact inv_mul_cancel₀ h
lemma nz_eq {ι : Type} [Fintype ι] (e u : ι → ℂ) : u = (Real.sqrt (nrm u) : ℂ) • nz e u := by
  unfold nz
  split_ifs with h
  · rw [nrm_eq_zero u h]; simp [nrm]
  · have : (Real.sqrt (nrm u) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 (lt_of_le_of_ne (nrm_nonneg u) (Ne.symm h))
      exact_mod_cast this.ne'
    rw [smul_smul, mul_inv_cancel₀ this, one_smul]
lemma Zf_smul (v : Bits 1 → ℂ) (c : ℂ) (u : Bits 2 → ℂ) : Zf v (c • u) = ‖c‖ ^ 2 * Zf v u := by
  simp only [Zf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [← mul_pow, ← norm_mul, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring
lemma Zf_nonneg (v : Bits 1 → ℂ) (u : Bits 2 → ℂ) : 0 ≤ Zf v u :=
  Finset.sum_nonneg fun _ _ => by positivity
noncomputable def e2 : Bits 2 → ℂ := fun y => if y = 0 then 1 else 0
lemma e2_nrm : nrm e2 = 1 := by
  rw [nrm, sum_bits2]; simp [e2, Fin.sum_univ_two]
end BPT_F7
namespace BPT_F7
noncomputable def Yf (ψ : Bits 3 → ℂ) (v : Bits 1 → ℂ) (G : QMat 2) : ℝ :=
  ∑ β : Bits 2, ‖∑ γ : Bits 1, (liftGate pair23 G).mulVec ψ ![β 0, β 1, γ 0] * v γ‖ ^ 2
def chi (ψ : Bits 3 → ℂ) (a : Fin 2) : Bits 2 → ℂ := fun w => ψ ![a, w 0, w 1]
lemma Yf_eq (ψ : Bits 3 → ℂ) (v : Bits 1 → ℂ) (G : QMat 2) :
    Yf ψ v G = ∑ a : Fin 2, Zf v (G.mulVec (chi ψ a)) := by
  rw [Yf, sum_bits2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Zf]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [lift23_apply]; rfl
lemma nrm_chi (ψ : Bits 3 → ℂ) : ∑ a : Fin 2, nrm (chi ψ a) = nrm ψ := by
  rw [nrm, sum_bits3]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [nrm, sum_bits2]; rfl
lemma Zf_cont (v : Bits 1 → ℂ) (u : Bits 2 → ℂ) :
    Continuous fun G : SU (Bits 2) => Zf v (G.val.mulVec u) := by
  unfold Zf
  exact continuous_finsetSum _ fun b1 _ => ((continuous_finsetSum _ fun γ _ =>
    ((continuous_apply _).comp (continuous_subtype_val.matrix_mulVec continuous_const)).mul
      continuous_const).norm).pow 2
lemma Yf_cont (ψ : Bits 3 → ℂ) (v : Bits 1 → ℂ) :
    Continuous fun G : SU (Bits 2) => Yf ψ v G.val := by
  have h1 : Continuous fun G : SU (Bits 2) => (liftGate pair23 G.val).mulVec ψ :=
    ((liftGate_cont pair23).comp continuous_subtype_val).matrix_mulVec continuous_const
  unfold Yf
  exact continuous_finsetSum _ fun β _ => ((continuous_finsetSum _ fun γ _ =>
    ((continuous_apply _).comp h1).mul continuous_const).norm).pow 2
lemma gstep (ψ : Bits 3 → ℂ) (hψ : nrm ψ = 1) (v : Bits 1 → ℂ) (hv : nrm v = 1) (b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (φ : ℝ → ℝ) (hc : ConvexOn ℝ (Set.Icc 0 1) φ)
    (hm : Measurable φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    ∫ G, φ (b * Yf ψ v G.val) ∂haarSU (Bits 2) ≤
      ∫ x, φ (b * x) ∂ProbabilityTheory.betaMeasure 2 2 := by
  obtain ⟨W, hW⟩ := zf_rot v hv
  set w : Fin 2 → ℝ := fun a => nrm (chi ψ a) with hwdef
  have hw1 : ∑ a, w a = 1 := by rw [hwdef, nrm_chi, hψ]
  set Zh : Fin 2 → SU (Bits 2) → ℝ := fun a G => Zf v (G.val.mulVec (nz e2 (chi ψ a))) with hZh
  have hY : ∀ G : SU (Bits 2), Yf ψ v G.val = ∑ a, w a * Zh a G := by
    intro G; rw [Yf_eq]; refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [nz_eq e2 (chi ψ a)]
    rw [Matrix.mulVec_smul, Zf_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (nrm_nonneg _)]
  have hZ1 : ∀ a G, Zh a G ≤ 1 := by
    intro a G
    simp only [hZh]
    rw [hW]
    calc ∑ y ∈ Tset, ‖(W.val.mulVec (G.val.mulVec (nz e2 (chi ψ a)))) y‖ ^ 2
        ≤ ∑ y, ‖(W.val.mulVec (G.val.mulVec (nz e2 (chi ψ a)))) y‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = 1 := by
          change nrm _ = 1
          rw [nrm_unitary _ W.2.1, nrm_unitary _ G.2.1, nz_nrm _ _ e2_nrm]
  have hZ0 : ∀ a G, 0 ≤ Zh a G := fun a G => Zf_nonneg _ _
  have hpt : ∀ G : SU (Bits 2), φ (b * Yf ψ v G.val) ≤ ∑ a, w a * φ (b * Zh a G) := by
    intro G
    have := hc.map_sum_le (t := Finset.univ) (w := w) (p := fun a => b * Zh a G)
      (fun a _ => nrm_nonneg _) hw1
      (fun a _ => ⟨mul_nonneg hb0 (hZ0 a G), mul_le_one₀ hb1 (hZ0 a G) (hZ1 a G)⟩)
    simp only [smul_eq_mul] at this
    rw [hY]
    calc φ (b * ∑ a, w a * Zh a G) = φ (∑ a, w a * (b * Zh a G)) := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ ≤ _ := this
  have hI : ∀ a, ∫ G, φ (b * Zh a G) ∂haarSU (Bits 2) =
      ∫ x, φ (b * x) ∂ProbabilityTheory.betaMeasure 2 2 := by
    intro a
    have h1 : (fun G : SU (Bits 2) => φ (b * Zh a G)) = fun G =>
        φ (b * ∑ y ∈ Tset, ‖((W * G).val.mulVec (nz e2 (chi ψ a))) y‖ ^ 2) := by
      funext G
      simp only [hZh]
      rw [hW, Matrix.mulVec_mulVec]
      rfl
    rw [h1, integral_mul_left_eq_self (fun G : SU (Bits 2) =>
      φ (b * ∑ y ∈ Tset, ‖(G.val.mulVec (nz e2 (chi ψ a))) y‖ ^ 2)) W]
    exact mass_beta _ (nz_nrm _ _ e2_nrm) (fun x => φ (b * x)) (hm.comp (measurable_const_mul b))
  have hmZ : ∀ a, Measurable fun G : SU (Bits 2) => b * Zh a G :=
    fun a => measurable_const.mul (Zf_cont v _).measurable
  have hint : ∀ a, Integrable (fun G : SU (Bits 2) => φ (b * Zh a G)) (haarSU (Bits 2)) :=
    fun a => integrable_bdd φ hm C hC _ (hmZ a)
  calc ∫ G, φ (b * Yf ψ v G.val) ∂haarSU (Bits 2)
      ≤ ∫ G, ∑ a, w a * φ (b * Zh a G) ∂haarSU (Bits 2) :=
        integral_mono (integrable_bdd φ hm C hC _ (measurable_const.mul (Yf_cont ψ v).measurable))
          (integrable_finset_sum _ fun a _ => (hint a).const_mul _) hpt
    _ = ∑ a, w a * ∫ G, φ (b * Zh a G) ∂haarSU (Bits 2) := by
        rw [integral_finset_sum _ fun a _ => (hint a).const_mul _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_const_mul]
    _ = ∫ x, φ (b * x) ∂ProbabilityTheory.betaMeasure 2 2 := by
        simp only [hI]; rw [← Finset.sum_mul, hw1, one_mul]
end BPT_F7
namespace BPT_F7
def o0 : Bits 1 := fun _ => 0
def o1 : Bits 1 := fun _ => 1
def tk (k : Bits 1) : Bits 2 := ![k 0, 0]
lemma o01 : o0 ≠ o1 := by
  intro h; have := congrFun h 0; simp [o0, o1] at this
lemma bits1_cases (k : Bits 1) : k = o0 ∨ k = o1 := by
  rcases Fin.exists_fin_two.mp ⟨k 0, rfl⟩ with h | h
  · left; funext i; rw [Subsingleton.elim i 0, h]; rfl
  · right; funext i; rw [Subsingleton.elim i 0, h]; rfl
lemma sum_bits1' {M : Type} [AddCommMonoid M] (f : Bits 1 → M) : ∑ k, f k = f o0 + f o1 := by
  rw [sum_bits1, Fin.sum_univ_two]; rfl
lemma eig_su (A : Matrix (Bits 1) (Bits 1) ℂ) (hA : A.IsHermitian) :
    ∃ U : SU (Bits 1), ∃ μ : Bits 1 → ℝ,
      star U.val * A * U.val = Matrix.diagonal (fun j => (μ j : ℂ)) := by
  classical
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  set U0 := (hA.eigenvectorUnitary : Matrix (Bits 1) (Bits 1) ℂ) with hU0
  have hu := (hA.eigenvectorUnitary).2
  rw [Unitary.mem_iff] at hu
  have h0 : star U0 * A * U0 = Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) := by
    calc star U0 * A * U0 = star U0 * (U0 * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U0) * U0 := by
          rw [← h]
      _ = (star U0 * U0) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U0 * U0) := by
          simp only [mul_assoc]
      _ = _ := by rw [hu.1, one_mul, mul_one]; rfl
  have hW0 : U0 ∈ Matrix.unitaryGroup (Bits 1) ℂ := (hA.eigenvectorUnitary).2
  set d0 := U0.det with hd0
  have hd0n : star d0 * d0 = 1 := by
    have := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp hW0)
    rwa [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at this
  let v : Bits 1 → ℂ := fun j => if j = o1 then star d0 else 1
  have hv : ∀ j, star (v j) * v j = 1 := by
    intro j
    by_cases hj : j = o1
    · simp only [v, hj, if_true, star_star]; rw [mul_comm]; exact hd0n
    · simp [v, hj]
  let D : Matrix (Bits 1) (Bits 1) ℂ := Matrix.diagonal v
  have hD : D ∈ Matrix.unitaryGroup (Bits 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [D, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
    split_ifs with hij
    · subst hij; exact hv i
    · rfl
  refine ⟨⟨U0 * D, ?_⟩, fun j => hA.eigenvalues j, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Submonoid.mul_mem _ hW0 hD, ?_⟩
    rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_single o1]
    · simp only [v, if_true]; rw [← hd0, mul_comm]; exact hd0n
    · intro j _ hj; simp [v, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · show star (U0 * D) * A * (U0 * D) = _
    rw [star_mul]
    calc star D * star U0 * A * (U0 * D) = star D * (star U0 * A * U0) * D := by
          simp only [mul_assoc]
      _ = _ := by
          rw [h0]
          simp only [D, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
            Matrix.diagonal_mul_diagonal]
          congr 1; funext j
          simp only [Pi.star_apply]
          linear_combination (((hA.eigenvalues j : ℝ) : ℂ)) * hv j
lemma nrm_vecMul {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) : nrm (Matrix.vecMul v U) = nrm v := by
  have hT : U.transpose ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have : star U.transpose = (star U).transpose := by ext i j; rfl
    rw [this, ← Matrix.transpose_mul, h1, Matrix.transpose_one]
  rw [← Matrix.mulVec_transpose, nrm_unitary _ hT]
lemma nrm_mulVec_gram {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι κ ℂ) (μ : κ → ℝ)
    (hC : C.conjTranspose * C = Matrix.diagonal (fun k => (μ k : ℂ))) (α : κ → ℂ) :
    nrm (C.mulVec α) = ∑ k, μ k * ‖α k‖ ^ 2 := by
  have key : ∀ w : ι → ℂ, ((nrm w : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    simp only [nrm, dotProduct, Pi.star_apply]; push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.conj_mul']; rfl
  have h : star (C.mulVec α) ⬝ᵥ C.mulVec α = ∑ k, ((μ k : ℂ) * ((‖α k‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hC]
    simp only [dotProduct, Matrix.vecMul_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [← Complex.conj_mul']; simp only [RCLike.star_def]; ring
  have := (key _).trans h
  exact_mod_cast this
lemma row_norm {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (i : ι) : ∑ y, ‖U i y‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ y, ‖U i y‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.mul_conj']; rfl
  exact_mod_cast h2
lemma col_norm {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (j : ι) : ∑ y, ‖U y j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ y, ‖U y j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.conj_mul']; rfl
  exact_mod_cast h2
lemma su1_swap (V : SU (Bits 1)) (μ : Bits 1 → ℝ) :
    ∑ k, μ k * ‖V.val k o0‖ ^ 2 = ∑ k, μ k * ‖V.val o0 k‖ ^ 2 := by
  have hc := col_norm V.val V.2.1 o0
  have hr := row_norm V.val V.2.1 o0
  rw [sum_bits1'] at hc hr ⊢
  rw [sum_bits1']
  have : ‖V.val o1 o0‖ ^ 2 = ‖V.val o0 o1‖ ^ 2 := by linarith
  rw [this]
lemma su1_row (r : Bits 1 → ℂ) (hr : nrm r = 1) : ∃ V0 : SU (Bits 1), ∀ j, V0.val o0 j = r j := by
  classical
  let f : Bits 1 → Bits 1 → ℂ := fun i a => if i = o0 then conj (r a) else 0
  have horth : ∀ i j, i ≠ j → ∑ a, conj (f i a) * f j a = 0 := by
    intro i j hij
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [f]
    by_cases hi : i = o0
    · have hj : j ≠ o0 := fun h => hij (hi.trans h.symm)
      simp [hj]
    · simp [hi]
  obtain ⟨W, hW⟩ := rot f horth o1 (by funext a; simp [f, o01.symm])
  have hn : Real.sqrt (∑ a, ‖f o0 a‖ ^ 2) = 1 := by
    rw [Real.sqrt_eq_one]
    simp only [f, if_true, Complex.norm_conj]
    exact hr
  refine ⟨W⁻¹, fun j => ?_⟩
  have h1 := hW o0 j
  rw [hn] at h1
  simp only [f, if_true, Complex.ofReal_one, one_mul] at h1
  show star W.val o0 j = r j
  rw [Matrix.star_apply, ← h1]; simp
end BPT_F7
namespace BPT_F7
def eB : Bits 2 ≃ Bits 1 × Fin 2 where
  toFun y := (fun _ => y 0, y 1)
  invFun p := ![p.1 0, p.2]
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨k, c⟩
    refine Prod.ext ?_ rfl
    funext i; rw [Subsingleton.elim i 0]; rfl
noncomputable def blockM (V : Matrix (Bits 1) (Bits 1) ℂ) : Matrix (Bits 2) (Bits 2) ℂ :=
  Matrix.reindex eB.symm eB.symm (Matrix.blockDiagonal (fun c : Fin 2 => if c = 0 then V else 1))
lemma blockM_mem (V : SU (Bits 1)) : blockM V.val ∈ SU (Bits 2) := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    have hV := Matrix.mem_unitaryGroup_iff.mp V.2.1
    unfold blockM
    rw [Matrix.star_eq_conjTranspose, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_conjTranspose,
      ← Matrix.blockDiagonal_mul]
    have : (fun c : Fin 2 => (if c = 0 then V.val else 1) *
        (if c = 0 then V.val else 1).conjTranspose) = fun _ => 1 := by
      funext c; split_ifs
      · rw [← Matrix.star_eq_conjTranspose]; exact hV
      · simp
    rw [this, show (fun _ : Fin 2 => (1 : Matrix (Bits 1) (Bits 1) ℂ)) = 1 from rfl,
      Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]
  · unfold blockM
    rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal, Fin.prod_univ_two]
    simp [Matrix.mem_specialUnitaryGroup_iff.mp V.2]
noncomputable def blockK (V : SU (Bits 1)) : SU (Bits 2) := ⟨blockM V.val, blockM_mem V⟩
lemma blockK_entry (V : SU (Bits 1)) (y : Bits 2) (k : Bits 1) :
    (blockK V).val y (tk k) = if y 1 = 0 then V.val (fun _ => y 0) k else 0 := by
  show blockM V.val y (tk k) = _
  unfold blockM
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  have htk : eB (tk k) = (k, 0) := by
    refine Prod.ext ?_ rfl
    funext i; rw [Subsingleton.elim i 0]; rfl
  rw [htk]
  show Matrix.blockDiagonal _ ((fun _ => y 0), y 1) (k, 0) = _
  rw [Matrix.blockDiagonal_apply]
  by_cases h : y 1 = 0
  · simp [h]
  · simp [h]
lemma mul_blockK (H : SU (Bits 2)) (V : SU (Bits 1)) (xx : Bits 2) (k : Bits 1) :
    (H * blockK V).val xx (tk k) = ∑ j, H.val xx (tk j) * V.val j k := by
  show (H.val * (blockK V).val) xx (tk k) = _
  rw [Matrix.mul_apply, sum_bits2, sum_bits1]
  simp only [blockK_entry, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_two]
  simp
  exact Or.inl rfl
noncomputable def e1 : Bits 1 → ℂ := fun k => if k = o0 then 1 else 0
lemma e1_nrm : nrm e1 = 1 := by
  rw [nrm, sum_bits1']; simp [e1, o01.symm]
noncomputable def exx (xx : Bits 2) : Bits 2 → ℂ := fun y => if y = xx then 1 else 0
lemma exx_nrm (xx : Bits 2) : nrm (exx xx) = 1 := by
  rw [nrm, Finset.sum_eq_single xx]
  · simp [exx]
  · intro b _ hb; simp [exx, hb]
  · simp
lemma cont_entry {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Continuous fun V : SU ι => V.val i j :=
  (continuous_apply_apply i j).comp continuous_subtype_val
lemma cont_Q (μ : Bits 1 → ℝ) : Continuous fun V : SU (Bits 1) => ∑ k, μ k * ‖V.val o0 k‖ ^ 2 :=
  continuous_finsetSum _ fun k _ => continuous_const.mul ((cont_entry o0 k).norm.pow 2)
lemma factA (μ : Bits 1 → ℝ) (xx : Bits 2) (F : ℝ → ℝ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ x, |F x| ≤ C) :
    ∫ H, F (∑ k, μ k * ‖H.val xx (tk k)‖ ^ 2) ∂haarSU (Bits 2) =
      ∫ b, ∫ V, F (b * ∑ k, μ k * ‖V.val o0 k‖ ^ 2) ∂haarSU (Bits 1)
        ∂ProbabilityTheory.betaMeasure 2 2 := by
  set f : SU (Bits 1) → SU (Bits 2) → ℝ :=
    fun V H => F (∑ k, μ k * ‖∑ j, H.val xx (tk j) * V.val j k‖ ^ 2) with hf
  set L := ∫ H, F (∑ k, μ k * ‖H.val xx (tk k)‖ ^ 2) ∂haarSU (Bits 2) with hL
  have step1 : ∀ V, ∫ H, f V H ∂haarSU (Bits 2) = L := by
    intro V
    rw [hL, ← integral_mul_right_eq_self (fun H : SU (Bits 2) => F (∑ k, μ k * ‖H.val xx (tk k)‖ ^ 2))
      (blockK V)]
    refine integral_congr_ae (ae_of_all _ fun H => ?_)
    simp only [hf, mul_blockK]
  have hcont : Continuous (Function.uncurry fun V H => (∑ k, μ k * ‖∑ j, (H : SU (Bits 2)).val xx (tk j) *
      (V : SU (Bits 1)).val j k‖ ^ 2)) := by
    refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    refine (continuous_finsetSum _ fun j _ => ?_).norm.pow 2
    exact ((cont_entry xx (tk j)).comp continuous_snd).mul ((cont_entry j k).comp continuous_fst)
  have hmf : Measurable (Function.uncurry f) := hF.comp hcont.measurable
  have hint : Integrable (Function.uncurry f) ((haarSU (Bits 1)).prod (haarSU (Bits 2))) :=
    Integrable.of_bound hmf.aestronglyMeasurable C
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC _)
  have step2 : L = ∫ V, ∫ H, f V H ∂haarSU (Bits 2) ∂haarSU (Bits 1) := by
    simp only [step1, integral_const, measure_univ, ENNReal.toReal_one, one_smul]
    simp
  set g : ℝ → ℝ := fun s => ∫ V, F (s * ∑ k, μ k * ‖V.val o0 k‖ ^ 2) ∂haarSU (Bits 1) with hg
  have step4 : ∀ H : SU (Bits 2), ∫ V, f V H ∂haarSU (Bits 1) =
      g (nrm fun j => H.val xx (tk j)) := by
    intro H
    set r : Bits 1 → ℂ := fun j => H.val xx (tk j)
    set s := nrm r
    obtain ⟨V0, hV0⟩ := su1_row (nz e1 r) (nz_nrm _ _ e1_nrm)
    have hr : r = (Real.sqrt s : ℂ) • nz e1 r := nz_eq e1 r
    have hfV : ∀ V : SU (Bits 1), f V H = F (s * ∑ k, μ k * ‖(V0 * V).val o0 k‖ ^ 2) := by
      intro V
      simp only [hf]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ∑ j, H.val xx (tk j) * V.val j k = (Real.sqrt s : ℂ) * (V0 * V).val o0 k := by
        show ∑ j, r j * V.val j k = _
        conv_lhs => rw [hr]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        congr 1
        show _ = (V0.val * V.val) o0 k
        rw [Matrix.mul_apply]
        simp only [hV0]
      rw [this, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (nrm_nonneg _)]
      ring
    simp only [hfV]
    rw [integral_mul_left_eq_self (fun V : SU (Bits 1) => F (s * ∑ k, μ k * ‖V.val o0 k‖ ^ 2)) V0]
  have hgm : Measurable g := by
    have : StronglyMeasurable (Function.uncurry fun (s : ℝ) (V : SU (Bits 1)) =>
        F (s * ∑ k, μ k * ‖V.val o0 k‖ ^ 2)) :=
      (hF.comp (measurable_fst.mul ((cont_Q μ).measurable.comp measurable_snd))).stronglyMeasurable
    exact (this.integral_prod_right (ν := haarSU (Bits 1))).measurable
  have hmass : (haarSU (Bits 2)).map (fun V => ∑ y ∈ Tset, ‖(Matrix.vecMul (exx xx) V.val) y‖ ^ 2) =
      ProbabilityTheory.betaMeasure 2 2 := by
    have h := (haar_mass_law 2 (exx xx) (exx_nrm xx) Tset (by rw [Tset_card]; norm_num)
      (by rw [Tset_card]; norm_num)).2
    rw [Tset_card] at h
    norm_num at h
    exact h
  have hnr : ∀ H : SU (Bits 2), nrm (fun j => H.val xx (tk j)) =
      ∑ y ∈ Tset, ‖(Matrix.vecMul (exx xx) H.val) y‖ ^ 2 := by
    intro H
    rw [sum_Tset, nrm, sum_bits1]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    simp [Matrix.vecMul, dotProduct, exx]
    rfl
  have hcm : Continuous fun V : SU (Bits 2) => ∑ y ∈ Tset, ‖(Matrix.vecMul (exx xx) V.val) y‖ ^ 2 :=
    continuous_finsetSum _ fun y _ =>
      ((continuous_apply y).comp (continuous_const.matrix_vecMul continuous_subtype_val)).norm.pow 2
  calc L = ∫ V, ∫ H, f V H ∂haarSU (Bits 2) ∂haarSU (Bits 1) := step2
    _ = ∫ H, ∫ V, f V H ∂haarSU (Bits 1) ∂haarSU (Bits 2) := integral_integral_swap hint
    _ = ∫ H, g (∑ y ∈ Tset, ‖(Matrix.vecMul (exx xx) H.val) y‖ ^ 2) ∂haarSU (Bits 2) := by
        refine integral_congr_ae (ae_of_all _ fun H => ?_)
        simp only [step4, hnr]
    _ = ∫ b, g b ∂ProbabilityTheory.betaMeasure 2 2 := by
        rw [← hmass, integral_map hcm.measurable.aemeasurable hgm.aestronglyMeasurable]
end BPT_F7
namespace BPT_F7
lemma hstep (P : Matrix (Bits 2) (Bits 1) ℂ) (xx : Bits 2) (F : ℝ → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ x, |F x| ≤ C) :
    ∫ H, F (∑ γ, ‖∑ β, H.val xx β * P β γ‖ ^ 2) ∂haarSU (Bits 2) =
      ∫ b, ∫ V, F (b * nrm (P.mulVec (fun γ => V.val γ o0))) ∂haarSU (Bits 1)
        ∂ProbabilityTheory.betaMeasure 2 2 := by
  classical
  have hA : (P.conjTranspose * P).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self P
  obtain ⟨U, μ, hU⟩ := eig_su _ hA
  set Cm := P * U.val with hCm
  have hgram : Cm.conjTranspose * Cm = Matrix.diagonal (fun k => (μ k : ℂ)) := by
    rw [hCm, Matrix.conjTranspose_mul, ← hU, Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hcolk : ∀ k, nrm (fun β => Cm β k) = μ k := by
    intro k
    have := nrm_mulVec_gram Cm μ hgram (fun j => if j = k then 1 else 0)
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)] at this
    simp only [if_true, norm_one, one_pow, mul_one] at this
    rw [← this]
    congr 1; funext β
    simp [Matrix.mulVec, dotProduct]
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => (hcolk k) ▸ nrm_nonneg _
  have hgramE : ∀ j k, ∑ β, conj (Cm β j) * Cm β k = if j = k then (μ j : ℂ) else 0 := by
    intro j k
    have := congrFun (congrFun hgram j) k
    rw [Matrix.mul_apply] at this
    rw [show (∑ β, conj (Cm β j) * Cm β k) = ∑ β, Cm.conjTranspose j β * Cm β k by rfl, this,
      Matrix.diagonal_apply]
  let fam : Bits 2 → Bits 2 → ℂ := fun i => if i 1 = 0 then (fun β => Cm β (fun _ => i 0)) else 0
  have horth : ∀ i j, i ≠ j → ∑ a, conj (fam i a) * fam j a = 0 := by
    intro i j hij
    simp only [fam]
    by_cases hi : i 1 = 0
    · by_cases hj : j 1 = 0
      · simp only [if_pos hi, if_pos hj]
        rw [hgramE, if_neg]
        intro h
        apply hij; funext q; fin_cases q
        · exact congrFun h 0
        · simp [hi, hj]
      · simp [hj]
    · simp [hi]
  obtain ⟨W, hW⟩ := rot fam horth ![0, 1] (by funext a; simp [fam])
  have hCW : ∀ β k, Cm β k = (Real.sqrt (μ k) : ℂ) * W.val β (tk k) := by
    intro β k
    have h1 := hW (tk k) β
    have htk1 : (tk k) 1 = 0 := rfl
    have htk0 : (fun _ : Fin 1 => (tk k) 0) = k := by funext i; rw [Subsingleton.elim i 0]; rfl
    have hf : fam (tk k) = fun β => Cm β k := by simp only [fam, if_pos htk1, htk0]
    rw [hf] at h1
    simp only at h1
    have hs : (∑ a, ‖Cm a k‖ ^ 2) = μ k := hcolk k
    rw [hs] at h1
    exact h1
  have hUu : U.val ∈ Matrix.unitaryGroup (Bits 1) ℂ := U.2.1
  have hPC : P = Cm * star U.val := by
    rw [hCm, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hUu, Matrix.mul_one]
  have hstar : star U.val ∈ Matrix.unitaryGroup (Bits 1) ℂ := (U⁻¹).2.1
  have hL : ∀ H : SU (Bits 2), ∑ γ, ‖∑ β, H.val xx β * P β γ‖ ^ 2 =
      ∑ k, μ k * ‖(H * W).val xx (tk k)‖ ^ 2 := by
    intro H
    have e1 : (∑ γ, ‖∑ β, H.val xx β * P β γ‖ ^ 2) =
        nrm (Matrix.vecMul (fun β => H.val xx β) P) := rfl
    rw [e1, hPC, ← Matrix.vecMul_vecMul, nrm_vecMul _ hstar, nrm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Matrix.vecMul (fun β => H.val xx β) Cm k =
        (Real.sqrt (μ k) : ℂ) * (H * W).val xx (tk k) := by
      simp only [Matrix.vecMul, dotProduct, hCW]
      show _ = _ * (H.val * W.val) xx (tk k)
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      ring
    rw [this, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hμ0 k)]
  have hR : ∀ V : SU (Bits 1), nrm (P.mulVec (fun γ => V.val γ o0)) =
      ∑ k, μ k * ‖(U⁻¹ * V).val k o0‖ ^ 2 := by
    intro V
    rw [hPC, ← Matrix.mulVec_mulVec, nrm_mulVec_gram Cm μ hgram]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
  calc ∫ H, F (∑ γ, ‖∑ β, H.val xx β * P β γ‖ ^ 2) ∂haarSU (Bits 2)
      = ∫ H, F (∑ k, μ k * ‖(H * W).val xx (tk k)‖ ^ 2) ∂haarSU (Bits 2) := by
        refine integral_congr_ae (ae_of_all _ fun H => ?_)
        simp only [hL]
    _ = ∫ H, F (∑ k, μ k * ‖H.val xx (tk k)‖ ^ 2) ∂haarSU (Bits 2) :=
        integral_mul_right_eq_self (fun H : SU (Bits 2) => F (∑ k, μ k * ‖H.val xx (tk k)‖ ^ 2)) W
    _ = ∫ b, ∫ V, F (b * ∑ k, μ k * ‖V.val o0 k‖ ^ 2) ∂haarSU (Bits 1)
          ∂ProbabilityTheory.betaMeasure 2 2 := factA μ xx F hF C hC
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun b => ?_)
        simp only [hR]
        symm
        rw [integral_mul_left_eq_self (fun V : SU (Bits 1) => F (b * ∑ k, μ k * ‖V.val k o0‖ ^ 2)) U⁻¹]
        refine integral_congr_ae (ae_of_all _ fun V => ?_)
        simp only [su1_swap]
end BPT_F7
namespace BPT_F7
instance beta22_prob : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 2) :=
  ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
lemma beta_ae : ∀ᵐ x ∂ProbabilityTheory.betaMeasure 2 2, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  unfold ProbabilityTheory.betaMeasure
  have hs : MeasurableSet {a : ℝ | ¬ a ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc.compl
  rw [withDensity_apply _ hs]
  apply setLIntegral_eq_zero hs
  intro x hx
  simp only [Set.mem_setOf_eq, Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · exact ProbabilityTheory.betaPDF_eq_zero_of_nonpos h.le
  · exact ProbabilityTheory.betaPDF_eq_zero_of_one_le h.le
noncomputable def Pun (x₁ x₂ : Fin 2) (ψ : Bits 3 → ℂ) (G H : QMat 2) : ℝ :=
  ∑ y : Bits 3, if y 0 = x₁ ∧ y 1 = x₂ then
    ‖((liftGate pair12 H * liftGate pair23 G).mulVec ψ) y‖ ^ 2 else 0
noncomputable def PG (ψ : Bits 3 → ℂ) (G : QMat 2) : Matrix (Bits 2) (Bits 1) ℂ :=
  fun β γ => (liftGate pair23 G).mulVec ψ ![β 0, β 1, γ 0]
lemma Pun_eq (x₁ x₂ : Fin 2) (ψ : Bits 3 → ℂ) (G H : QMat 2) :
    Pun x₁ x₂ ψ G H = ∑ γ, ‖∑ β, H ![x₁, x₂] β * PG ψ G β γ‖ ^ 2 := by
  rw [Pun, sum_bits3, sum_bits1]
  rw [Finset.sum_eq_single x₁ (fun a _ ha => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single x₂ (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, and_self, if_true]
  rw [← Matrix.mulVec_mulVec, lift12_apply]
  rfl
lemma Yf_PG (ψ : Bits 3 → ℂ) (G : QMat 2) (v : Bits 1 → ℂ) : nrm ((PG ψ G).mulVec v) = Yf ψ v G := rfl
lemma Pun_cont (x₁ x₂ : Fin 2) (ψ : Bits 3 → ℂ) :
    Continuous fun GH : SU (Bits 2) × SU (Bits 2) => Pun x₁ x₂ ψ GH.1.val GH.2.val := by
  have hM : Continuous fun GH : SU (Bits 2) × SU (Bits 2) =>
      (liftGate pair12 GH.2.val * liftGate pair23 GH.1.val).mulVec ψ :=
    (((liftGate_cont pair12).comp (continuous_subtype_val.comp continuous_snd)).matrix_mul
      ((liftGate_cont pair23).comp (continuous_subtype_val.comp continuous_fst))).matrix_mulVec
      continuous_const
  unfold Pun
  refine continuous_finsetSum _ fun y _ => ?_
  split_ifs
  · exact ((continuous_apply y).comp hM).norm.pow 2
  · exact continuous_const
lemma Yf_cont2 (ψ : Bits 3 → ℂ) :
    Continuous fun p : SU (Bits 2) × SU (Bits 1) => Yf ψ (fun γ => p.2.val γ o0) p.1.val := by
  have h1 : Continuous fun p : SU (Bits 2) × SU (Bits 1) => (liftGate pair23 p.1.val).mulVec ψ :=
    ((liftGate_cont pair23).comp (continuous_subtype_val.comp continuous_fst)).matrix_mulVec
      continuous_const
  unfold Yf
  exact continuous_finsetSum _ fun β _ => ((continuous_finsetSum _ fun γ _ =>
    ((continuous_apply _).comp h1).mul ((cont_entry γ o0).comp continuous_snd)).norm).pow 2
noncomputable def Phi3 (ψ : Bits 3 → ℂ) (φ : ℝ → ℝ) (p : SU (Bits 2) × ℝ) (V : SU (Bits 1)) : ℝ :=
  φ (p.2 * Yf ψ (fun γ => V.val γ o0) p.1.val)
lemma Phi3_meas (ψ : Bits 3 → ℂ) (φ : ℝ → ℝ) (hm : Measurable φ) :
    Measurable (Function.uncurry (Phi3 ψ φ)) := by
  have hY : Measurable fun q : (SU (Bits 2) × ℝ) × SU (Bits 1) =>
      Yf ψ (fun γ => q.2.val γ o0) q.1.1.val := by
    have h1 : Measurable fun q : (SU (Bits 2) × ℝ) × SU (Bits 1) => (q.1.1, q.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h3 := (Yf_cont2 ψ).measurable.comp h1
    exact h3
  have h2 : Measurable fun q : (SU (Bits 2) × ℝ) × SU (Bits 1) =>
      q.1.2 * Yf ψ (fun γ => q.2.val γ o0) q.1.1.val :=
    (measurable_snd.comp measurable_fst).mul hY
  exact hm.comp h2
lemma pure_bound (x₁ x₂ : Fin 2) (ψ : Bits 3 → ℂ) (hψ : nrm ψ = 1) (φ : ℝ → ℝ)
    (hc : ConvexOn ℝ (Set.Icc 0 1) φ) (hm : Measurable φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    ∫ GH : SU (Bits 2) × SU (Bits 2), φ (Pun x₁ x₂ ψ GH.1.val GH.2.val)
        ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) ≤
      ∫ B : ℝ × ℝ, φ (B.1 * B.2)
        ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set Φ3 : SU (Bits 2) × ℝ → SU (Bits 1) → ℝ := Phi3 ψ φ with hΦ3
  have hΦ3m : Measurable (Function.uncurry Φ3) := Phi3_meas ψ φ hm
  set k : SU (Bits 2) × ℝ → ℝ := fun p => ∫ V, Φ3 p V ∂haarSU (Bits 1) with hk
  have hkm : Measurable k :=
    (hΦ3m.stronglyMeasurable.integral_prod_right (ν := haarSU (Bits 1))).measurable
  have hkb : ∀ p, ‖k p‖ ≤ C := by
    intro p
    have := norm_integral_le_of_norm_le_const (μ := haarSU (Bits 1)) (f := Φ3 p) (C := C)
      (ae_of_all _ fun V => by rw [Real.norm_eq_abs]; exact hC _)
    simpa using this
  have hkint : Integrable k ((haarSU (Bits 2)).prod (ProbabilityTheory.betaMeasure 2 2)) :=
    Integrable.of_bound hkm.aestronglyMeasurable C (ae_of_all _ hkb)
  have hPm : Measurable fun GH : SU (Bits 2) × SU (Bits 2) => φ (Pun x₁ x₂ ψ GH.1.val GH.2.val) :=
    hm.comp (Pun_cont x₁ x₂ ψ).measurable
  have hPint := Integrable.of_bound (μ := (haarSU (Bits 2)).prod (haarSU (Bits 2)))
    hPm.aestronglyMeasurable C (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC _)
  have hBm : Measurable fun B : ℝ × ℝ => φ (B.1 * B.2) := hm.comp (measurable_fst.mul measurable_snd)
  have hBint := Integrable.of_bound (μ := (ProbabilityTheory.betaMeasure 2 2).prod
    (ProbabilityTheory.betaMeasure 2 2))
    hBm.aestronglyMeasurable C (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC _)
  rw [integral_prod _ hPint, integral_prod _ hBint]
  have hH : ∀ G : SU (Bits 2), ∫ H, φ (Pun x₁ x₂ ψ (G, H).1.val (G, H).2.val) ∂haarSU (Bits 2) =
      ∫ b, k (G, b) ∂ProbabilityTheory.betaMeasure 2 2 := by
    intro G
    simp only [Pun_eq]
    rw [hstep (PG ψ G.val) ![x₁, x₂] φ hm C hC]
    rfl
  simp only [hH]
  rw [integral_integral_swap hkint]
  refine integral_mono_ae ?_ ?_ ?_
  · exact (Integrable.of_bound (hkint.integral_prod_right).aestronglyMeasurable C
      (ae_of_all _ fun b => by
        have := norm_integral_le_of_norm_le_const (μ := haarSU (Bits 2)) (f := fun G => k (G, b))
          (C := C) (ae_of_all _ fun G => hkb _)
        simpa using this))
  · exact hBint.integral_prod_left
  · filter_upwards [beta_ae] with b hb
    have hint2 : Integrable (Function.uncurry fun (G : SU (Bits 2)) (V : SU (Bits 1)) => Φ3 (G, b) V)
        ((haarSU (Bits 2)).prod (haarSU (Bits 1))) := by
      refine Integrable.of_bound ?_ C (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC _)
      exact (hΦ3m.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
    show ∫ G, ∫ V, Φ3 (G, b) V ∂haarSU (Bits 1) ∂haarSU (Bits 2) ≤ _
    rw [integral_integral_swap hint2]
    have hg : ∀ V : SU (Bits 1), ∫ G, Φ3 (G, b) V ∂haarSU (Bits 2) ≤
        ∫ β, φ (b * β) ∂ProbabilityTheory.betaMeasure 2 2 := by
      intro V
      exact gstep ψ hψ (fun γ => V.val γ o0) (col_norm V.val V.2.1 o0) b hb.1 hb.2 φ hc hm C hC
    calc ∫ V, ∫ G, Φ3 (G, b) V ∂haarSU (Bits 2) ∂haarSU (Bits 1)
        ≤ ∫ V, (∫ β, φ (b * β) ∂ProbabilityTheory.betaMeasure 2 2) ∂haarSU (Bits 1) := by
          refine integral_mono ?_ (integrable_const _) hg
          refine Integrable.of_bound (hint2.swap.integral_prod_left).aestronglyMeasurable C
            (ae_of_all _ fun V => ?_)
          have := norm_integral_le_of_norm_le_const (μ := haarSU (Bits 2)) (f := fun G => Φ3 (G, b) V)
            (C := C) (ae_of_all _ fun G => by rw [Real.norm_eq_abs]; exact hC _)
          simpa using this
      _ = ∫ β, φ (b * β) ∂ProbabilityTheory.betaMeasure 2 2 := by simp
end BPT_F7
namespace BPT_F7
def splitE {N k : ℕ} (e : Fin k ↪ Fin N) :
    Bits N ≃ Bits k × ({q // q ∉ Set.range e} → Fin 2) where
  toFun y := (y ∘ e, fun q => y q.1)
  invFun br q := if h : q ∈ Set.range e then br.1 (e.invOfMemRange ⟨q, h⟩) else br.2 ⟨q, h⟩
  left_inv y := by
    funext q
    by_cases h : q ∈ Set.range e
    · simp only [h, dite_true, Function.comp_apply, Function.Embedding.left_inv_of_invOfMemRange]
    · simp [h]
  right_inv br := by
    rcases br with ⟨b, r⟩
    refine Prod.ext ?_ ?_
    · funext i
      simp
    · funext q
      simp [q.2]
lemma liftGate_eq {N : ℕ} (e : Fin 2 ↪ Fin N) (G : QMat 2) :
    liftGate e G = Matrix.reindex (splitE e).symm (splitE e).symm
      (Matrix.kroneckerMap (· * ·) G (1 : Matrix ({q // q ∉ Set.range e} → Fin 2)
        ({q // q ∉ Set.range e} → Fin 2) ℂ)) := by
  ext x y
  simp only [liftGate, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply]
  have : (splitE e x).2 = (splitE e y).2 ↔ ∀ q, q ∉ Set.range e → x q = y q := by
    constructor
    · intro h q hq; exact congrFun h ⟨q, hq⟩
    · intro h; funext q; exact h q.1 q.2
  by_cases h : ∀ q, q ∉ Set.range e → x q = y q
  · rw [if_pos h, Matrix.one_apply, if_pos (this.2 h), mul_one]
    rfl
  · rw [if_neg h, Matrix.one_apply, if_neg (fun h' => h (this.1 h')), mul_zero]
lemma liftGate_mul {N : ℕ} (e : Fin 2 ↪ Fin N) (A B : QMat 2) :
    liftGate e A * liftGate e B = liftGate e (A * B) := by
  rw [liftGate_eq, liftGate_eq, liftGate_eq]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
lemma liftGate_one {N : ℕ} (e : Fin 2 ↪ Fin N) : liftGate e (1 : QMat 2) = 1 := by
  rw [liftGate_eq]
  simp only [Matrix.reindex_apply, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
lemma liftGate_conjTranspose {N : ℕ} (e : Fin 2 ↪ Fin N) (A : QMat 2) :
    Matrix.conjTranspose (liftGate e A) = liftGate e (Matrix.conjTranspose A) := by
  rw [liftGate_eq, liftGate_eq]
  simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
lemma liftGate_mem {N : ℕ} (e : Fin 2 ↪ Fin N) (A : QMat 2) (hA : A ∈ Matrix.unitaryGroup (Bits 2) ℂ) :
    liftGate e A ∈ Matrix.unitaryGroup (Bits N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose, liftGate_conjTranspose, liftGate_mul, ← Matrix.star_eq_conjTranspose,
    hA, liftGate_one]
end BPT_F7
namespace BPT_F7
open scoped ComplexOrder
lemma tgp_one (x₁ x₂ : Fin 2) (u : Bits 3 → ℂ) (G H : SU4) :
    twoGateProb x₁ x₂ (Matrix.vecMulVec u (star u)) G H = Pun x₁ x₂ u G.val H.val := by
  unfold twoGateProb Pun
  simp only []
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  generalize (liftGate pair12 H.val * liftGate pair23 G.val).mulVec u = a
  simp only [Matrix.trace, Matrix.diag, projX12, Matrix.diagonal_mul, Matrix.vecMulVec_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y 0 = x₁ ∧ y 1 = x₂
  · rw [if_pos h, if_pos h, one_mul, Pi.star_apply]
    rw [show star (a y) = (starRingEnd ℂ) (a y) from rfl, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · rw [if_neg h, if_neg h, zero_mul, Complex.zero_re]
lemma tgp_sum (x₁ x₂ : Fin 2) {m : ℕ} (v : Fin m → Bits 3 → ℂ) (G H : SU4) :
    twoGateProb x₁ x₂ (∑ i, Matrix.vecMulVec (v i) (star (v i))) G H =
      ∑ i, Pun x₁ x₂ (v i) G.val H.val := by
  rw [← Finset.sum_congr rfl fun i _ => tgp_one x₁ x₂ (v i) G H]
  unfold twoGateProb
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
lemma trace_vmv (u : Bits 3 → ℂ) : (Matrix.trace (Matrix.vecMulVec u (star u))).re = nrm u := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Complex.re_sum, nrm, Pi.star_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show star (u y) = (starRingEnd ℂ) (u y) from rfl, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]
lemma Pun_smul (x₁ x₂ : Fin 2) (c : ℂ) (u : Bits 3 → ℂ) (G H : QMat 2) :
    Pun x₁ x₂ (c • u) G H = ‖c‖ ^ 2 * Pun x₁ x₂ u G H := by
  simp only [Pun, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Finset.mul_sum, mul_ite, mul_zero]
lemma Pun_nonneg (x₁ x₂ : Fin 2) (u : Bits 3 → ℂ) (G H : QMat 2) : 0 ≤ Pun x₁ x₂ u G H :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
lemma Pun_le (x₁ x₂ : Fin 2) (u : Bits 3 → ℂ) (G H : SU4) : Pun x₁ x₂ u G.val H.val ≤ nrm u := by
  have hA : liftGate pair12 H.val * liftGate pair23 G.val ∈ Matrix.unitaryGroup (Bits 3) ℂ :=
    Submonoid.mul_mem _ (liftGate_mem _ _ H.2.1) (liftGate_mem _ _ G.2.1)
  rw [← nrm_unitary _ hA u]
  unfold Pun nrm
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact le_rfl
  · positivity
noncomputable def e3 : Bits 3 → ℂ := fun y => if y = 0 then 1 else 0
lemma e3_nrm : nrm e3 = 1 := by
  rw [nrm, sum_bits3]; simp [e3, Fin.sum_univ_two]
noncomputable def clampφ (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ (max 0 (min x 1))
lemma clamp_eq (φ : ℝ → ℝ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampφ φ x = φ x := by
  unfold clampφ; rw [min_eq_left hx.2, max_eq_right hx.1]
lemma clamp_mem (x : ℝ) : max 0 (min x 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
lemma clamp_meas (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Icc 0 1) φ) : Measurable (clampφ φ) := by
  have hs : MeasurableSet (Set.Ioo (0 : ℝ) 1) := measurableSet_Ioo
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have hc : ContinuousOn (clampφ φ) (Set.Ioo 0 1) := by
      have := hφ.continuousOn_interior
      rw [interior_Icc] at this
      exact this.congr fun x hx => clamp_eq φ x (Set.Ioo_subset_Icc_self hx)
    exact hc.restrict.measurable
  · convert (Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
      (measurable_const (a := φ 0)) (measurable_const (a := φ 1)) :
        Measurable fun x : ((Set.Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => if (x : ℝ) ≤ 0 then φ 0 else φ 1) using 1
    funext ⟨x, hx⟩
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hx
    show φ (max 0 (min x 1)) = _
    split_ifs with h
    · rw [max_eq_left (min_le_of_left_le h)]
    · rcases hx with h' | h'
      · exact absurd h' h
      · rw [min_eq_right h', max_eq_right zero_le_one]
end BPT_F7
open BrickworkPorterThomas.Convergence BPT_F7 MeasureTheory
open scoped ComplexOrder
theorem solution (x₁ x₂ : Fin 2) (ρ : QMat 3) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Icc 0 1) φ)
    (hbdd : ∃ B : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1, |φ p| ≤ B) :
    ∫ GH : SU4 × SU4, φ (twoGateProb x₁ x₂ ρ GH.1 GH.2) ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) ≤
      ∫ B : ℝ × ℝ, φ (B.1 * B.2)
        ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2)) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  have hψc : ConvexOn ℝ (Set.Icc 0 1) (clampφ φ) := hφ.congr fun x hx => (clamp_eq φ x hx).symm
  have hψm := clamp_meas φ hφ
  have hψb : ∀ x, |clampφ φ x| ≤ B := fun x => hB _ (clamp_mem x)
  have hw1 : ∑ i, nrm (v i) = 1 := by
    have := congrArg Complex.re htr
    rw [hv, Matrix.trace_sum, Complex.re_sum] at this
    simp only [trace_vmv, Complex.one_re] at this
    exact this
  have hw0 : ∀ i, 0 ≤ nrm (v i) := fun i => nrm_nonneg _
  have hu : ∀ i, nrm (nz e3 (v i)) = 1 := fun i => nz_nrm _ _ e3_nrm
  have hdecomp : ∀ G H : SU4, twoGateProb x₁ x₂ ρ G H =
      ∑ i, nrm (v i) * Pun x₁ x₂ (nz e3 (v i)) G.val H.val := by
    intro G H
    rw [hv, tgp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [nz_eq e3 (v i)]
    rw [Pun_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (nrm_nonneg _)]
  have hmem : ∀ i (G H : SU4), Pun x₁ x₂ (nz e3 (v i)) G.val H.val ∈ Set.Icc (0 : ℝ) 1 :=
    fun i G H => ⟨Pun_nonneg _ _ _ _ _, (Pun_le _ _ _ G H).trans (hu i).le⟩
  have htgp : ∀ G H : SU4, twoGateProb x₁ x₂ ρ G H ∈ Set.Icc (0 : ℝ) 1 := by
    intro G H
    rw [hdecomp]
    have := (convex_Icc (0 : ℝ) 1).sum_mem (t := Finset.univ) (fun i _ => hw0 i) hw1
      (fun i _ => hmem i G H)
    simpa only [smul_eq_mul] using this
  have hR : ∫ B : ℝ × ℝ, φ (B.1 * B.2)
        ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2)) =
      ∫ B : ℝ × ℝ, clampφ φ (B.1 * B.2)
        ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2)) := by
    refine integral_congr_ae ?_
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := ProbabilityTheory.betaMeasure 2 2)
      (ν := ProbabilityTheory.betaMeasure 2 2)).ae beta_ae
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := ProbabilityTheory.betaMeasure 2 2)
      (ν := ProbabilityTheory.betaMeasure 2 2)).ae beta_ae
    filter_upwards [h1, h2] with p hp1 hp2
    exact (clamp_eq φ _ ⟨mul_nonneg hp1.1 hp2.1, mul_le_one₀ hp1.2 hp2.1 hp2.2⟩).symm
  rw [hR]
  have hPc : ∀ i, Continuous fun GH : SU4 × SU4 => Pun x₁ x₂ (nz e3 (v i)) GH.1.val GH.2.val :=
    fun i => Pun_cont x₁ x₂ _
  have hint1 : Integrable (fun GH : SU4 × SU4 =>
      clampφ φ (∑ i, nrm (v i) * Pun x₁ x₂ (nz e3 (v i)) GH.1.val GH.2.val))
      ((haarSU (Bits 2)).prod (haarSU (Bits 2))) := by
    refine Integrable.of_bound ?_ B (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hψb _)
    exact (hψm.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (hPc i)).measurable).aestronglyMeasurable
  have hint_i : ∀ i, Integrable (fun GH : SU4 × SU4 =>
      clampφ φ (Pun x₁ x₂ (nz e3 (v i)) GH.1.val GH.2.val))
      ((haarSU (Bits 2)).prod (haarSU (Bits 2))) := fun i =>
    Integrable.of_bound (hψm.comp (hPc i).measurable).aestronglyMeasurable B
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hψb _)
  calc ∫ GH : SU4 × SU4, φ (twoGateProb x₁ x₂ ρ GH.1 GH.2) ∂((haarSU (Bits 2)).prod (haarSU (Bits 2)))
      = ∫ GH : SU4 × SU4, clampφ φ (∑ i, nrm (v i) * Pun x₁ x₂ (nz e3 (v i)) GH.1.val GH.2.val)
          ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) := by
        refine integral_congr_ae (ae_of_all _ fun GH => ?_)
        simp only []
        rw [← hdecomp, clamp_eq φ _ (htgp _ _)]
    _ ≤ ∫ GH : SU4 × SU4, ∑ i, nrm (v i) * clampφ φ (Pun x₁ x₂ (nz e3 (v i)) GH.1.val GH.2.val)
          ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) := by
        refine integral_mono hint1 (integrable_finset_sum _ fun i _ => (hint_i i).const_mul _)
          fun GH => ?_
        have := hψc.map_sum_le (t := Finset.univ) (fun i _ => hw0 i) hw1
          (fun i _ => hmem i GH.1 GH.2)
        simpa only [smul_eq_mul] using this
    _ = ∑ i, nrm (v i) * ∫ GH : SU4 × SU4, clampφ φ (Pun x₁ x₂ (nz e3 (v i)) GH.1.val GH.2.val)
          ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) := by
        rw [integral_finset_sum _ fun i _ => (hint_i i).const_mul _]
        refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ ≤ ∑ i, nrm (v i) * ∫ B : ℝ × ℝ, clampφ φ (B.1 * B.2)
          ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i)
        exact pure_bound x₁ x₂ _ (hu i) (clampφ φ) hψc hψm B hψb
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
