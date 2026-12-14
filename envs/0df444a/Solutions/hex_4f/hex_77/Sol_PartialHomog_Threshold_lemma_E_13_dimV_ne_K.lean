-- Prove2me | solution 1 for PartialHomog.Threshold.lemma_E_13_dimV_ne_K
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:41:57.535076+00:00
-- url     : https://prove2.me/submissions/3d5f825f-9fc6-43ce-8872-e4b661e2d91a

import Mathlib
import Definitions.hex_dd.hex_96.Def_PartialHomog_Threshold_Components
import Definitions.hex_4b.hex_1d.Def_PartialHomog_Threshold_Circuit
import Definitions.hex_49.hex_8e.Def_PartialHomog_Threshold_ProductGates
import Definitions.hex_d5.hex_a0.Def_PartialHomog_Threshold_QuadRank

open MvPolynomial

open PartialHomog.Threshold

namespace P2M_4f77f593

variable {R : Type*} [CommRing R] {N K : ℕ}

lemma value_var (Φ : Circuit R N K) (v : Fin Φ.size) (a : Fin N) (h : Φ.gate v = .var a) :
    Φ.value v = X a := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma value_const (Φ : Circuit R N K) (v : Fin Φ.size) (c : R) (h : Φ.gate v = .const c) :
    Φ.value v = C c := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma value_sum (Φ : Circuit R N K) (v : Fin Φ.size) (terms : List (R × Fin v.val))
    (h : Φ.gate v = .sum terms) :
    Φ.value v = (terms.map fun e => e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩).sum := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma value_prod (Φ : Circuit R N K) (v : Fin Φ.size) (args : List (Fin v.val))
    (hargs : 2 ≤ args.length) (h : Φ.gate v = .prod args hargs) :
    Φ.value v = (args.map fun u => Φ.value ⟨u.val, lt_trans u.isLt v.isLt⟩).prod := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

omit [CommRing R] in
lemma prodInputs_of_prod (Φ : Circuit R N K) (v : Fin Φ.size) (args : List (Fin v.val))
    (hargs : 2 ≤ args.length) (h : Φ.gate v = .prod args hargs) :
    Φ.prodInputs v = args.map fun u => ⟨u.val, lt_trans u.isLt v.isLt⟩ := by
  unfold Circuit.prodInputs
  rw [h]
  rfl

omit [CommRing R] in
lemma exists_prod_of_isProdGate (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v) :
    ∃ args : List (Fin v.val), ∃ hargs : 2 ≤ args.length, Φ.gate v = .prod args hargs := by
  unfold Circuit.IsProdGate at hv
  revert hv
  rcases Φ.gate v with a | c | terms | ⟨args, hargs⟩
  · simp [Gate.isProd]
  · simp [Gate.isProd]
  · simp [Gate.isProd]
  · intro _; exact ⟨args, hargs, rfl⟩

lemma value_prod_eq (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v) :
    Φ.value v = ∏ k : Fin (Φ.prodInputs v).length, Φ.value (Φ.prodInputs v)[k] := by
  obtain ⟨args, hargs, hg⟩ := exists_prod_of_isProdGate Φ v hv
  show Φ.value v = ∏ k : Fin (Φ.prodInputs v).length, Φ.value (Φ.prodInputs v)[k.val]
  rw [Fin.prod_univ_fun_getElem (Φ.prodInputs v) Φ.value]
  rw [value_prod Φ v args hargs hg, prodInputs_of_prod Φ v args hargs hg, List.map_map]
  rfl

lemma isConstPoly_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin N) R)
    (h : ∀ i ∈ s, IsConstPoly (f i)) : IsConstPoly (∏ i ∈ s, f i) := by
  refine Finset.prod_induction f IsConstPoly ?_ ?_ h
  · rintro a b ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c * d, by rw [C_mul]⟩
  · exact ⟨1, by rw [C_1]⟩

/-- generic induction over the gates below a bound `B`, for a linear map `F` and a submodule
`S`. -/
lemma map_value_mem' (Φ : Circuit R N K)
    (F : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R)
    (S : Submodule R (MvPolynomial (Fin N) R)) (B : ℕ)
    (hvar : ∀ a, F (X a) ∈ S) (hconst : ∀ c, F (C c) ∈ S)
    (hprod : ∀ v : Fin Φ.size, v.val < B → Φ.IsProdGate v → F (Φ.value v) ∈ S) :
    ∀ v : Fin Φ.size, v.val < B → F (Φ.value v) ∈ S := by
  intro ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnB
    rcases hΦ : Φ.gate ⟨n, hn⟩ with a | c | terms | ⟨args, hargs⟩
    · rw [value_var _ _ a hΦ]; exact hvar a
    · rw [value_const _ _ c hΦ]; exact hconst c
    · rw [value_sum Φ ⟨n, hn⟩ terms hΦ, map_list_sum, List.map_map]
      apply list_sum_mem
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨e, _, rfl⟩ := hx
      simp only [Function.comp_apply, map_smul]
      exact S.smul_mem _ (ih _ e.2.isLt _ (lt_trans e.2.isLt hnB))
    · apply hprod _ hnB
      unfold Circuit.IsProdGate
      rw [hΦ]
      rfl

lemma map_value_mem (Φ : Circuit R N K)
    (F : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R)
    (S : Submodule R (MvPolynomial (Fin N) R))
    (hvar : ∀ a, F (X a) ∈ S) (hconst : ∀ c, F (C c) ∈ S)
    (hprod : ∀ v, Φ.IsProdGate v → F (Φ.value v) ∈ S) : ∀ v, F (Φ.value v) ∈ S :=
  fun v => map_value_mem' Φ F S Φ.size hvar hconst (fun v _ hv => hprod v hv) v v.isLt

lemma hcomp_eq_self {p : MvPolynomial (Fin N) R} {n : ℕ} (h : p.IsHomogeneous n) :
    homogeneousComponent n p = p := by
  rw [homogeneousComponent_of_mem (mem_homogeneousSubmodule n p |>.mpr h), if_pos rfl]

lemma hcomp_eq_zero {p : MvPolynomial (Fin N) R} {m n : ℕ} (h : p.IsHomogeneous n)
    (hmn : m ≠ n) : homogeneousComponent m p = 0 := by
  rw [homogeneousComponent_of_mem (mem_homogeneousSubmodule n p |>.mpr h), if_neg hmn]

lemma affine_decomp {a : MvPolynomial (Fin N) R} (ha : IsAffine a) :
    a = C (coeff 0 a) + homogeneousComponent 1 a := by
  ext d
  rw [coeff_add, coeff_C, coeff_homogeneousComponent]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · rw [if_neg (Ne.symm hd0), zero_add]
    by_cases hd1 : d.degree = 1
    · rw [if_pos hd1]
    · rw [if_neg hd1]
      apply coeff_eq_zero_of_totalDegree_lt
      have hdeg : d.degree ≠ 0 := by
        intro h
        apply hd0
        rwa [Finsupp.degree_eq_zero_iff] at h
      have : 2 ≤ d.degree := by omega
      unfold IsAffine at ha
      show a.totalDegree < d.degree
      omega

lemma isLinearForm_C_mul (c : R) {a : MvPolynomial (Fin N) R} :
    IsLinearForm (C c * homogeneousComponent 1 a) := by
  have := (isHomogeneous_C (Fin N) c).mul (homogeneousComponent_isHomogeneous 1 a)
  rwa [zero_add] at this

lemma hc2_affine_mul {a b : MvPolynomial (Fin N) R} (ha : IsAffine a) (hb : IsAffine b) (c : R) :
    homogeneousComponent 2 (a * (b * C c)) =
      (C c * homogeneousComponent 1 a) * homogeneousComponent 1 b := by
  have hA := affine_decomp ha
  have hB := affine_decomp hb
  have h1a' := homogeneousComponent_isHomogeneous 1 a
  have h1b' := homogeneousComponent_isHomogeneous 1 b
  generalize coeff 0 a = a0 at hA
  generalize coeff 0 b = b0 at hB
  generalize homogeneousComponent 1 a = a1 at hA h1a' ⊢
  generalize homogeneousComponent 1 b = b1 at hB h1b' ⊢
  have hexp : a * (b * C c) = C (a0 * b0 * c) + C (a0 * c) * b1 +
      C (b0 * c) * a1 + (C c * a1) * b1 := by
    rw [hA, hB]
    simp only [map_mul]
    ring
  have hT1 : (C (a0 * b0 * c) : MvPolynomial (Fin N) R).IsHomogeneous 0 :=
    isHomogeneous_C _ _
  have hT2 : (C (a0 * c) * b1).IsHomogeneous 1 := by
    have := (isHomogeneous_C (Fin N) (a0 * c)).mul h1b'
    rwa [zero_add] at this
  have hT3 : (C (b0 * c) * a1).IsHomogeneous 1 := by
    have := (isHomogeneous_C (Fin N) (b0 * c)).mul h1a'
    rwa [zero_add] at this
  have hT4 : ((C c * a1) * b1).IsHomogeneous 2 := by
    have := ((isHomogeneous_C (Fin N) c).mul h1a').mul h1b'
    simpa using this
  rw [hexp, map_add, map_add, map_add, hcomp_eq_zero hT1 (by norm_num),
    hcomp_eq_zero hT2 (by norm_num), hcomp_eq_zero hT3 (by norm_num), hcomp_eq_self hT4]
  simp

omit [CommRing R] in
lemma lt_of_mem_prodInputs (Φ : Circuit R N K) (v w : Fin Φ.size) (hw : w ∈ Φ.prodInputs v) :
    w.val < v.val := by
  unfold Circuit.prodInputs at hw
  rw [List.mem_map] at hw
  obtain ⟨u, _, rfl⟩ := hw
  exact u.isLt

lemma partGe_eq (d : ℕ) (P : MvPolynomial (Fin N) R) :
    partGe d P = P - ∑ i ∈ Finset.range d, homogeneousComponent i P := by
  unfold partGe
  have h := sum_homogeneousComponent P
  rw [eq_sub_iff_add_eq]
  have h2 : ∑ i ∈ Finset.range d, homogeneousComponent i P =
      ∑ i ∈ (Finset.range (P.totalDegree + 1)).filter (fun i => ¬ d ≤ i),
        homogeneousComponent i P := by
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, not_le] at hi ⊢
      exact hi.2
    · intro i hi hni
      simp only [Finset.mem_filter, Finset.mem_range, not_le, not_and, not_lt] at hi hni
      apply homogeneousComponent_eq_zero
      by_contra hcon
      have := hni (by omega)
      omega
  rw [h2, Finset.sum_filter_add_sum_filter_not]
  exact h

lemma partGe_two (P : MvPolynomial (Fin N) R) :
    partGe 2 P = P - homogeneousComponent 0 P - homogeneousComponent 1 P := by
  rw [partGe_eq, Finset.sum_range_succ, Finset.sum_range_one, sub_add_eq_sub_sub]

end P2M_4f77f593

open P2M_4f77f593 in
theorem solution {N K : ℕ}
    (ϕ : Fin K → MvPolynomial (Fin N) ℝ) (hquad : IsQuadraticMap ϕ)
    (hli : LinearIndependent ℝ ϕ)
    (hnoprod : ∀ ℓ m : MvPolynomial (Fin N) ℝ, IsLinearForm ℓ → IsLinearForm m →
      ℓ * m ∈ spanW ϕ → ℓ * m = 0)
    (hrank : ∃ f ∈ spanW ϕ, 4 ≤ quadRank f)
    (Φ : Circuit ℝ N K) (hΦ : Φ.Computes ϕ) (hrem : ∀ v, ¬ Φ.IsRemovable v)
    (hdim : Module.finrank ℝ Φ.spanV ≤ K + 1) :
    Module.finrank ℝ Φ.spanV ≠ K := by
  intro hK
  classical
  set F : MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ :=
    LinearMap.id - homogeneousComponent 0 - homogeneousComponent 1 with hF
  have hFapply : ∀ P, F P = partGe 2 P := fun P => by rw [partGe_two]; rfl
  -- every gate: its part of degree ≥ 2 lies in V
  have hB : ∀ g, partGe 2 (Φ.value g) ∈ Φ.spanV := by
    intro g
    rw [← hFapply]
    refine map_value_mem Φ F Φ.spanV ?_ ?_ ?_ g
    · intro a
      rw [hFapply, partGe_two, hcomp_eq_zero (isHomogeneous_X ℝ a) (by norm_num),
        hcomp_eq_self (isHomogeneous_X ℝ a)]
      simp
    · intro c
      rw [hFapply, partGe_two, hcomp_eq_self (isHomogeneous_C (Fin N) c),
        hcomp_eq_zero (isHomogeneous_C (Fin N) c) (by norm_num)]
      simp
    · intro v hv
      rw [hFapply]
      apply Submodule.subset_span
      exact ⟨v, by simpa [Circuit.prodGates] using hv, rfl⟩
  -- W ≤ V
  have hWV : spanW ϕ ≤ Φ.spanV := by
    unfold spanW
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have h := hB (Φ.out s)
    rw [hΦ s, partGe_two, hcomp_eq_zero (hquad s) (by norm_num),
      hcomp_eq_zero (hquad s) (by norm_num), sub_zero, sub_zero] at h
    exact h
  have hWfin : Module.finrank ℝ (spanW ϕ) = K := by
    unfold spanW
    rw [finrank_span_eq_card hli]
    simp
  have : FiniteDimensional ℝ Φ.spanV :=
    FiniteDimensional.span_of_finite ℝ (Set.Finite.image _ (Finset.finite_toSet _))
  have hWeqV : spanW ϕ = Φ.spanV :=
    Submodule.eq_of_le_of_finrank_le hWV (by rw [hK, hWfin])
  have hWhom : spanW ϕ ≤ homogeneousSubmodule (Fin N) ℝ 2 := by
    unfold spanW
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact (mem_homogeneousSubmodule 2 _).mpr (hquad s)
  -- there is a product gate
  have hne : Φ.prodGates.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    obtain ⟨f, hf, hf4⟩ := hrank
    rw [hWeqV] at hf
    unfold Circuit.spanV at hf
    rw [hempty] at hf
    simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot] at hf
    subst hf
    have hz : (Matrix.of fun (a b : Fin N) =>
        constantCoeff (pderiv a (pderiv b (0 : MvPolynomial (Fin N) ℝ)))) = 0 := by
      ext a b
      simp
    unfold quadRank at hf4
    rw [hz, Matrix.rank_zero] at hf4
    omega
  -- the first product gate
  set q := Φ.prodGates.min' hne with hq
  have hqprod : Φ.IsProdGate q := by
    have hmem : q ∈ Φ.prodGates := Finset.min'_mem _ hne
    unfold Circuit.prodGates at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hmin : ∀ g : Fin Φ.size, Φ.IsProdGate g → q ≤ g := fun g hg =>
    Finset.min'_le _ _ (by simpa [Circuit.prodGates] using hg)
  -- gates before `q` are affine
  have haff : ∀ g : Fin Φ.size, g.val < q.val → IsAffine (Φ.value g) := by
    intro g hg
    have := map_value_mem' Φ LinearMap.id (restrictTotalDegree (Fin N) ℝ 1) q.val ?_ ?_ ?_ g hg
    · simpa [mem_restrictTotalDegree, IsAffine] using this
    · intro a
      rw [LinearMap.id_apply, mem_restrictTotalDegree]
      exact (isHomogeneous_X ℝ a).totalDegree_le
    · intro c
      rw [LinearMap.id_apply, mem_restrictTotalDegree, totalDegree_C]
      exact zero_le_one
    · intro v hv hvp
      exact absurd (hmin v hvp) (not_le.mpr hv)
  -- `q` is not removable
  have hnr := hrem q
  unfold Circuit.IsRemovable at hnr
  simp only [not_and, not_or, not_forall] at hnr
  obtain ⟨hq0, i, j, hij, hi, hj⟩ := hnr hqprod
  set L : Fin (Φ.prodInputs q).length → MvPolynomial (Fin N) ℝ :=
    fun k => Φ.value (Φ.prodInputs q)[k] with hL
  have hLaff : ∀ k, IsAffine (L k) := fun k =>
    haff _ (lt_of_mem_prodInputs Φ q _ (List.getElem_mem k.isLt))
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  set Q := ∏ k ∈ (Finset.univ.erase i).erase j, L k with hQ
  have hval : Φ.value q = L i * (L j * Q) := by
    rw [value_prod_eq Φ q hqprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hjmem]
  have hLi0 : L i ≠ 0 := by
    intro h; apply hq0; rw [hval, h, zero_mul]
  have hLj0 : L j ≠ 0 := by
    intro h; apply hq0; rw [hval, h, zero_mul, mul_zero]
  have hQ0 : Q ≠ 0 := by
    intro h; apply hq0; rw [hval, h, mul_zero, mul_zero]
  -- degree bound from `partGe 2 (value q) ∈ W`
  have hqW : partGe 2 (Φ.value q) ∈ spanW ϕ := by
    rw [hWeqV]; exact hB q
  have hqhom : (partGe 2 (Φ.value q)).IsHomogeneous 2 :=
    (mem_homogeneousSubmodule 2 _).mp (hWhom hqW)
  have hdeg : (Φ.value q).totalDegree ≤ 2 := by
    have hdecomp : Φ.value q = homogeneousComponent 0 (Φ.value q) +
        homogeneousComponent 1 (Φ.value q) + partGe 2 (Φ.value q) := by
      rw [partGe_two]; ring
    rw [hdecomp]
    refine le_trans (totalDegree_add _ _) (max_le (le_trans (totalDegree_add _ _) (max_le ?_ ?_))
      hqhom.totalDegree_le)
    · exact le_trans (homogeneousComponent_isHomogeneous 0 _).totalDegree_le (by norm_num)
    · exact le_trans (homogeneousComponent_isHomogeneous 1 _).totalDegree_le (by norm_num)
  have hnc : ∀ k, ¬ IsConstPoly (L k) → 1 ≤ (L k).totalDegree := by
    intro k hk
    by_contra hcon
    apply hk
    exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  have hdi := hnc i hi
  have hdj := hnc j hj
  have hdegQ : Q.totalDegree = 0 := by
    have h1 : (Φ.value q).totalDegree = (L i).totalDegree + ((L j).totalDegree + Q.totalDegree) := by
      rw [hval, totalDegree_mul_of_isDomain hLi0 (mul_ne_zero hLj0 hQ0),
        totalDegree_mul_of_isDomain hLj0 hQ0]
    omega
  have hQC : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdegQ
  set c := Q.coeff 0 with hc
  have hc0 : c ≠ 0 := by
    intro h; apply hQ0; rw [hQC, h, C_0]
  -- the part of degree ≥ 2 of `q` is the degree-2 part
  have hpart : partGe 2 (Φ.value q) = homogeneousComponent 2 (Φ.value q) := by
    have := hcomp_eq_self hqhom
    rw [← this, partGe_two, map_sub, map_sub,
      hcomp_eq_zero (homogeneousComponent_isHomogeneous 0 _) (by norm_num),
      hcomp_eq_zero (homogeneousComponent_isHomogeneous 1 _) (by norm_num), sub_zero, sub_zero]
  have hprod2 : homogeneousComponent 2 (Φ.value q) =
      (C c * homogeneousComponent 1 (L i)) * homogeneousComponent 1 (L j) := by
    rw [hval, hQC, hc2_affine_mul (hLaff i) (hLaff j) c]
  have hzero := hnoprod (C c * homogeneousComponent 1 (L i)) (homogeneousComponent 1 (L j))
    (isLinearForm_C_mul c) (homogeneousComponent_isHomogeneous 1 _)
    (by rw [← hprod2, ← hpart]; exact hqW)
  have h1i : homogeneousComponent 1 (L i) ≠ 0 := by
    intro h
    apply hi
    refine ⟨coeff 0 (L i), ?_⟩
    have := affine_decomp (hLaff i)
    rw [h, add_zero] at this
    exact this
  have h1j : homogeneousComponent 1 (L j) ≠ 0 := by
    intro h
    apply hj
    refine ⟨coeff 0 (L j), ?_⟩
    have := affine_decomp (hLaff j)
    rw [h, add_zero] at this
    exact this
  exact mul_ne_zero (mul_ne_zero (by rwa [Ne, C_eq_zero]) h1i) h1j hzero

