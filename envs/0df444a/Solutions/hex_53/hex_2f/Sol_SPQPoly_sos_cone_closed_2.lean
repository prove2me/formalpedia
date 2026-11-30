-- Prove2me | solution 2 for SPQPoly.sos_cone_closed
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:23:43.09024+00:00
-- url     : https://prove2.me/submissions/273f8b3a-e201-451b-91fd-8e32412a7cf6

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MvPolynomial Filter Topology
namespace SPQPoly

/-- **The cone of sos polynomials of bounded degree is closed.**
Ahmadi, Dibek & Hall, *Sums of Separable and Quadratic Polynomials*, arXiv:2105.04766v1, Theorem 3.4, proof, p.13 (citing [33]): "Suppose for the sake of contradiction that qt(x) was
sos for every t > 0. Then, by the closedness of the cone Σ2,d (see [33]), the polynomial q0(x)
must be sos, which is a contradiction."

If a sequence `P k` of sos polynomials in `n` variables, all of total degree at most `D`,
converges coefficientwise to `p`, then `p` is sos.

**Formalization Note.** Closedness is sequential closedness in the coefficient space of the
polynomials of total degree `≤ D` (a finite-dimensional real space, where sequential closedness is
closedness and coefficientwise convergence is convergence). The degree bound is essential: the
set of exact degree `D` is not closed (`t·x₁^D → 0`). Stated for every `n` (the paper uses
`n = 2`). -/
theorem _root_.solution {n D : ℕ} (P : ℕ → MvPolynomial (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ k, (P k).totalDegree ≤ D) (hsos : ∀ k, IsSumSq (P k))
    (hlim : ∀ m : Fin n →₀ ℕ, Tendsto (fun k => (P k).coeff m) atTop (𝓝 (p.coeff m))) :
    IsSumSq p  := by
  classical
  -- degree of the summands
  have degsq : ∀ (l : List (MvPolynomial (Fin n) ℝ)), ∀ q ∈ l, q.totalDegree ≤ ((l.map (fun a => a * a)).sum).totalDegree := by
    intro l q hq
    set Q := (l.map (fun a => a * a)).sum with hQ
    set e := (l.map MvPolynomial.totalDegree).foldr max 0 with he
    have le_e : ∀ a ∈ l, a.totalDegree ≤ e := by
      intro a ha
      rw [he]
      have : a.totalDegree ∈ l.map MvPolynomial.totalDegree := List.mem_map_of_mem ha
      exact List.le_max_of_le this le_rfl
    by_contra hc
    have hc' : Q.totalDegree < q.totalDegree := not_le.1 hc
    have eq : q.totalDegree ≤ e := le_e q hq
    have epos : Q.totalDegree < e := lt_of_lt_of_le hc' eq
    have top : ∀ a ∈ l, MvPolynomial.homogeneousComponent (e+e) (a*a)
        = MvPolynomial.homogeneousComponent e a * MvPolynomial.homogeneousComponent e a := by
      intro a ha
      have dec : a = MvPolynomial.homogeneousComponent e a + (a - MvPolynomial.homogeneousComponent e a) := by ring
      set h := MvPolynomial.homogeneousComponent e a with hh
      set t := a - h with ht
      have hom : h.IsHomogeneous e := MvPolynomial.homogeneousComponent_isHomogeneous e a
      have low : ∀ d ∈ t.support, d.degree < e := by
        intro d hd
        rw [MvPolynomial.mem_support_iff, ht, hh, MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent] at hd
        by_cases hde : d.degree = e
        · rw [if_pos hde, sub_self] at hd; exact absurd rfl hd
        rw [if_neg hde, sub_zero] at hd
        have : d.degree ≤ a.totalDegree := by
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hd)
          simpa [Finsupp.degree_apply, Finsupp.sum] using this
        have := le_e a ha
        omega
      have hlow : ∀ d ∈ h.support, d.degree = e := by
        intro d hd
        have := hom (MvPolynomial.mem_support_iff.1 hd)
        rwa [Finsupp.degree_eq_weight_one]
      have van : ∀ (u v : MvPolynomial (Fin n) ℝ), (∀ d ∈ u.support, d.degree ≤ e) → (∀ d ∈ v.support, d.degree < e) →
          MvPolynomial.homogeneousComponent (e+e) (u * v) = 0 := by
        intro u v hu hv
        apply MvPolynomial.homogeneousComponent_eq_zero'
        intro d hd
        have := MvPolynomial.support_mul u v hd
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 this
        have h1 := hu x hx
        have h2 := hv y hy
        have e1 : (x + y).degree = x.degree + y.degree := map_add Finsupp.degree x y
        omega
      have hle : ∀ d ∈ h.support, d.degree ≤ e := fun d hd => (hlow d hd).le
      have tle : ∀ d ∈ t.support, d.degree ≤ e := fun d hd => (low d hd).le
      have e2 : a * a = h * h + (h * t + (h * t + t * t)) := by
        conv_lhs => rw [dec]
        ring
      rw [e2, map_add, map_add, map_add, van h t hle low, van t t tle low, add_zero, add_zero, add_zero]
      exact MvPolynomial.homogeneousComponent_of_mem (m := e+e) (n := e+e) (hom.mul hom) |>.trans (if_pos rfl)
    have zero : MvPolynomial.homogeneousComponent (e+e) Q = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero
      omega
    have sumtop : (l.map (fun a => MvPolynomial.homogeneousComponent e a * MvPolynomial.homogeneousComponent e a)).sum = 0 := by
      rw [← zero, hQ, map_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun a ha => (top a ha).symm))
    have allz : ∀ a ∈ l, MvPolynomial.homogeneousComponent e a = 0 := by
      intro a ha
      refine MvPolynomial.funext (fun x => ?_)
      have h := congrArg (MvPolynomial.eval x) sumtop
      rw [map_list_sum, List.map_map, map_zero] at h
      have nn : ∀ y ∈ l.map ((MvPolynomial.eval x) ∘ fun a => MvPolynomial.homogeneousComponent e a * MvPolynomial.homogeneousComponent e a), (0:ℝ) ≤ y := by
        intro y hy
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
        simp only [Function.comp, map_mul]
        exact mul_self_nonneg _
      have z := List.all_zero_of_le_zero_le_of_sum_eq_zero nn h (x := (MvPolynomial.eval x) (MvPolynomial.homogeneousComponent e a * MvPolynomial.homogeneousComponent e a))
        (List.mem_map.2 ⟨a, ha, rfl⟩)
      rw [map_mul] at z
      rw [map_zero]
      exact mul_self_eq_zero.1 z
    -- but some summand has degree exactly e
    have epos' : 0 < e := lt_of_le_of_lt (Nat.zero_le _) epos
    have att : ∀ (L : List ℕ), 0 < L.foldr max 0 → L.foldr max 0 ∈ L := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        intro h
        simp only [List.foldr_cons] at h ⊢
        by_cases hab : L.foldr max 0 ≤ a
        · rw [max_eq_left hab]; exact List.mem_cons_self ..
        · have hab' : a < L.foldr max 0 := not_le.1 hab
          rw [max_eq_right hab'.le]
          exact List.mem_cons_of_mem _ (ih (lt_of_le_of_lt (Nat.zero_le _) hab'))
    obtain ⟨a, ha, hae⟩ := List.mem_map.1 (att _ epos')
    rw [← he] at hae
    have a0 : a ≠ 0 := by
      intro h; rw [h, MvPolynomial.totalDegree_zero] at hae; omega
    obtain ⟨d, hd, hdd⟩ := Finset.exists_mem_eq_sup a.support (MvPolynomial.support_nonempty.2 a0) (fun s => s.sum fun _ k => k)
    have deg : d.degree = e := by
      have : a.totalDegree = d.sum fun _ k => k := hdd
      rw [hae] at this
      simpa [Finsupp.degree_apply, Finsupp.sum] using this.symm
    have : MvPolynomial.coeff d (MvPolynomial.homogeneousComponent e a) = MvPolynomial.coeff d a := by
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos deg]
    rw [allz a ha, MvPolynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.1 hd) this.symm
  -- finite dimensional space
  set W : Submodule ℝ (MvPolynomial (Fin n) ℝ) := MvPolynomial.restrictTotalDegree (Fin n) ℝ D with hW
  have fdW : FiniteDimensional ℝ W := by
    rw [hW]
    have : {s : Fin n →₀ ℕ | (s.sum fun _ k => k) ≤ D}.Finite := by
      have := (Finsupp.finite_of_degree_le (σ := Fin n) D)
      refine this.subset (fun s hs => ?_)
      simpa [Finsupp.degree_apply, Finsupp.sum] using hs
    have : Module.Finite ℝ (MvPolynomial.restrictSupport ℝ {s : Fin n →₀ ℕ | (s.sum fun _ k => k) ≤ D}) := by
      have := this.to_subtype
      exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℝ _)
    exact this
  set r := Module.finrank ℝ W with hr
  set bs := Module.finBasis ℝ W with hbs
  -- finitely many evaluation points separate W
  obtain ⟨pts, hpts⟩ : ∃ pts : Finset (Fin n → ℝ), ∀ w : W, (∀ x ∈ pts, MvPolynomial.eval x w.1 = 0) → w = 0 := by
    let ev : (Fin n → ℝ) → (W →ₗ[ℝ] ℝ) := fun x => (MvPolynomial.aeval x).toLinearMap.comp W.subtype
    have fg : ∃ pts : Finset (Fin n → ℝ), ⨅ x ∈ pts, LinearMap.ker (ev x) = ⨅ x, LinearMap.ker (ev x) := by
      obtain ⟨s, hs⟩ := IsArtinian.set_has_minimal (R := ℝ) (M := W)
        (Set.range (fun s : Finset (Fin n → ℝ) => ⨅ x ∈ s, LinearMap.ker (ev x))) ⟨_, ⟨∅, rfl⟩⟩
      obtain ⟨⟨pts, rfl⟩, hmin⟩ := hs
      refine ⟨pts, le_antisymm (le_iInf (fun y => ?_)) (le_iInf₂ (fun x _ => iInf_le _ x))⟩
      have h1 : (⨅ x ∈ insert y pts, LinearMap.ker (ev x)) ≤ ⨅ x ∈ pts, LinearMap.ker (ev x) :=
        le_iInf₂ (fun x hx => iInf₂_le x (Finset.mem_insert_of_mem hx))
      have h2 := eq_of_le_of_not_lt h1 (hmin _ ⟨insert y pts, rfl⟩)
      rw [← h2]
      exact iInf₂_le y (Finset.mem_insert_self _ _)
    obtain ⟨pts, h⟩ := fg
    refine ⟨pts, fun w hw => ?_⟩
    have m1 : w ∈ ⨅ x ∈ pts, LinearMap.ker (ev x) := by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      intro x hx
      exact hw x hx
    rw [h] at m1
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at m1
    refine Subtype.ext (MvPolynomial.funext (fun x => ?_))
    rw [ZeroMemClass.coe_zero, map_zero]
    exact m1 x
  -- evaluation norm on coordinates
  let E : (Fin r → ℝ) →ₗ[ℝ] (pts → ℝ) :=
    { toFun := fun c x => ∑ i, c i * MvPolynomial.eval x.1 (bs i).1
      map_add' := fun a b => by
        funext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        funext x; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  have eform : ∀ (w : W) (x : pts), E (bs.repr w) x = MvPolynomial.eval x.1 w.1 := by
    intro w x
    show ∑ i, (bs.repr w) i * MvPolynomial.eval x.1 (bs i).1 = _
    conv_rhs => rw [← bs.sum_repr w]
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Submodule.coe_smul, MvPolynomial.smul_eval]
  have Einj : LinearMap.ker E = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 (fun c hc => ?_)
    set w : W := bs.equivFun.symm c with hw
    have rc : ∀ i, bs.repr w i = c i := by
      intro i
      have := congrFun (bs.equivFun.apply_symm_apply c) i
      rwa [Module.Basis.equivFun_apply] at this
    have w0 : w = 0 := by
      refine hpts w (fun x hx => ?_)
      have := congrFun hc ⟨x, hx⟩
      rw [← eform w ⟨x, hx⟩]
      have e : (fun i => bs.repr w i) = c := funext rc
      show E (fun i => bs.repr w i) ⟨x, hx⟩ = 0
      rw [e]; exact this
    funext i
    rw [← rc, w0, map_zero]; rfl
  obtain ⟨K, K0, hK⟩ := E.exists_antilipschitzWith Einj
  -- Gram matrices
  have gram : ∀ k, ∃ G : Matrix (Fin r) (Fin r) ℝ, G.PosSemidef ∧ P k = (∑ i, ∑ j, MvPolynomial.C (G i j) * (bs i).1 * (bs j).1)
      ∧ ∀ x : pts, ∀ i, G i i ≤ (K:ℝ)^2 * ∑ y : pts, MvPolynomial.eval y.1 (P k) := by
    intro k
    have lst : ∀ q : MvPolynomial (Fin n) ℝ, IsSumSq q → ∃ l : List (MvPolynomial (Fin n) ℝ), q = (l.map (fun a => a * a)).sum := by
      intro q hq
      induction hq with
      | zero => exact ⟨[], rfl⟩
      | sq_add a _ ih =>
        obtain ⟨l, hl⟩ := ih
        exact ⟨a :: l, by rw [List.map_cons, List.sum_cons, ← hl]⟩
    obtain ⟨l, hl⟩ := lst _ (hsos k)
    have inW : ∀ q ∈ l, q ∈ W := by
      intro q hq
      rw [hW, MvPolynomial.mem_restrictTotalDegree]
      have := degsq l q hq
      rw [← hl] at this
      exact this.trans (hdeg k)
    set t := l.length with ht
    set qf : Fin t → W := fun a => ⟨l.get a, inW _ (List.get_mem l a)⟩ with hqf
    have Pk : P k = ∑ a, (qf a).1 * (qf a).1 := by
      have h : ∑ a : Fin t, l.get a * l.get a = ((l.map (fun a => a * a))).sum := by
        have e : l.map (fun a => a * a) = List.ofFn (fun a : Fin t => l.get a * l.get a) := by
          conv_lhs => rw [← List.ofFn_get l]
          rw [List.map_ofFn]
          rfl
        rw [e, List.sum_ofFn]
      rw [hl, ← h]
    set M : Matrix (Fin t) (Fin r) ℝ := fun a i => bs.repr (qf a) i with hM
    refine ⟨M.transpose * M, ?_, ?_, ?_⟩
    · have h := Matrix.posSemidef_conjTranspose_mul_self M
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    · have ex : ∀ a, (qf a).1 = ∑ i, MvPolynomial.C (M a i) * (bs i).1 := by
        intro a
        conv_lhs => rw [← bs.sum_repr (qf a)]
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
      rw [Pk]
      have : ∀ a, (qf a).1 * (qf a).1 = ∑ i, ∑ j, MvPolynomial.C (M a i * M a j) * (bs i).1 * (bs j).1 := by
        intro a
        conv_lhs => rw [ex a]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [map_mul]; ring
      rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.sum_mul]
      rfl
    · intro _ i
      have gii : (M.transpose * M) i i = ∑ a, (M a i)^2 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun a _ => by rw [Matrix.transpose_apply, sq])
      rw [gii]
      have each : ∀ a, (M a i)^2 ≤ (K:ℝ)^2 * ∑ y : pts, (MvPolynomial.eval y.1 (qf a).1)^2 := by
        intro a
        have h1 := hK.le_mul_dist (M a) 0
        rw [dist_zero_right, map_zero, dist_zero_right] at h1
        have h2 : |M a i| ≤ ‖M a‖ := by
          have := norm_le_pi_norm (M a) i
          rwa [Real.norm_eq_abs] at this
        have h3 : ‖E (M a)‖ ^ 2 ≤ ∑ y : pts, (MvPolynomial.eval y.1 (qf a).1)^2 := by
          have S0 : 0 ≤ ∑ y : pts, (MvPolynomial.eval y.1 (qf a).1)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have : ‖E (M a)‖ ≤ Real.sqrt (∑ y : pts, (MvPolynomial.eval y.1 (qf a).1)^2) := by
            refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun y => ?_)
            have ey : E (M a) y = MvPolynomial.eval y.1 (qf a).1 := eform (qf a) y
            rw [ey, Real.norm_eq_abs]
            refine Real.abs_le_sqrt ?_
            exact Finset.single_le_sum (f := fun y : pts => (MvPolynomial.eval y.1 (qf a).1)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
          have := pow_le_pow_left₀ (norm_nonneg _) this 2
          rwa [Real.sq_sqrt S0] at this
        have h4 : |M a i| ≤ (K:ℝ) * ‖E (M a)‖ := h2.trans h1
        have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        rw [sq_abs, mul_pow] at h5
        exact h5.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
      refine (Finset.sum_le_sum (fun a _ => each a)).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Pk, map_sum]
      exact Finset.sum_congr rfl (fun a _ => by rw [map_mul, sq])
  choose G Gpsd Geq Gbd using gram
  -- evaluations converge
  have supp : ∀ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ D → ∀ m, q.coeff m ≠ 0 → m ∈ (Finsupp.finite_of_degree_le (σ := Fin n) D).toFinset := by
    intro q hq m hm
    rw [Set.Finite.mem_toFinset]
    have := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hm)).trans hq
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  have pdeg : p.totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le (fun m hm => ?_)
    by_contra hc
    have z : ∀ k, (P k).coeff m = 0 := by
      intro k
      by_contra h
      have := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)).trans (hdeg k)
      exact hc this
    have : p.coeff m = 0 := by
      refine tendsto_nhds_unique (hlim m) ?_
      simp only [z]; exact tendsto_const_nhds
    exact (MvPolynomial.mem_support_iff.1 hm) this
  set F := (Finsupp.finite_of_degree_le (σ := Fin n) D).toFinset with hF
  have evsum : ∀ (q : MvPolynomial (Fin n) ℝ), q.totalDegree ≤ D → ∀ x : Fin n → ℝ,
      MvPolynomial.eval x q = ∑ m ∈ F, q.coeff m * ∏ i, x i ^ m i := by
    intro q hq x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (fun m hm => supp q hq m (MvPolynomial.mem_support_iff.1 hm)) (fun m _ hm => ?_)
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]
  have evlim : ∀ x : Fin n → ℝ, Tendsto (fun k => MvPolynomial.eval x (P k)) atTop (𝓝 (MvPolynomial.eval x p)) := by
    intro x
    simp only [evsum _ (hdeg _), evsum p pdeg]
    exact tendsto_finsetSum _ (fun m _ => (hlim m).mul_const _)
  have bounded : ∃ B : ℝ, ∀ k i j, |G k i j| ≤ B := by
    have conv : Tendsto (fun k => (K:ℝ)^2 * ∑ y : pts, MvPolynomial.eval y.1 (P k)) atTop
        (𝓝 ((K:ℝ)^2 * ∑ y : pts, MvPolynomial.eval y.1 p)) :=
      (tendsto_finsetSum _ (fun y _ => evlim y.1)).const_mul _
    obtain ⟨B, hB⟩ := conv.bddAbove_range
    rcases isEmpty_or_nonempty pts with he | ⟨⟨y0⟩⟩
    · have r0 : IsEmpty (Fin r) := by
        refine ⟨fun i => ?_⟩
        have : bs i = 0 := hpts (bs i) (fun x hx => (he.false ⟨x, hx⟩).elim)
        exact bs.ne_zero i this
      exact ⟨0, fun _ i _ => (r0.false i).elim⟩
    refine ⟨B, fun k i j => ?_⟩
    have d : ∀ i, G k i i ≤ B := fun i => (Gbd k y0 i).trans (hB ⟨k, rfl⟩)
    have two : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ G k i i + G k j j + 2 * s * G k i j := by
      intro s hs
      have h := (Gpsd k).dotProduct_mulVec_nonneg (Pi.single i 1 + s • Pi.single j 1)
      have sym : G k j i = G k i j := by
        have := congrFun (congrFun (Gpsd k).1.eq i) j
        rwa [Matrix.conjTranspose_apply, star_trivial] at this
      rw [star_trivial] at h
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply, smul_eq_mul] at h
      rw [sym] at h
      have s2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      have : s * (s * G k j j) = G k j j := by rw [← mul_assoc, s2, one_mul]
      linarith [this]
    have a := two 1 (Or.inl rfl)
    have b := two (-1) (Or.inr rfl)
    have di := d i
    have dj := d j
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨B, hB⟩ := bounded
  have cpt : IsCompact (Set.pi Set.univ (fun _ : Fin r => Set.pi Set.univ (fun _ : Fin r => Set.Icc (-B) B))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  obtain ⟨H, _, φ, φmono, hφ⟩ := cpt.tendsto_subseq (x := fun k => fun i j => G k i j)
    (fun k => Set.mem_univ_pi.2 (fun i => Set.mem_univ_pi.2 (fun j => abs_le.1 (hB k i j))))
  have ent : ∀ i j, Tendsto (fun k => G (φ k) i j) atTop (𝓝 (H i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hφ i) j
  set Hm : Matrix (Fin r) (Fin r) ℝ := Matrix.of H with hHm
  have Hpsd : Hm.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · ext i j
      rw [Matrix.conjTranspose_apply, star_trivial]
      refine tendsto_nhds_unique (ent j i) ?_
      have : (fun k => G (φ k) j i) = fun k => G (φ k) i j := by
        funext k
        have := congrFun (congrFun (Gpsd (φ k)).1.eq i) j
        rwa [Matrix.conjTranspose_apply, star_trivial] at this
      rw [this]; exact ent i j
    · have lim : Tendsto (fun k => dotProduct (star x) (Matrix.mulVec (G (φ k)) x)) atTop (𝓝 (dotProduct (star x) (Matrix.mulVec Hm x))) := by
        simp only [dotProduct, Matrix.mulVec]
        exact tendsto_finsetSum _ (fun i _ => (tendsto_finsetSum _ (fun j _ => (ent i j).mul_const _)).const_mul _)
      exact ge_of_tendsto' lim (fun k => (Gpsd (φ k)).dotProduct_mulVec_nonneg x)
  have peq : p = ∑ i, ∑ j, MvPolynomial.C (H i j) * (bs i).1 * (bs j).1 := by
    refine MvPolynomial.funext (fun x => ?_)
    have l1 := (evlim x).comp φmono.tendsto_atTop
    refine tendsto_nhds_unique l1 ?_
    have : (fun k => MvPolynomial.eval x (P (φ k)))
        = fun k => ∑ i, ∑ j, G (φ k) i j * MvPolynomial.eval x (bs i).1 * MvPolynomial.eval x (bs j).1 := by
      funext k
      conv_lhs => rw [Geq (φ k)]
      simp only [map_sum, map_mul, MvPolynomial.eval_C]
    show Tendsto (fun k => MvPolynomial.eval x (P (φ k))) atTop _
    rw [this]
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ((ent i j).mul_const _).mul_const _))
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin r) (Fin r) ℝ, Hm = R.transpose * R := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 Hpsd)
    exact ⟨R, by rw [hR, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩
  have final : p = ∑ a : Fin r, (∑ i, MvPolynomial.C (R a i) * (bs i).1) * (∑ i, MvPolynomial.C (R a i) * (bs i).1) := by
    rw [peq]
    symm
    have : ∀ a, (∑ i, MvPolynomial.C (R a i) * (bs i).1) * (∑ i, MvPolynomial.C (R a i) * (bs i).1)
        = ∑ i, ∑ j, MvPolynomial.C (R a i * R a j) * (bs i).1 * (bs j).1 := by
      intro a
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [map_mul]; ring
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e : H i j = ∑ a, R a i * R a j := by
      have := congrFun (congrFun hR i) j
      rw [Matrix.mul_apply] at this
      exact this
    rw [e, map_sum, Finset.sum_mul, Finset.sum_mul]
  rw [final]
  exact IsSumSq.sum (fun a _ => IsSumSq.mul_self _)


end SPQPoly

