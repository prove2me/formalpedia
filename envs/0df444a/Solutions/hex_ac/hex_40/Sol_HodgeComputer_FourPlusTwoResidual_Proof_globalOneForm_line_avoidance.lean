-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_line_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:01:12.535876+00:00
-- url     : https://prove2.me/submissions/cf938add-7e4f-40b3-b3c8-4d0b99e3d74f

import Definitions.hex_32.hex_03.Def_HodgeComputerFPT_GlobalOneForm_LineAvoidHelpers

set_option autoImplicit false

noncomputable section

open scoped Polynomial BigOperators

namespace FptGlobalOneForm

universe u

section LineAvoidProof

/-- **`GL₄(K)` Special-Fiber Avoidance & Monic Elimination (`homog_monic_H2_H3_of_relPrime_deg23`):**
For ANY infinite (`CharZero`) field `K`, DVR `D` over `K` (`L = Frac(D)`), and coprime homogeneous
`F` (deg 2), `G` (deg 3) in `L[x₀, x₁, x₂, x₃]`, there exists `M ∈ GL₄(K)` and `m ≥ 3` such that
the transformed saturated ideal `J'_D = (F', G')_L ∩ D[x]` contains homogeneous degree-`m` monic
elimination polynomials `H₂ ∈ D[x₀, x₁, x₂]` (monic in `x₂`) and `H₃ ∈ D[x₀, x₁, x₃]` (monic in `x₃`)! -/
theorem homog_monic_H2_H3_of_relPrime_deg23
    {K D L : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra K D]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    {F G : MvPolynomial (Fin 4) L}
    (hF : F.IsHomogeneous 2) (hG : G.IsHomogeneous 3) (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hrel : IsRelPrime F G) :
    ∃ (M : Matrix (Fin 4) (Fin 4) K), IsUnit M.det ∧
      let F' := linChangeHom (M.map (algebraMap K L)) F
      let G' := linChangeHom (M.map (algebraMap K L)) G
      let I'_L := Ideal.span ({F', G'} : Set (MvPolynomial (Fin 4) L))
      let J'_D := I'_L.comap (MvPolynomial.map (algebraMap D L))
      ∃ (m : ℕ), 3 ≤ m ∧
        (∃ H₂ : MvPolynomial (Fin 4) D, H₂ ∈ J'_D ∧ H₂.IsHomogeneous m ∧
          (∀ e ∈ H₂.support, e 3 = 0) ∧ H₂.coeff (Finsupp.single 2 m) = 1) ∧
        (∃ H₃ : MvPolynomial (Fin 4) D, H₃ ∈ J'_D ∧ H₃.IsHomogeneous m ∧
          (∀ e ∈ H₃.support, e 2 = 0) ∧ H₃.coeff (Finsupp.single 3 m) = 1) := by
  classical
  let κ := IsLocalRing.ResidueField D
  let π := IsLocalRing.residue D
  let I_L := Ideal.span ({F, G} : Set (MvPolynomial (Fin 4) L))
  let J_D := I_L.comap (MvPolynomial.map (algebraMap D L))
  let I_0 := Ideal.map (MvPolynomial.map π) J_D
  have hJD_hom : ∀ g ∈ J_D, ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ J_D := by
    intro g hg d
    change MvPolynomial.map (algebraMap D L) (MvPolynomial.homogeneousComponent d g) ∈ I_L
    have hcomm : MvPolynomial.map (algebraMap D L) (MvPolynomial.homogeneousComponent d g) =
        MvPolynomial.homogeneousComponent d (MvPolynomial.map (algebraMap D L) g) := by
      ext m; simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
      split_ifs <;> simp
    rw [hcomm]; exact ideal_span_deg23_homogComponent hF hG hg d
  have hI0_hom : ∀ g ∈ I_0, ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ I_0 :=
    fun g hg => ideal_map_homogComponent π J_D hJD_hom hg
  obtain ⟨F₀, hF₀_mem, hF₀_hom, hF₀_ne⟩ := exists_prim_deg2_in_special_fiber (D := D) (L := L) (G := G) hF hF0
  -- Step 2: Using `special_fiber_no_surface_factor_of_relPrime_deg23`, find homogeneous `G₀ ∈ I_0`
  -- of degree `dG ≥ 1` coprime to `F₀` in `κ[x₀,x₁,x₂,x₃]`!
  have hex_hom_not_dvd : ∀ (P : MvPolynomial (Fin 4) κ), Prime P → P ∣ F₀ →
      ∃ (d : ℕ) (g : MvPolynomial (Fin 4) κ), 1 ≤ d ∧ g ∈ I_0 ∧ g.IsHomogeneous d ∧ ¬ (P ∣ g) := by
    intro P hP hPF
    have hnot_le := special_fiber_no_surface_factor_of_relPrime_deg23 hF hG hF0 hG0 hrel hF₀_hom hF₀_ne P hP hPF
    have hex_g : ∃ g ∈ I_0, ¬ (P ∣ g) := by
      by_contra hall; push Not at hall
      apply hnot_le
      intro g hg; exact Ideal.mem_span_singleton.mpr (hall g hg)
    obtain ⟨g, hgI, hnd⟩ := hex_g
    have hex_d : ∃ d : ℕ, ¬ (P ∣ MvPolynomial.homogeneousComponent d g) := by
      by_contra hall; push Not at hall
      apply hnd
      rw [← MvPolynomial.sum_homogeneousComponent g]
      exact Finset.dvd_sum fun d _ => hall d
    obtain ⟨d, hd⟩ := hex_d
    have hgd_mem : MvPolynomial.homogeneousComponent d g ∈ I_0 := hI0_hom g hgI d
    have hgd_hom : (MvPolynomial.homogeneousComponent d g).IsHomogeneous d :=
      MvPolynomial.homogeneousComponent_isHomogeneous d g
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨k, hk⟩ := not_dvd_all_X_of_prime P hP
      refine ⟨1, MvPolynomial.X k * MvPolynomial.homogeneousComponent 0 g, le_rfl,
        Ideal.mul_mem_left I_0 _ hgd_mem,
        by simpa using (MvPolynomial.isHomogeneous_X κ k).mul hgd_hom, fun hdvd => ?_⟩
      rcases hP.dvd_or_dvd hdvd with h1 | h2
      · exact hk h1
      · exact hd h2
    · exact ⟨d, MvPolynomial.homogeneousComponent d g, by omega, hgd_mem, hgd_hom, hd⟩
  have hunit_of_hom0 : ∀ (q : MvPolynomial (Fin 4) κ), q.IsHomogeneous 0 → q ≠ 0 → IsUnit q := by
    intro q hq hq0
    have hqC : q = MvPolynomial.C (q.coeff 0) := by
      ext m; rw [MvPolynomial.coeff_C]; split_ifs with hm
      · subst hm; rfl
      · by_contra hne
        have hdeg := hq hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
        simp at hdeg
        exact hm (Finsupp.ext fun i => by fin_cases i <;> simp <;> omega)
    have hc0 : q.coeff 0 ≠ 0 := fun h => hq0 (by rw [hqC, h, map_zero])
    rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
  have hnot_unit_of_pos : ∀ {d : ℕ} (q : MvPolynomial (Fin 4) κ), 1 ≤ d → q.IsHomogeneous d → ¬ IsUnit q := by
    intro d q hd hq hu
    obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
    have hev := congrArg (MvPolynomial.eval (0 : Fin 4 → κ)) hu'
    have hq0 : MvPolynomial.eval (0 : Fin 4 → κ) q = 0 := by
      rw [q.as_sum, map_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hdeg := hq (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
      simp at hdeg
      have hex : ∃ i : Fin 4, m i ≠ 0 := by
        by_contra h0; push Not at h0
        have := h0 0; have := h0 1; have := h0 2; have := h0 3; omega
      obtain ⟨i, hi⟩ := hex
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]
      simp only [Pi.zero_apply]
      have hp0 : (∏ j : Fin 4, (0 : κ) ^ m j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hp0, mul_zero]
    rw [map_mul, map_one, hq0, zero_mul] at hev
    exact zero_ne_one hev
  obtain ⟨dG, G₀, hdG_pos, hG₀_mem, hG₀_hom, hrel0⟩ :
      ∃ (dG : ℕ) (G₀ : MvPolynomial (Fin 4) κ), 1 ≤ dG ∧ G₀ ∈ I_0 ∧ G₀.IsHomogeneous dG ∧ IsRelPrime F₀ G₀ := by
    have hF₀_nu : ¬ IsUnit F₀ := hnot_unit_of_pos F₀ (by omega) hF₀_hom
    obtain ⟨P₁, hP₁_irr, hP₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hF₀_nu hF₀_ne
    have hP₁_prime : Prime P₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP₁_irr
    obtain ⟨Q₁, hF₀_eq⟩ := hP₁_dvd
    have hQ₁_ne : Q₁ ≠ 0 := fun h0 => hF₀_ne (by rw [hF₀_eq, h0, mul_zero])
    obtain ⟨dP₁, hdP₁_1, hdP₁_2, hP₁_hom⟩ :=
      isHomogeneous_of_dvd_homogeneous hF₀_ne hF₀_hom hP₁_irr.not_isUnit ⟨Q₁, hF₀_eq⟩
    have hQ₁_hom : Q₁.IsHomogeneous (2 - dP₁) :=
      isHomogeneous_of_mul_eq_homogeneous hP₁_irr.ne_zero hP₁_hom (by rw [mul_comm, ← hF₀_eq]; exact hF₀_hom) hdP₁_2
    by_cases hd2 : dP₁ = 2
    · -- `F₀` is irreducible (associated to `P₁`)!
      have hQ₁_unit : IsUnit Q₁ := hunit_of_hom0 Q₁ (by simpa [hd2] using hQ₁_hom) hQ₁_ne
      obtain ⟨d, g, hd, hgI, hghom, hnd⟩ := hex_hom_not_dvd P₁ hP₁_prime ⟨Q₁, hF₀_eq⟩
      refine ⟨d, g, hd, hgI, hghom, fun r hrF hrg => ?_⟩
      by_contra hr_nu
      have hr0 : r ≠ 0 := fun h0 => hF₀_ne (zero_dvd_iff.mp (h0 ▸ hrF))
      obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr0
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hqF : q ∣ P₁ * Q₁ := hF₀_eq ▸ hq_dvd.trans hrF
      have hqP₁ : q ∣ P₁ := (hq_prime.dvd_or_dvd hqF).resolve_right fun h =>
        hq_irr.not_isUnit (isUnit_of_dvd_unit h hQ₁_unit)
      obtain ⟨u, hu⟩ := hqP₁
      have hu_unit : IsUnit u := (hP₁_irr.isUnit_or_isUnit hu).resolve_left hq_irr.not_isUnit
      have hP₁_dvd_q : P₁ ∣ q := ⟨hu_unit.unit⁻¹.1, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
      exact hnd (hP₁_dvd_q.trans (hq_dvd.trans hrg))
    · -- `dP₁ = 1` and `deg Q₁ = 1`, so BOTH `P₁` and `Q₁` are irreducible (hence prime)!
      have hd1 : dP₁ = 1 := by omega
      have hQ₁_hom1 : Q₁.IsHomogeneous 1 := by simpa [hd1] using hQ₁_hom
      have hQ₁_irr : Irreducible Q₁ := by
        refine ⟨hnot_unit_of_pos Q₁ le_rfl hQ₁_hom1, fun a b hab => ?_⟩
        have ha0 : a ≠ 0 := fun h => hQ₁_ne (by rw [hab, h, zero_mul])
        have hb0 : b ≠ 0 := fun h => hQ₁_ne (by rw [hab, h, mul_zero])
        by_cases hau : IsUnit a
        · exact Or.inl hau
        · right
          obtain ⟨da, hda1, hda2, hda_hom⟩ := isHomogeneous_of_dvd_homogeneous hQ₁_ne hQ₁_hom1 hau ⟨b, hab⟩
          have hda_eq : da = 1 := by omega
          subst hda_eq
          exact hunit_of_hom0 b (isHomogeneous_of_mul_eq_homogeneous ha0 hda_hom
            (by rw [mul_comm, ← hab]; exact hQ₁_hom1) le_rfl) hb0
      have hQ₁_prime : Prime Q₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ₁_irr
      obtain ⟨da, ga, hda, hgaI, hgahom, hnd1⟩ := hex_hom_not_dvd P₁ hP₁_prime ⟨Q₁, hF₀_eq⟩
      obtain ⟨db, gb, hdb, hgbI, hgbhom, hnd2⟩ := hex_hom_not_dvd Q₁ hQ₁_prime ⟨P₁, hF₀_eq.trans (mul_comm _ _)⟩
      obtain ⟨k₁, hk₁⟩ := not_dvd_all_X_of_prime P₁ hP₁_prime
      obtain ⟨k₂, hk₂⟩ := not_dvd_all_X_of_prime Q₁ hQ₁_prime
      let ga' := MvPolynomial.X k₁ ^ db * ga
      let gb' := MvPolynomial.X k₂ ^ da * gb
      have hga'_mem : ga' ∈ I_0 := Ideal.mul_mem_left I_0 _ hgaI
      have hgb'_mem : gb' ∈ I_0 := Ideal.mul_mem_left I_0 _ hgbI
      have hga'_hom : ga'.IsHomogeneous (db + da) :=
        (show (MvPolynomial.X k₁ ^ db : MvPolynomial (Fin 4) κ).IsHomogeneous db by
          simpa using (MvPolynomial.isHomogeneous_X κ k₁).pow db).mul hgahom
      have hgb'_hom : gb'.IsHomogeneous (db + da) := by
        rw [add_comm db da]
        exact (show (MvPolynomial.X k₂ ^ da : MvPolynomial (Fin 4) κ).IsHomogeneous da by
          simpa using (MvPolynomial.isHomogeneous_X κ k₂).pow da).mul hgbhom
      have hP1_nd_ga' : ¬ (P₁ ∣ ga') := fun h => by
        rcases hP₁_prime.dvd_or_dvd h with hx | hg
        · exact hk₁ (hP₁_prime.dvd_of_dvd_pow hx)
        · exact hnd1 hg
      have hQ1_nd_gb' : ¬ (Q₁ ∣ gb') := fun h => by
        rcases hQ₁_prime.dvd_or_dvd h with hx | hg
        · exact hk₂ (hQ₁_prime.dvd_of_dvd_pow hx)
        · exact hnd2 hg
      obtain ⟨G₀, hG₀I, hG₀h, hndP1, hndQ1⟩ : ∃ G₀ : MvPolynomial (Fin 4) κ,
          G₀ ∈ I_0 ∧ G₀.IsHomogeneous (db + da) ∧ ¬ (P₁ ∣ G₀) ∧ ¬ (Q₁ ∣ G₀) := by
        by_cases hQ1a : Q₁ ∣ ga'
        · by_cases hP1b : P₁ ∣ gb'
          · refine ⟨ga' + gb', Ideal.add_mem I_0 hga'_mem hgb'_mem, hga'_hom.add hgb'_hom, ?_, ?_⟩
            · intro h; exact hP1_nd_ga' ((dvd_add_left hP1b).mp h)
            · intro h; exact hQ1_nd_gb' ((dvd_add_right hQ1a).mp h)
          · exact ⟨gb', hgb'_mem, hgb'_hom, hP1b, hQ1_nd_gb'⟩
        · exact ⟨ga', hga'_mem, hga'_hom, hP1_nd_ga', hQ1a⟩
      refine ⟨db + da, G₀, by omega, hG₀I, hG₀h, fun r hrF hrg => ?_⟩
      by_contra hr_nu
      have hr0 : r ≠ 0 := fun h0 => hF₀_ne (zero_dvd_iff.mp (h0 ▸ hrF))
      obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr0
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hqF : q ∣ P₁ * Q₁ := hF₀_eq ▸ hq_dvd.trans hrF
      rcases hq_prime.dvd_or_dvd hqF with hqP | hqQ
      · obtain ⟨u, hu⟩ := hqP
        have hu_unit : IsUnit u := (hP₁_irr.isUnit_or_isUnit hu).resolve_left hq_irr.not_isUnit
        have hP_dvd_q : P₁ ∣ q := ⟨hu_unit.unit⁻¹.1, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
        exact hndP1 (hP_dvd_q.trans (hq_dvd.trans hrg))
      · obtain ⟨u, hu⟩ := hqQ
        have hu_unit : IsUnit u := (hQ₁_irr.isUnit_or_isUnit hu).resolve_left hq_irr.not_isUnit
        have hQ_dvd_q : Q₁ ∣ q := ⟨hu_unit.unit⁻¹.1, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
        exact hndQ1 (hQ_dvd_q.trans (hq_dvd.trans hrg))
  -- Step 3: Choose `M₁ ∈ GL₄(K)` so `F₁ := linChangeHom M₁κ F₀` has `F₁(0, 0, 0, 1) ≠ 0`!
  obtain ⟨a, ha⟩ := exists_eval_K_ne_zero (K := K) (κ := κ) F₀ hF₀_ne
  have ha_nz : ∃ j : Fin 4, a j ≠ 0 := by
    by_contra hall; push Not at hall
    apply ha
    have hzero : (fun i : Fin 4 => algebraMap K κ (a i)) = 0 := funext fun i => by rw [hall i, map_zero]; rfl
    rw [hzero, F₀.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hdeg := hF₀_hom (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
    simp at hdeg
    have hex : ∃ i : Fin 4, m i ≠ 0 := by
      by_contra h0; push Not at h0; have := h0 0; have := h0 1; have := h0 2; have := h0 3; omega
    obtain ⟨i, hi⟩ := hex
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
  obtain ⟨j₀, hj₀⟩ := ha_nz
  let M₁ : Matrix (Fin 4) (Fin 4) K := fun i k =>
    if k = 3 then a i else if k = j₀ then (if i = 3 then 1 else 0) else (if i = k then 1 else 0)
  have hM₁_det : IsUnit M₁.det := by
    refine isUnit_iff_ne_zero.mpr ?_
    have hdet : M₁.det = if j₀ = 3 then a 3 else -a j₀ := by
      fin_cases j₀ <;> (rw [det_fin_four_expand]; dsimp only [M₁]; simp)
    rw [hdet]
    split_ifs with hj3
    · rwa [← hj3]
    · exact neg_ne_zero.mpr hj₀
  have hM₁_e3 : M₁.mulVec ![0, 0, 0, 1] = a := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M₁]
    simp
  let M₁κ : Matrix (Fin 4) (Fin 4) κ := M₁.map (algebraMap K κ)
  have hM₁κ_det : IsUnit M₁κ.det := by
    change IsUnit ((algebraMap K κ).mapMatrix M₁).det
    rw [← RingHom.map_det (algebraMap K κ) M₁]; exact hM₁_det.map (algebraMap K κ)
  let F₁ : MvPolynomial (Fin 4) κ := linChangeHom M₁κ F₀
  let G₁ : MvPolynomial (Fin 4) κ := linChangeHom M₁κ G₀
  have hF₁_hom : F₁.IsHomogeneous 2 := isHomogeneous_linChangeHom M₁κ hF₀_hom
  have hG₁_hom : G₁.IsHomogeneous dG := isHomogeneous_linChangeHom M₁κ hG₀_hom
  have hF₁_eval : MvPolynomial.eval ![0, 0, 0, 1] F₁ ≠ 0 := by
    rw [eval_linChangeHom]
    have hmv : M₁κ.mulVec ![0, 0, 0, 1] = fun i => algebraMap K κ (a i) := by
      ext i
      have h1 := congrFun hM₁_e3 i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M₁κ, Matrix.map_apply] at h1 ⊢
      simp [← h1]
    rwa [hmv]
  have hF₁_c32 : F₁.coeff (Finsupp.single 3 2) = MvPolynomial.eval ![0, 0, 0, 1] F₁ := by
    conv_rhs => rw [F₁.as_sum, map_sum]
    by_cases hmem : Finsupp.single (3 : Fin 4) 2 ∈ F₁.support
    · rw [Finset.sum_eq_single (Finsupp.single 3 2)]
      · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
        simp
      · intro m hm hne
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
        have hdeg := hF₁_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
        simp at hdeg
        have hex : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by
          by_contra h0; push Not at h0
          apply hne; ext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2]; omega
        rcases hex with h0 | h1 | h2
        · simp [zero_pow h0]
        · simp [zero_pow h1]
        · simp [zero_pow h2]
      · intro h; exact (h hmem).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      symm; refine Finset.sum_eq_zero fun m hm => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
      have hdeg := hF₁_hom (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
      simp at hdeg
      have hex : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by
        by_contra h0; push Not at h0
        apply hmem
        have hmeq : m = Finsupp.single 3 2 := by ext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2]; omega
        rwa [← hmeq]
      rcases hex with h0 | h1 | h2
      · simp [zero_pow h0]
      · simp [zero_pow h1]
      · simp [zero_pow h2]
  let c32 : κ := F₁.coeff (Finsupp.single 3 2)
  have hc32_ne : c32 ≠ 0 := by dsimp only [c32]; rwa [hF₁_c32]
  -- Step 4: View `F₁, G₁` in `(κ[x₀, x₁, x₂])[X]` via `mvFin4ToPoly3`, get Bézout resultant `D_res ≠ 0`,
  -- pick `(b₀, b₁, b₂) ∈ K³` with `b₂ ≠ 0` and `D_res(b) ≠ 0`, and define `M₂`!
  let pF₁ := mvFin4ToPoly3 κ F₁
  let pG₁ := mvFin4ToPoly3 κ G₁
  have hmv4_X0 : mvFin4ToPoly3 κ (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) :=
    mvFin4ToPoly3_X_castSucc κ 0
  have hmv4_X1 : mvFin4ToPoly3 κ (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 1) :=
    mvFin4ToPoly3_X_castSucc κ 1
  have hmv4_X2 : mvFin4ToPoly3 κ (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 2) :=
    mvFin4ToPoly3_X_castSucc κ 2
  have hmv4_coeff_mon : ∀ (k : ℕ) (m : Fin 4 →₀ ℕ) (a : κ),
      (mvFin4ToPoly3 κ (MvPolynomial.monomial m a)).coeff k =
        if m 3 = k then MvPolynomial.monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
          Finsupp.single 2 (m 2)) a else 0 := by
    intro k m a
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
      map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      hmv4_X0, hmv4_X1, hmv4_X2, mvFin4ToPoly3_X3]
    have halg : algebraMap κ (Polynomial (MvPolynomial (Fin 3) κ)) a = Polynomial.C (MvPolynomial.C a) := rfl
    rw [halg, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial]
    split_ifs with hmk
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        mul_one, mul_one]
    · rfl
  have hpF₁_deg : ∀ k : ℕ, 2 < k → pF₁.coeff k = 0 := by
    intro k hk
    change (mvFin4ToPoly3 κ F₁).coeff k = 0
    rw [F₁.as_sum, map_sum, poly_finset_sum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [hmv4_coeff_mon]
    have hdeg := hF₁_hom (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
    simp at hdeg
    simp [show m 3 ≠ k by omega]
  have hpF₁_coeff2 : pF₁.coeff 2 = MvPolynomial.C c32 := by
    change (mvFin4ToPoly3 κ F₁).coeff 2 = MvPolynomial.C c32
    rw [F₁.as_sum, map_sum, poly_finset_sum_coeff]
    have hmem : Finsupp.single (3 : Fin 4) 2 ∈ F₁.support := MvPolynomial.mem_support_iff.mpr hc32_ne
    rw [Finset.sum_eq_single (Finsupp.single 3 2)]
    · rw [hmv4_coeff_mon]
      simp only [Finsupp.single_eq_same, ite_true,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
        Finsupp.single_zero, add_zero]
      rfl
    · intro m hm hne
      rw [hmv4_coeff_mon]
      split_ifs with hm3
      · exfalso; apply hne
        have hdeg := hF₁_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
        simp at hdeg
        ext i; fin_cases i <;> simp <;> omega
      · rfl
    · intro h; exact (h hmem).elim
  let pF₁_monic : Polynomial (MvPolynomial (Fin 3) κ) := Polynomial.C (MvPolynomial.C c32⁻¹) * pF₁
  have hpF₁_monic : pF₁_monic.Monic := by
    have hdeg_le : pF₁_monic.natDegree ≤ 2 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [Polynomial.coeff_C_mul, hpF₁_deg k hk, mul_zero]
    have hcoeff2 : pF₁_monic.coeff 2 = 1 := by
      rw [Polynomial.coeff_C_mul, hpF₁_coeff2, ← map_mul, inv_mul_cancel₀ hc32_ne, map_one]
    have hdeg_ge : 2 ≤ pF₁_monic.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff2]; exact one_ne_zero)
    have hdeg_eq : pF₁_monic.natDegree = 2 := le_antisymm hdeg_le hdeg_ge
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff2]
  have hrel1 : IsRelPrime pF₁_monic pG₁ := by
    have hrel_FG1 : IsRelPrime F₁ G₁ := by
      let eq1 := linChangeEquiv M₁κ hM₁κ_det
      intro r hrF hrG
      have h1 : eq1.symm r ∣ F₀ := by
        obtain ⟨u, hu⟩ := hrF
        refine ⟨eq1.symm u, ?_⟩
        have h := congrArg eq1.symm hu
        rw [map_mul] at h
        exact (eq1.symm_apply_apply F₀).symm.trans h
      have h2 : eq1.symm r ∣ G₀ := by
        obtain ⟨v, hv⟩ := hrG
        refine ⟨eq1.symm v, ?_⟩
        have h := congrArg eq1.symm hv
        rw [map_mul] at h
        exact (eq1.symm_apply_apply G₀).symm.trans h
      have hu := hrel0 h1 h2
      simpa using hu.map eq1.toRingHom
    have hrel_p : IsRelPrime pF₁ pG₁ := by
      intro r hrF hrG
      have h1 : (mvFin4ToPoly3 κ).symm r ∣ F₁ := by
        obtain ⟨u, hu⟩ := hrF
        refine ⟨(mvFin4ToPoly3 κ).symm u, ?_⟩
        have h := congrArg (mvFin4ToPoly3 κ).symm hu
        simpa [pF₁] using h
      have h2 : (mvFin4ToPoly3 κ).symm r ∣ G₁ := by
        obtain ⟨v, hv⟩ := hrG
        refine ⟨(mvFin4ToPoly3 κ).symm v, ?_⟩
        have h := congrArg (mvFin4ToPoly3 κ).symm hv
        simpa [pG₁] using h
      simpa using (hrel_FG1 h1 h2).map (mvFin4ToPoly3 κ).toRingHom
    have huC : IsUnit (Polynomial.C (MvPolynomial.C c32⁻¹ : MvPolynomial (Fin 3) κ)) :=
      Polynomial.isUnit_C.mpr ((inv_ne_zero hc32_ne).isUnit.map MvPolynomial.C)
    intro r hr1 hr2
    exact hrel_p (hr1.trans (associated_unit_mul_left pF₁ _ huC).dvd) hr2
  obtain ⟨D_res, U₀, V₀, hD_ne, hUV₀⟩ := exists_resultant_bezout_of_isRelPrime_monic hpF₁_monic hrel1
  let U₁ := U₀ * Polynomial.C (MvPolynomial.C c32⁻¹)
  have hUV₁ : U₁ * pF₁ + V₀ * pG₁ = Polynomial.C D_res := by
    simpa only [U₁, pF₁_monic, mul_assoc] using hUV₀
  have hXD_ne : MvPolynomial.X (2 : Fin 3) * D_res ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero 2) hD_ne
  obtain ⟨b, hb⟩ := exists_eval_K_ne_zero (K := K) (κ := κ) (MvPolynomial.X 2 * D_res) hXD_ne
  rw [map_mul, MvPolynomial.eval_X] at hb
  have hb2_ne : b 2 ≠ 0 := fun h0 => hb (by rw [h0, map_zero, zero_mul])
  have hD_ev_ne : MvPolynomial.eval (fun i => algebraMap K κ (b i)) D_res ≠ 0 :=
    (mul_ne_zero_iff.mp hb).2
  let M₂ : Matrix (Fin 4) (Fin 4) K :=
    ![![1, 0, b 0, 0], ![0, 1, b 1, 0], ![0, 0, b 2, 0], ![0, 0, 0, 1]]
  have hM₂_det : IsUnit M₂.det := by
    refine isUnit_iff_ne_zero.mpr ?_
    have hdet : M₂.det = b 2 := by rw [det_fin_four_expand]; dsimp only [M₂]; simp
    rwa [hdet]
  let M : Matrix (Fin 4) (Fin 4) K := M₁ * M₂
  have hM_det : IsUnit M.det := by rw [Matrix.det_mul]; exact hM₁_det.mul hM₂_det
  refine ⟨M, hM_det, ?_⟩
  dsimp only
  let ML := M.map (algebraMap K L)
  let MD := M.map (algebraMap K D)
  let Mκ := M.map (algebraMap K κ)
  let M₂κ := M₂.map (algebraMap K κ)
  let F' := linChangeHom ML F
  let G' := linChangeHom ML G
  let I'_L := Ideal.span ({F', G'} : Set (MvPolynomial (Fin 4) L))
  let J'_D := I'_L.comap (MvPolynomial.map (algebraMap D L))
  let I'_0 := Ideal.map (MvPolynomial.map π) J'_D
  -- Show `linChangeHom Mκ g ∈ I'_0` for every `g ∈ I_0`!
  have hmap_I0 : ∀ g ∈ I_0, linChangeHom Mκ g ∈ I'_0 := by
    have hML_eq : ML = MD.map (algebraMap D L) := by
      ext i j; simp [ML, MD, IsScalarTower.algebraMap_apply K D L]
    have hMκ_eq : Mκ = MD.map π := by
      ext i j; change algebraMap K κ (M i j) = π (algebraMap K D (M i j))
      exact IsScalarTower.algebraMap_apply K D κ (M i j)
    have hmap_JD : ∀ a ∈ J_D, linChangeHom MD a ∈ J'_D := by
      intro a ha
      change MvPolynomial.map (algebraMap D L) (linChangeHom MD a) ∈ I'_L
      rw [map_linChangeHom, ← hML_eq]
      change MvPolynomial.map (algebraMap D L) a ∈ I_L at ha
      rw [Ideal.mem_span_pair] at ha
      obtain ⟨u, v, huv⟩ := ha
      have h1 := congrArg (linChangeHom ML) huv
      rw [map_add, map_mul, map_mul] at h1
      rw [← h1]
      exact Ideal.add_mem I'_L (Ideal.mul_mem_left I'_L _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left I'_L _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
      (fun r x _ hx => by
        change linChangeHom Mκ (r * x) ∈ I'_0
        rw [map_mul]; exact Ideal.mul_mem_left _ _ hx) hg
    rintro _ ⟨a, ha, rfl⟩
    rw [hMκ_eq, ← map_linChangeHom]
    exact Ideal.mem_map_of_mem (MvPolynomial.map π) (hmap_JD a ha)
  let F₂ : MvPolynomial (Fin 4) κ := linChangeHom Mκ F₀
  let G₂ : MvPolynomial (Fin 4) κ := linChangeHom Mκ G₀
  have hF₂_mem : F₂ ∈ I'_0 := hmap_I0 F₀ hF₀_mem
  have hG₂_mem : G₂ ∈ I'_0 := hmap_I0 G₀ hG₀_mem
  have hF₂_hom : F₂.IsHomogeneous 2 := isHomogeneous_linChangeHom Mκ hF₀_hom
  have hG₂_hom : G₂.IsHomogeneous dG := isHomogeneous_linChangeHom Mκ hG₀_hom
  have hF₂_eq : F₂ = linChangeHom M₂κ F₁ := by
    have hmul : Mκ = M₁κ * M₂κ := by
      ext i j; simp [Mκ, M₁κ, M₂κ, M, Matrix.mul_apply]
    rw [show F₂ = linChangeHom Mκ F₀ from rfl, hmul, ← linChangeHom_comp]; rfl
  have hG₂_eq : G₂ = linChangeHom M₂κ G₁ := by
    have hmul : Mκ = M₁κ * M₂κ := by
      ext i j; simp [Mκ, M₁κ, M₂κ, M, Matrix.mul_apply]
    rw [show G₂ = linChangeHom Mκ G₀ from rfl, hmul, ← linChangeHom_comp]; rfl
  -- Evaluate `U₁ * pF₁ + V₀ * pG₁ = C D_res` at `b` to get `u * ev23 F₂ + v * ev23 G₂ = 1`!
  let ev23 : MvPolynomial (Fin 4) κ →+* Polynomial κ :=
    MvPolynomial.eval₂Hom Polynomial.C ![0, 0, 1, Polynomial.X]
  have hev23_M₂ : ∀ P : MvPolynomial (Fin 4) κ,
      ev23 (linChangeHom M₂κ P) = (mvFin4ToPoly3 κ P).map (MvPolynomial.eval (fun i => algebraMap K κ (b i))) := by
    let lhsHom : MvPolynomial (Fin 4) κ →+* Polynomial κ := ev23.comp (linChangeHom M₂κ).toRingHom
    let rhsHom : MvPolynomial (Fin 4) κ →+* Polynomial κ :=
      MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.C (algebraMap K κ (b 0)), Polynomial.C (algebraMap K κ (b 1)),
          Polynomial.C (algebraMap K κ (b 2)), Polynomial.X]
    have hhom : lhsHom = rhsHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change ev23 (linChangeHom M₂κ (MvPolynomial.C c)) = rhsHom (MvPolynomial.C c)
        rw [linChangeHom_C]; dsimp only [ev23, rhsHom]; rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      · refine forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
          (change ev23 (linChangeHom M₂κ (MvPolynomial.X _)) = rhsHom (MvPolynomial.X _);
           rw [linChangeHom_X, map_sum, Fin.sum_univ_four];
           dsimp only [ev23, rhsHom, M₂κ];
           simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Matrix.map_apply];
           simp only [M₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
             Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
             map_zero, map_one, zero_mul, mul_zero, mul_one, one_mul, add_zero, zero_add])
    intro P
    rw [eval₂_mvFin4ToPoly3_poly]
    exact RingHom.congr_fun hhom P
  let d_val := MvPolynomial.eval (fun i => algebraMap K κ (b i)) D_res
  let uP : Polynomial κ := Polynomial.C d_val⁻¹ * (U₁.map (MvPolynomial.eval (fun i => algebraMap K κ (b i))))
  let vP : Polynomial κ := Polynomial.C d_val⁻¹ * (V₀.map (MvPolynomial.eval (fun i => algebraMap K κ (b i))))
  have huv_ev : uP * ev23 F₂ + vP * ev23 G₂ = 1 := by
    have h1 : U₁.map (MvPolynomial.eval (fun i => algebraMap K κ (b i))) *
        pF₁.map (MvPolynomial.eval (fun i => algebraMap K κ (b i))) +
        V₀.map (MvPolynomial.eval (fun i => algebraMap K κ (b i))) *
        pG₁.map (MvPolynomial.eval (fun i => algebraMap K κ (b i))) = Polynomial.C d_val := by
      have h := congrArg (Polynomial.map (MvPolynomial.eval (fun i => algebraMap K κ (b i)))) hUV₁
      simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] using h
    rw [hF₂_eq, hG₂_eq, hev23_M₂ F₁, hev23_M₂ G₁]
    calc uP * (mvFin4ToPoly3 κ F₁).map _ + vP * (mvFin4ToPoly3 κ G₁).map _
        = Polynomial.C d_val⁻¹ * (U₁.map _ * pF₁.map _ + V₀.map _ * pG₁.map _) := by dsimp [uP, vP, pF₁, pG₁]; ring
      _ = Polynomial.C d_val⁻¹ * Polynomial.C d_val := by rw [h1]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hD_ev_ne, Polynomial.C_1]
  -- Homogenize `uP * ev23 F₂ + vP * ev23 G₂ = 1` in `(X₂, X₃)` to get `X₂^N ∈ (X₀, X₁) ⊔ I'_0`!
  let N : ℕ := max (uP.natDegree + 2) (vP.natDegree + dG) + 1
  have hN_pos : 1 ≤ N := by omega
  let J01 : Ideal (MvPolynomial (Fin 4) κ) := Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set _) ⊔ I'_0
  have hev_deg_le : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) κ}, P.IsHomogeneous d →
      ∀ k : ℕ, d < k → (ev23 P).coeff k = 0 := by
    intro d P hP k hk
    conv_lhs => rw [P.as_sum, map_sum]
    rw [poly_finset_sum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
      map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    simp only [ev23, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, one_pow, mul_one]
    by_cases hm0 : m 0 = 0
    · by_cases hm1 : m 1 = 0
      · have hdeg := hP (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
        simp at hdeg
        simp only [hm0, hm1, pow_zero, mul_one, one_mul, Polynomial.coeff_C_mul_X_pow]
        rw [if_neg (by omega)]
      · simp [zero_pow hm1]
    · simp [zero_pow hm0]
  have hX2_pow : (MvPolynomial.X 2 : MvPolynomial (Fin 4) κ) ^ N ∈ J01 := by
    have h1 := congrArg (homog23 N) huv_ev
    rw [homog23_one, homog23_add] at h1
    have h1a : homog23 N (uP * ev23 F₂) = homog23 (N - 2) uP * homog23 2 (ev23 F₂) := by
      have hsum : (N - 2) + 2 = N := by omega
      conv_lhs => rw [← hsum]
      exact homog23_mul (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
        (hev_deg_le hF₂_hom)
    have h1b : homog23 N (vP * ev23 G₂) = homog23 (N - dG) vP * homog23 dG (ev23 G₂) := by
      have hsum : (N - dG) + dG = N := by omega
      conv_lhs => rw [← hsum]
      exact homog23_mul (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
        (hev_deg_le hG₂_hom)
    rw [h1a, h1b] at h1
    have hF₂_hom_mem : homog23 2 (ev23 F₂) ∈ J01 := by
      have hsub : F₂ - homog23 2 (ev23 F₂) ∈ J01 :=
        Ideal.mem_sup_left (homog23_eval23_sub_mem hF₂_hom)
      have h2 := Ideal.sub_mem J01 (Ideal.mem_sup_right hF₂_mem) hsub
      simpa using h2
    have hG₂_hom_mem : homog23 dG (ev23 G₂) ∈ J01 := by
      have hsub : G₂ - homog23 dG (ev23 G₂) ∈ J01 :=
        Ideal.mem_sup_left (homog23_eval23_sub_mem hG₂_hom)
      have h2 := Ideal.sub_mem J01 (Ideal.mem_sup_right hG₂_mem) hsub
      simpa using h2
    rw [← h1]
    exact Ideal.add_mem J01 (Ideal.mul_mem_left J01 _ hF₂_hom_mem) (Ideal.mul_mem_left J01 _ hG₂_hom_mem)
  -- Show `X₃^{2N} ∈ J01` using `F₂(0, 0, 0, 1) = c32 ≠ 0`!
  have hX3_pow : (MvPolynomial.X 3 : MvPolynomial (Fin 4) κ) ^ (2 * N) ∈ J01 := by
    have hF₂_ev : MvPolynomial.eval ![0, 0, 0, 1] F₂ = c32 := by
      rw [hF₂_eq, eval_linChangeHom]
      have hmv : M₂κ.mulVec ![0, 0, 0, 1] = ![0, 0, 0, 1] := by
        ext i; revert i
        refine forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
          (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M₂κ, Matrix.map_apply];
           simp [M₂])
      rw [hmv, ← hF₁_c32]
    have hF₂_c32 : F₂.coeff (Finsupp.single 3 2) = c32 := by
      rw [← hF₂_ev]
      conv_rhs => rw [F₂.as_sum, map_sum]
      by_cases hmem : Finsupp.single (3 : Fin 4) 2 ∈ F₂.support
      · rw [Finset.sum_eq_single (Finsupp.single 3 2)]
        · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
          simp
        · intro m hm hne
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
          have hdeg := hF₂_hom (MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
          simp at hdeg
          have hex : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by
            by_contra h0; push Not at h0
            apply hne; ext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2]; omega
          rcases hex with h0 | h1 | h2
          · simp [zero_pow h0]
          · simp [zero_pow h1]
          · simp [zero_pow h2]
        · intro h; exact (h hmem).elim
      · exfalso
        have h0 : MvPolynomial.eval ![0, 0, 0, 1] F₂ = 0 := by
          rw [F₂.as_sum, map_sum]
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
          have hdeg := hF₂_hom (MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
          simp at hdeg
          have hex : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by
            by_contra h0; push Not at h0
            apply hmem
            have hmeq : m = Finsupp.single 3 2 := by ext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2]; omega
            rwa [← hmeq]
          rcases hex with h0 | h1 | h2
          · simp [zero_pow h0]
          · simp [zero_pow h1]
          · simp [zero_pow h2]
        exact hc32_ne (hF₂_ev.symm.trans h0)
    -- `F₂ - C c32 * X 3 ^ 2 ∈ Ideal.span {X 0, X 1, X 2}`:
    have hF₂_split : F₂ - MvPolynomial.C c32 * MvPolynomial.X 3 ^ 2 ∈
        Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set _) ⊔ Ideal.span ({MvPolynomial.X 2} : Set _) := by
      set F₂_sub : MvPolynomial (Fin 4) κ := F₂ - MvPolynomial.C c32 * MvPolynomial.X 3 ^ 2
      rw [F₂_sub.as_sum]
      refine Ideal.sum_mem _ fun m hm => ?_
      have hc_ne : F₂_sub.coeff m ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hm
      have hdeg_m : m 0 + m 1 + m 2 + m 3 = 2 := by
        by_cases hm3 : m = Finsupp.single 3 2
        · subst hm3; simp
        · have hF2_ne : F₂.coeff m ≠ 0 := by
            intro h0; apply hc_ne
            rw [show F₂_sub = F₂ - MvPolynomial.C c32 * MvPolynomial.X 3 ^ 2 from rfl,
              MvPolynomial.coeff_sub, h0, zero_sub, neg_eq_zero, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg (Ne.symm hm3)]
          have hdeg := hF₂_hom hF2_ne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
          simpa using hdeg
      have hnot012 : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by
        by_contra h0; push Not at h0
        have hm3 : m = Finsupp.single 3 2 := by ext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2]; omega
        apply hc_ne; rw [hm3, show F₂_sub = F₂ - MvPolynomial.C c32 * MvPolynomial.X 3 ^ 2 from rfl,
          MvPolynomial.coeff_sub, hF₂_c32, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl, sub_self]
      rcases hnot012 with h0 | h1 | h2
      · have hsp : MvPolynomial.monomial m (F₂_sub.coeff m) =
            MvPolynomial.monomial (m - Finsupp.single 0 1) (F₂_sub.coeff m) * MvPolynomial.X 0 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
          have hmeq : m = m - Finsupp.single 0 1 + Finsupp.single 0 1 := by
            ext i; fin_cases i <;> simp; omega
          rw [← hmeq]
        rw [hsp]; exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      · have hsp : MvPolynomial.monomial m (F₂_sub.coeff m) =
            MvPolynomial.monomial (m - Finsupp.single 1 1) (F₂_sub.coeff m) * MvPolynomial.X 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
          have hmeq : m = m - Finsupp.single 1 1 + Finsupp.single 1 1 := by
            ext i; fin_cases i <;> simp; omega
          rw [← hmeq]
        rw [hsp]; exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · have hsp : MvPolynomial.monomial m (F₂_sub.coeff m) =
            MvPolynomial.monomial (m - Finsupp.single 2 1) (F₂_sub.coeff m) * MvPolynomial.X 2 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
          have hmeq : m = m - Finsupp.single 2 1 + Finsupp.single 2 1 := by
            ext i; fin_cases i <;> simp; omega
          rw [← hmeq]
        rw [hsp]; exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    rw [Submodule.mem_sup] at hF₂_split
    obtain ⟨y₀₁, hy₀₁, y₂, hy₂, hsum_y⟩ := hF₂_split
    rw [Ideal.mem_span_singleton] at hy₂
    obtain ⟨w, rfl⟩ := hy₂
    have hX3_sq : (MvPolynomial.X 3 : MvPolynomial (Fin 4) κ) ^ 2 =
        MvPolynomial.C c32⁻¹ * (F₂ - y₀₁) + (-MvPolynomial.C c32⁻¹ * w) * MvPolynomial.X 2 := by
      have h1 : MvPolynomial.C c32 * MvPolynomial.X 3 ^ 2 = (F₂ - y₀₁) - MvPolynomial.X 2 * w := by
        linear_combination hsum_y
      have h2 := congrArg (MvPolynomial.C c32⁻¹ * ·) h1
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc32_ne, map_one, one_mul] at h2
      linear_combination h2
    rw [← Ideal.Quotient.eq_zero_iff_mem, pow_mul, map_pow, hX3_sq, map_add]
    have hterm1 : Ideal.Quotient.mk J01 (MvPolynomial.C c32⁻¹ * (F₂ - y₀₁)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left J01 _ (Ideal.sub_mem J01 (Ideal.mem_sup_right hF₂_mem) (Ideal.mem_sup_left hy₀₁))
    have hX2_q : (Ideal.Quotient.mk J01 (MvPolynomial.X 2 : MvPolynomial (Fin 4) κ)) ^ N = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hX2_pow
    rw [hterm1, zero_add, map_mul, mul_pow, hX2_q, mul_zero]
  -- Step 5: Apply `nakayama_deg_4N_lift` + bump to `d₀ ≥ 3` + `homog_monic_H2_H3_of_nakayama`!
  have hJD'_hom : ∀ g ∈ J'_D, ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ J'_D := by
    intro g hg d
    change MvPolynomial.map (algebraMap D L) (MvPolynomial.homogeneousComponent d g) ∈ I'_L
    have hcomm : MvPolynomial.map (algebraMap D L) (MvPolynomial.homogeneousComponent d g) =
        MvPolynomial.homogeneousComponent d (MvPolynomial.map (algebraMap D L) g) := by
      ext m; simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
      split_ifs <;> simp
    rw [hcomm]
    exact ideal_span_deg23_homogComponent (isHomogeneous_linChangeHom ML hF) (isHomogeneous_linChangeHom ML hG) hg d
  have hIrr : ∀ j : Fin 4, ∃ N' : ℕ,
      (MvPolynomial.X j : MvPolynomial (Fin 4) κ) ^ N' ∈ J01 := by
    intro j; fin_cases j
    · exact ⟨1, by rw [pow_one]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))⟩
    · exact ⟨1, by rw [pow_one]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
    · exact ⟨N, hX2_pow⟩
    · exact ⟨2 * N, hX3_pow⟩
  obtain ⟨d₀, hd₀_1, hNak⟩ := nakayama_deg_4N_lift J'_D hJD'_hom hIrr
  -- Bump `hNak` by 1 inductively so we guarantee `3 ≤ d₀'` (hence `3 ≤ (pairSetLt d₀').card`)!
  have hNak_step : ∀ {d : ℕ} (hd : 1 ≤ d),
      (∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous d →
        ∃ p q : MvPolynomial (Fin 4) D, p.IsHomogeneous (d - 1) ∧ q.IsHomogeneous (d - 1) ∧
          f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J'_D) →
      ∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous (d + 1) →
        ∃ p q : MvPolynomial (Fin 4) D, p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
          f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J'_D := by
    intro d hd hN f hf
    -- Write `f = ∑_{m ∈ f.support} monomial m (f.coeff m)`, pull out one variable `X_j` from each monomial!
    have hmon : ∀ (m : Fin 4 →₀ ℕ) (c : D), m 0 + m 1 + m 2 + m 3 = d + 1 →
        ∃ p q : MvPolynomial (Fin 4) D, p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
          MvPolynomial.monomial m c - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J'_D := by
      intro m c hm
      have hex : ∃ j : Fin 4, 1 ≤ m j := by
        by_contra h0; push Not at h0
        have := h0 0; have := h0 1; have := h0 2; have := h0 3; omega
      obtain ⟨j, hj⟩ := hex
      let m' := m - Finsupp.single j 1
      have hmeq : m = Finsupp.single j 1 + m' := by
        ext i; by_cases hij : i = j
        · subst hij; simp [m']; omega
        · simp [m', hij]
      have hdeg' : (MvPolynomial.monomial m' c).IsHomogeneous d := by
        apply MvPolynomial.isHomogeneous_monomial
        have hsum_m : ∑ i : Fin 4, m i = d + 1 := by rw [Fin.sum_univ_four]; exact hm
        have hsum_eq : ∑ i : Fin 4, m i = 1 + ∑ i : Fin 4, m' i := by
          conv_lhs => rw [hmeq]
          simp only [Finsupp.add_apply, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single j]
          · exact Finsupp.single_eq_same
          · intro i _ hij; exact Finsupp.single_eq_of_ne hij
          · intro h; exact (h (Finset.mem_univ _)).elim
        change ∑ i ∈ m'.support, m' i = d
        rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
        omega
      have hsplit : MvPolynomial.monomial m c = MvPolynomial.X j * MvPolynomial.monomial m' c := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← hmeq]
      obtain ⟨p', q', hp', hq', hmem'⟩ := hN (MvPolynomial.monomial m' c) hdeg'
      refine ⟨MvPolynomial.X j * p', MvPolynomial.X j * q',
        by simpa [show 1 + (d - 1) = d by omega] using (MvPolynomial.isHomogeneous_X D j).mul hp',
        by simpa [show 1 + (d - 1) = d by omega] using (MvPolynomial.isHomogeneous_X D j).mul hq', ?_⟩
      have heq : MvPolynomial.monomial m c - (MvPolynomial.X 0 * (MvPolynomial.X j * p') +
          MvPolynomial.X 1 * (MvPolynomial.X j * q')) =
          MvPolynomial.X j * (MvPolynomial.monomial m' c - (MvPolynomial.X 0 * p' + MvPolynomial.X 1 * q')) := by
        rw [hsplit]; ring
      rw [heq]; exact Ideal.mul_mem_left J'_D _ hmem'
    have hsupp_deg : ∀ m ∈ f.support, m 0 + m 1 + m 2 + m 3 = d + 1 := fun m hm => by
      have := hf (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
      simpa using this
    let pSum : MvPolynomial (Fin 4) D := ∑ m ∈ f.support.attach,
      Classical.choose (hmon m.1 (f.coeff m.1) (hsupp_deg m.1 m.2))
    let qSum : MvPolynomial (Fin 4) D := ∑ m ∈ f.support.attach,
      Classical.choose (Classical.choose_spec (hmon m.1 (f.coeff m.1) (hsupp_deg m.1 m.2)))
    refine ⟨pSum, qSum,
      MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
        (Classical.choose_spec (Classical.choose_spec (hmon m.1 (f.coeff m.1) (hsupp_deg m.1 m.2)))).1,
      MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
        (Classical.choose_spec (Classical.choose_spec (hmon m.1 (f.coeff m.1) (hsupp_deg m.1 m.2)))).2.1, ?_⟩
    have hdiff : f - (MvPolynomial.X 0 * pSum + MvPolynomial.X 1 * qSum) =
        ∑ m ∈ f.support.attach, (MvPolynomial.monomial m.1 (f.coeff m.1) -
          (MvPolynomial.X 0 * Classical.choose (hmon m.1 (f.coeff m.1) (hsupp_deg m.1 m.2)) +
           MvPolynomial.X 1 * Classical.choose (Classical.choose_spec (hmon m.1 (f.coeff m.1) (hsupp_deg m.1 m.2))))) := by
      conv_lhs => rw [f.as_sum, ← Finset.sum_attach f.support]
      simp only [pSum, qSum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hdiff]
    exact Ideal.sum_mem J'_D fun m _ =>
      (Classical.choose_spec (Classical.choose_spec (hmon m.1 (f.coeff m.1) (hsupp_deg m.1 m.2)))).2.2
  have hNak2 : ∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous (d₀ + 2) →
      ∃ p q : MvPolynomial (Fin 4) D, p.IsHomogeneous (d₀ + 2 - 1) ∧ q.IsHomogeneous (d₀ + 2 - 1) ∧
        f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J'_D := by
    have h1 := hNak_step hd₀_1 hNak
    have h2 := hNak_step (by omega : 1 ≤ d₀ + 1) (by simpa using h1)
    simpa using h2
  obtain ⟨_, hH₂, hH₃⟩ := homog_monic_H2_H3_of_nakayama J'_D (by omega : 1 ≤ d₀ + 2) hNak2
  have hm3 : 3 ≤ (pairSetLt (d₀ + 2)).card := by
    have hsub : ({(0, 0), (1, 0), (0, 1)} : Finset (ℕ × ℕ)) ⊆ pairSetLt (d₀ + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact mem_pairSetLt_iff.mpr (by omega)
    calc 3 = ({(0, 0), (1, 0), (0, 1)} : Finset (ℕ × ℕ)).card := by decide
      _ ≤ (pairSetLt (d₀ + 2)).card := Finset.card_le_card hsub
  exact ⟨(pairSetLt (d₀ + 2)).card, hm3, hH₂, hH₃⟩

end LineAvoidProof

end FptGlobalOneForm

end

open FptGlobalOneForm

universe u

theorem solution
    {K D L : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra K D]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    {F G : MvPolynomial (Fin 4) L}
    (hF : F.IsHomogeneous 2) (hG : G.IsHomogeneous 3) (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hrel : IsRelPrime F G) :
    ∃ (M : Matrix (Fin 4) (Fin 4) K), IsUnit M.det ∧
      let F' := linChangeHom (M.map (algebraMap K L)) F
      let G' := linChangeHom (M.map (algebraMap K L)) G
      let I'_L := Ideal.span ({F', G'} : Set (MvPolynomial (Fin 4) L))
      let J'_D := I'_L.comap (MvPolynomial.map (algebraMap D L))
      ∃ (m : ℕ), 3 ≤ m ∧
        (∃ H₂ : MvPolynomial (Fin 4) D, H₂ ∈ J'_D ∧ H₂.IsHomogeneous m ∧
          (∀ e ∈ H₂.support, e 3 = 0) ∧ H₂.coeff (Finsupp.single 2 m) = 1) ∧
        (∃ H₃ : MvPolynomial (Fin 4) D, H₃ ∈ J'_D ∧ H₃.IsHomogeneous m ∧
          (∀ e ∈ H₃.support, e 2 = 0) ∧ H₃.coeff (Finsupp.single 3 m) = 1) :=
  FptGlobalOneForm.homog_monic_H2_H3_of_relPrime_deg23 hF hG hF0 hG0 hrel
