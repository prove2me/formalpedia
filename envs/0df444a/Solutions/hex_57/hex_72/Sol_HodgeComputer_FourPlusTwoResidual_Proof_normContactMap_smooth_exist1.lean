-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smooth_exist1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:04:52.953713+00:00
-- url     : https://prove2.me/submissions/fe736bff-ded4-4874-83c8-c4714dbf7e1c

import Definitions.hex_5d.hex_71.Def_HodgeComputerFPT_NormContactMap_Dominant

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

/-- Auxiliary definitions for generic smoothness (kept out of `let` to avoid WHNF expansion). -/
private def univHJac (j : Fin 4) : MvPolynomial (Fin 4) FptSymbols.ParamPoly :=
  MvPolynomial.pderiv j (FptMonomials.universalH ℂ)

private def seedZ0 : Fin 44 → ℂ := fun idx => psiCoord idx (fun k => (seedZ k : ℂ))

private theorem univHJac_homog (j : Fin 4) : (univHJac j).IsHomogeneous 5 := by
  have hH6 : (FptMonomials.universalH ℂ).IsHomogeneous 6 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro idx _
    exact isHomogeneous_monomial_toExp (E44 idx) _ 6 (E44_deg idx)
  exact pderiv_isHomogeneous hH6 j

private theorem map_eval_seedZ0_univHJac (j : Fin 4) :
    MvPolynomial.map (MvPolynomial.eval seedZ0) (univHJac j) =
      MvPolynomial.map (Int.castRingHom ℂ) (gensZ_H0 j) := by
  have hH : MvPolynomial.map (MvPolynomial.eval seedZ0) (FptMonomials.universalH ℂ) =
      MvPolynomial.map (Int.castRingHom ℂ) seedH := by
    have h1 : MvPolynomial.eval seedZ0 = evalSeedZ.comp (psiPullback ℂ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          psiPullback, MvPolynomial.aeval_C, MvPolynomial.eval_C, evalSeedZ,
          MvPolynomial.algebraMap_eq]
      · intro idx
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          psiPullback, MvPolynomial.aeval_X, MvPolynomial.eval_X, seedZ0]
        have h2 := (map_psiCoord evalSeedZ idx zVars).symm
        rwa [evalSeedZ_zVars] at h2
    rw [h1, ← MvPolynomial.map_map, map_universalH_psiPullback]
    rw [map_psiPoly evalSeedZ zVars, evalSeedZ_zVars, seedH, map_psiPoly (Int.castRingHom ℂ) seedZ]
    have hcast : (fun k : Fin 45 => (Int.castRingHom ℂ) (seedZ k)) = (fun k => (seedZ k : ℂ)) := rfl
    rw [hcast]
  have hg0 : gensZ_H0 j = MvPolynomial.pderiv j seedH := by fin_cases j <;> rfl
  rw [univHJac, hg0, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, hH]

private theorem exists_deltaH0 :
    ∃ δ : FptSymbols.ParamPoly, MvPolynomial.eval seedZ0 δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : FptSymbols.ParamPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 65 →
          ∃ q : Fin 4 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (65 - 5)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 4, q j * MvPolynomial.map θ (univHJac j) :=
  sylvester_degD_surj_of_seed (n := 44) (r := 4) (D := 65)
    (fun _ => 5) (fun _ => by omega) univHJac univHJac_homog seedZ0 (fun e' he' => by
      obtain ⟨q, hqh, hqe⟩ := seed_H0_deg65_homog_mem (K := ℂ) e' he'
      refine ⟨q, fun j => by have := hqh j; fin_cases j <;> exact this,
        hqe.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [map_eval_seedZ0_univHJac j])

/-- Over `K = Frac(ℂ[t])`, EVERY degree-65 monomial in `K[a,b,c,d]` lies homogeneously in the
Jacobian ideal `(∂_0 H_t, ∂_1 H_t, ∂_2 H_t, ∂_3 H_t)` (universal smoothness of `H_t`!). -/
theorem genericH_deg65_homog_mem (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 65) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j : Fin 4, (q j).IsHomogeneous (65 - 5)) ∧
      MvPolynomial.monomial e (1 : K) =
        ∑ j : Fin 4, q j * MvPolynomial.pderiv j FptSymbols.genericH := by
  obtain ⟨δ, hδ0, hlift⟩ := exists_deltaH0
  have hδne : δ ≠ 0 := fun h0 => hδ0 (by rw [h0, map_zero])
  have hunit : IsUnit (algebraMap FptSymbols.ParamPoly K δ) :=
    isUnit_iff_ne_zero.mpr (fun h0 => hδne (IsFractionRing.injective FptSymbols.ParamPoly K (h0.trans (map_zero _).symm)))
  obtain ⟨q, hqh, hqe⟩ := hlift (algebraMap FptSymbols.ParamPoly K) hunit e he
  refine ⟨q, hqh, hqe.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  congr 1
  rw [univHJac, FptSymbols.genericH, ← MvPolynomial.pderiv_map]

/-- Universal `H_t` has no nontrivial Jacobian zero over any field extension `L / K`. -/
theorem genericH_smooth {L : Type*} [Field L] [Algebra K L] (x : Fin 4 → L)
    (hx : ∀ j : Fin 4, MvPolynomial.eval x (MvPolynomial.map (algebraMap K L) (MvPolynomial.pderiv j FptSymbols.genericH)) = 0) :
    x = 0 := by
  ext i
  have hi : (Finsupp.single i 65) 0 + (Finsupp.single i 65) 1 +
      (Finsupp.single i 65) 2 + (Finsupp.single i 65) 3 = 65 := by
    fin_cases i <;> simp
  obtain ⟨q, _, hq⟩ := genericH_deg65_homog_mem (Finsupp.single i 65) hi
  have hev := congrArg (fun p => MvPolynomial.eval x (MvPolynomial.map (algebraMap K L) p)) hq
  simp only [← MvPolynomial.X_pow_eq_monomial, map_pow, MvPolynomial.map_X, map_sum, map_mul,
    MvPolynomial.eval_X, hx, mul_zero, Finset.sum_const_zero] at hev
  exact eq_zero_of_pow_eq_zero hev

theorem evalSeedZ_deltaJac_ne_zero : evalSeedZ deltaJac ≠ 0 := by
  have hmap : evalSeedZ deltaJac = ((evalSeedZ.mapMatrix ((psiJac zVars).submatrix id pivCols))).det :=
    RingHom.map_det evalSeedZ _
  rw [hmap]
  have hsub : evalSeedZ.mapMatrix ((psiJac zVars).submatrix id pivCols) =
      (psiJac (fun j => (seedZ j : ℂ))).submatrix id pivCols := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    exact congrFun (congrFun map_evalSeedZ_psiJac i) (pivCols j)
  rw [hsub]
  exact seed_jac_sub_det_ne_zero_field ℂ

private theorem gensC0ZPoly_homog : ∀ j : Fin 8, (gensC0ZPoly j).IsHomogeneous (degs_C0 j) := by
  intro j
  have hQ2 := polyQ2_isHomogeneous zVars
  have hh := polyCurveH_isHomogeneous zVars
  fin_cases j
  · exact hQ2
  · exact hh
  · exact ((pderiv_isHomogeneous hQ2 0).mul (pderiv_isHomogeneous hh 1)).sub
      ((pderiv_isHomogeneous hQ2 1).mul (pderiv_isHomogeneous hh 0))
  · exact ((pderiv_isHomogeneous hQ2 0).mul (pderiv_isHomogeneous hh 2)).sub
      ((pderiv_isHomogeneous hQ2 2).mul (pderiv_isHomogeneous hh 0))
  · exact ((pderiv_isHomogeneous hQ2 0).mul (pderiv_isHomogeneous hh 3)).sub
      ((pderiv_isHomogeneous hQ2 3).mul (pderiv_isHomogeneous hh 0))
  · exact ((pderiv_isHomogeneous hQ2 1).mul (pderiv_isHomogeneous hh 2)).sub
      ((pderiv_isHomogeneous hQ2 2).mul (pderiv_isHomogeneous hh 1))
  · exact ((pderiv_isHomogeneous hQ2 1).mul (pderiv_isHomogeneous hh 3)).sub
      ((pderiv_isHomogeneous hQ2 3).mul (pderiv_isHomogeneous hh 1))
  · exact ((pderiv_isHomogeneous hQ2 2).mul (pderiv_isHomogeneous hh 3)).sub
      ((pderiv_isHomogeneous hQ2 3).mul (pderiv_isHomogeneous hh 2))

private theorem gensArtZPoly_homog : ∀ j : Fin 4, (gensArtZPoly j).IsHomogeneous (degs_Art j) := by
  intro j
  fin_cases j
  · exact polyQ2_isHomogeneous zVars
  · exact polyCurveH_isHomogeneous zVars
  · change ((3 : ZPoly) • (polyQ1 zVars) ^ 2).IsHomogeneous 4
    rw [smul_eq_C_mul]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (3 : ZPoly)).mul
      (by simpa using (polyQ1_isHomogeneous zVars).pow 2)
  · exact polyG2_isHomogeneous zVars

private theorem map_evalSeedZ_gensC0 (j : Fin 8) :
    MvPolynomial.map evalSeedZ (gensC0ZPoly j) = MvPolynomial.map (Int.castRingHom ℂ) (gensZ_C0 j) := by
  have hQ2 : MvPolynomial.map evalSeedZ (polyQ2 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedQ2 := by
    rw [map_polyQ2 evalSeedZ zVars, evalSeedZ_zVars, seedQ2, map_polyQ2 (Int.castRingHom ℂ) seedZ]; rfl
  have hh : MvPolynomial.map evalSeedZ (polyCurveH zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedCurveH := by
    rw [map_polyCurveH evalSeedZ zVars, evalSeedZ_zVars, seedCurveH, map_polyCurveH (Int.castRingHom ℂ) seedZ]; rfl
  fin_cases j
  · exact hQ2
  · exact hh
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]
  · simp [gensC0ZPoly, gensZ_C0, seedMinor, map_sub, map_mul, ← MvPolynomial.pderiv_map, hQ2, hh]

private theorem map_evalSeedZ_gensArt (j : Fin 4) :
    MvPolynomial.map evalSeedZ (gensArtZPoly j) = MvPolynomial.map (Int.castRingHom ℂ) (gensZ_Art j) := by
  have hQ1 : MvPolynomial.map evalSeedZ (polyQ1 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedQ1 := by
    rw [map_polyQ1 evalSeedZ zVars, evalSeedZ_zVars, seedQ1, map_polyQ1 (Int.castRingHom ℂ) seedZ]; rfl
  have hQ2 : MvPolynomial.map evalSeedZ (polyQ2 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedQ2 := by
    rw [map_polyQ2 evalSeedZ zVars, evalSeedZ_zVars, seedQ2, map_polyQ2 (Int.castRingHom ℂ) seedZ]; rfl
  have hh : MvPolynomial.map evalSeedZ (polyCurveH zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedCurveH := by
    rw [map_polyCurveH evalSeedZ zVars, evalSeedZ_zVars, seedCurveH, map_polyCurveH (Int.castRingHom ℂ) seedZ]; rfl
  have hg2 : MvPolynomial.map evalSeedZ (polyG2 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedG2 := by
    rw [map_polyG2 evalSeedZ zVars, evalSeedZ_zVars, seedG2, map_polyG2 (Int.castRingHom ℂ) seedZ]; rfl
  fin_cases j
  · exact hQ2
  · exact hh
  · change MvPolynomial.map evalSeedZ ((3 : ZPoly) • (polyQ1 zVars) ^ 2) =
      MvPolynomial.map (Int.castRingHom ℂ) ((3 : ℤ) • seedQ1 ^ 2)
    simp only [smul_eq_C_mul, map_mul, map_pow, map_ofNat, hQ1]
  · exact hg2

theorem exists_deltaC0 :
    ∃ δ : ZPoly, evalSeedZ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : ZPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 21 →
          ∃ q : Fin 8 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (21 - degs_C0 j)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 8, q j * MvPolynomial.map θ (gensC0ZPoly j) :=
  sylvester_degD_surj_of_seed degs_C0 (by decide) gensC0ZPoly gensC0ZPoly_homog
    (fun k => (seedZ k : ℂ)) (fun e he => by
      obtain ⟨q, hqh, hqe⟩ := seed_C0_deg21_homog_mem (K := ℂ) e he
      refine ⟨q, hqh, hqe.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      change q j * MvPolynomial.map (Int.castRingHom ℂ) (gensZ_C0 j) =
        q j * MvPolynomial.map evalSeedZ (gensC0ZPoly j)
      rw [map_evalSeedZ_gensC0 j])

theorem exists_deltaArt :
    ∃ δ : ZPoly, evalSeedZ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : ZPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 37 →
          ∃ q : Fin 4 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (37 - degs_Art j)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 4, q j * MvPolynomial.map θ (gensArtZPoly j) :=
  sylvester_degD_surj_of_seed degs_Art (by decide) gensArtZPoly gensArtZPoly_homog
    (fun k => (seedZ k : ℂ)) (fun e he => by
      obtain ⟨q, hqh, hqe⟩ := seed_Art_deg37_homog_mem (K := ℂ) e he
      refine ⟨q, hqh, hqe.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      change q j * MvPolynomial.map (Int.castRingHom ℂ) (gensZ_Art j) =
        q j * MvPolynomial.map evalSeedZ (gensArtZPoly j)
      rw [map_evalSeedZ_gensArt j])

theorem psiJac_mulVec_vPoly : (psiJac zVars).mulVec vPoly = 0 := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨43, by omega⟩ : Fin 45))]
  have h43 : psiJac zVars e ⟨43, by omega⟩ * vPoly ⟨43, by omega⟩ =
      psiJac zVars e ⟨43, by omega⟩ * deltaJac := by simp [vPoly]
  rw [h43]
  have hbij : ∑ j ∈ Finset.univ.erase (⟨43, by omega⟩ : Fin 45), psiJac zVars e j * vPoly j =
      ∑ i : Fin 44, ((psiJac zVars).submatrix id pivCols) e i * vPoly (pivCols i) := by
    refine (Finset.sum_bij (fun i _ => pivCols i) ?_ ?_ ?_ ?_).symm
    · intro i _; exact Finset.mem_erase.mpr ⟨pivCols_ne_43 i, Finset.mem_univ _⟩
    · intro a _ b _ hab; exact pivCols_injective hab
    · intro j hj
      have hne : j.val ≠ 43 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      refine ⟨if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩, Finset.mem_univ _,
        pivCols_of_ne_43 j hne⟩
    · intro i _; rfl
  rw [hbij]
  have hv_piv : ∀ i : Fin 44, vPoly (pivCols i) =
      -(((psiJac zVars).submatrix id pivCols).adjugate.mulVec
        (fun e' => psiJac zVars e' ⟨43, by omega⟩)) i := by
    intro i
    have hne : (pivCols i).val ≠ 43 := fun h => pivCols_ne_43 i (Fin.ext h)
    simp only [vPoly, hne, ↓reduceDIte, pivCols_idx_of_i]
  simp_rw [hv_piv, mul_neg, Finset.sum_neg_distrib]
  have hmul : ∑ i : Fin 44, ((psiJac zVars).submatrix id pivCols) e i *
      (((psiJac zVars).submatrix id pivCols).adjugate.mulVec
        (fun e' => psiJac zVars e' ⟨43, by omega⟩)) i =
      deltaJac * psiJac zVars e ⟨43, by omega⟩ := by
    change (((psiJac zVars).submatrix id pivCols).mulVec
      (((psiJac zVars).submatrix id pivCols).adjugate.mulVec
        (fun e' => psiJac zVars e' ⟨43, by omega⟩))) e = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [hmul]; ring

/-- At `seedZ`, `vPoly` agrees with a nonzero `ℂ`-scalar multiple of `seedTangentZ`. -/
theorem evalSeedZ_vPoly_eq_smul_seedTangentZ :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ j : Fin 45, evalSeedZ (vPoly j) = c * (seedTangentZ j : ℂ) := by
  let c : ℂ := evalSeedZ deltaJac / (seedTangentZ ⟨43, by omega⟩ : ℂ)
  have ht43 : (seedTangentZ ⟨43, by omega⟩ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr seedTangentZ_free_ne_zero
  have hcne : c ≠ 0 := div_ne_zero evalSeedZ_deltaJac_ne_zero ht43
  refine ⟨c, hcne, ?_⟩
  let J0 : Matrix (Fin 44) (Fin 45) ℂ := psiJac (fun k => (seedZ k : ℂ))
  let diff : Fin 45 → ℂ := fun j => evalSeedZ (vPoly j) - c * (seedTangentZ j : ℂ)
  have hdiff43 : diff ⟨43, by omega⟩ = 0 := by
    simp only [diff, vPoly, ↓reduceDIte, c]
    field_simp [ht43]; ring
  have hJdiff : J0.mulVec diff = 0 := by
    ext e
    have hv0 : J0.mulVec (fun j => evalSeedZ (vPoly j)) = 0 := by
      ext e'
      have h0 := congrArg evalSeedZ (congrFun psiJac_mulVec_vPoly e')
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero, Pi.zero_apply] at h0 ⊢
      convert h0 using 2 with j
      congr 1
      exact (congrFun (congrFun map_evalSeedZ_psiJac e') j).symm
    have ht0 : J0.mulVec (fun j => (seedTangentZ j : ℂ)) = 0 := by
      ext e'
      have h0 := congrArg (Int.castRingHom ℂ) (congrFun seed_jac_mulVec_tangentZ e')
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero, Pi.zero_apply] at h0 ⊢
      convert h0 using 2 with j
      congr 1
      exact (congrFun (congrFun (map_psiJac (Int.castRingHom ℂ) seedZ) e') j).symm
    change ∑ j : Fin 45, J0 e j * (evalSeedZ (vPoly j) - c * (seedTangentZ j : ℂ)) = 0
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
    have h1 := congrFun hv0 e
    have h2 := congrFun ht0 e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 h2
    rw [h1, h2, mul_zero, sub_zero]
  have hsub0 : (J0.submatrix id pivCols).mulVec (fun i => diff (pivCols i)) = 0 := by
    ext e
    have h0 := congrFun hJdiff e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨43, by omega⟩ : Fin 45)), hdiff43,
      mul_zero, zero_add] at h0
    rw [← h0]
    refine Finset.sum_bij (fun i _ => pivCols i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_erase.mpr ⟨pivCols_ne_43 i, Finset.mem_univ _⟩
    · intro a _ b _ hab; exact pivCols_injective hab
    · intro j hj
      have hne : j.val ≠ 43 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      exact ⟨if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩, Finset.mem_univ _,
        pivCols_of_ne_43 j hne⟩
    · intro i _; rfl
  have hdet0 : (J0.submatrix id pivCols).det ≠ 0 := seed_jac_sub_det_ne_zero_field ℂ
  have hpiv0 : (fun i : Fin 44 => diff (pivCols i)) = 0 := by
    have hinv := congrArg (fun u => (J0.submatrix id pivCols)⁻¹.mulVec u) hsub0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  intro j
  apply sub_eq_zero.mp
  change diff j = 0
  by_cases hj : j.val = 43
  · have : j = ⟨43, by omega⟩ := Fin.ext hj
    rw [this]; exact hdiff43
  · let i : Fin 44 := if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩
    have := congrFun hpiv0 i
    rwa [pivCols_of_ne_43 j hj] at this

theorem evalSeedZ_testPolyZ_not_mem_artinian :
    MvPolynomial.map evalSeedZ testPolyZ ∉
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map evalSeedZ (gensArtZPoly j)) := by
  obtain ⟨c, hcne, hvc⟩ := evalSeedZ_vPoly_eq_smul_seedTangentZ
  have htest : MvPolynomial.map evalSeedZ testPolyZ =
      c • MvPolynomial.map (Int.castRingHom ℂ) seedTestZ := by
    have hQ1 : MvPolynomial.map evalSeedZ (polyQ1 zVars) = MvPolynomial.map (Int.castRingHom ℂ) seedQ1 := by
      rw [map_polyQ1 evalSeedZ zVars, evalSeedZ_zVars, seedQ1, map_polyQ1 (Int.castRingHom ℂ) seedZ]; rfl
    have hdh : MvPolynomial.map evalSeedZ (polyCurveH vPoly) =
        c • MvPolynomial.map (Int.castRingHom ℂ) seedDhZ := by
      rw [map_polyCurveH, seedDhZ, map_polyCurveH]
      have hA : polyA (fun j => evalSeedZ (vPoly j)) = c • polyA (fun j => (seedTangentZ j : ℂ)) := by
        simp only [polyA, Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hvc]
      have hB : polyB (fun j => evalSeedZ (vPoly j)) = c • polyB (fun j => (seedTangentZ j : ℂ)) := by
        simp only [polyB, Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hvc]
      simp only [polyCurveH, hA, hB, smul_add]
      rfl
    simp only [testPolyZ, seedTestZ, map_mul, map_neg, map_pow, MvPolynomial.map_X, hQ1, hdh,
      mul_smul_comm]
  rw [htest]
  have hspan : Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map evalSeedZ (gensArtZPoly j)) =
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map (Int.castRingHom ℂ) (artinianGensZ j)) := by
    congr 1; ext p
    simp only [Set.mem_range, map_evalSeedZ_gensArt]
    have hgens : ∀ j : Fin 4, gensZ_Art j = artinianGensZ j := by intro j; fin_cases j <;> rfl
    simp_rw [hgens]
  rw [hspan]
  intro hmem
  have h1 : MvPolynomial.map (Int.castRingHom ℂ) seedTestZ ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map (Int.castRingHom ℂ) (artinianGensZ j)) := by
    have := Submodule.smul_mem _ (MvPolynomial.C c⁻¹) hmem
    rw [smul_eq_mul, ← MvPolynomial.smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
    exact this
  exact seed_test_not_mem_artinian ℂ h1

/-! ### Dedekind Integral Closures `O_0`, `O_inf` and Smooth Open Ring `R₁ = O_0[1/s] = R₀[1/s]` -/

end FptNormContactMap

end

theorem solution : FptNormContactMap.SmoothExist1Bundle where
  genericH_deg65_homog_mem := FptNormContactMap.genericH_deg65_homog_mem
  genericH_smooth := fun {_} _ _ x hx => FptNormContactMap.genericH_smooth x hx
  evalSeedZ_deltaJac_ne_zero := FptNormContactMap.evalSeedZ_deltaJac_ne_zero
  exists_deltaC0 := FptNormContactMap.exists_deltaC0
  exists_deltaArt := FptNormContactMap.exists_deltaArt
  psiJac_mulVec_vPoly := FptNormContactMap.psiJac_mulVec_vPoly
  evalSeedZ_vPoly_eq_smul_seedTangentZ := FptNormContactMap.evalSeedZ_vPoly_eq_smul_seedTangentZ
  evalSeedZ_testPolyZ_not_mem_artinian := FptNormContactMap.evalSeedZ_testPolyZ_not_mem_artinian
