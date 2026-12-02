-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_offGraph_poly
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:04:58.476363+00:00
-- url     : https://prove2.me/submissions/5cf42e2c-82b8-4d21-aa0d-ba01926be36f

import Definitions.hex_5d.hex_71.Def_HodgeComputerFPT_NormContactMap_Dominant

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

/-- Simple 1-variable shear `d ↦ d + c` (`a, b, c` fixed), preserving homogeneity. -/
private def shear1 (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R where
  toFun := MvPolynomial.aeval (fun i : Fin 4 =>
    if i = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X i)
  invFun := MvPolynomial.aeval (fun i : Fin 4 =>
    if i = 3 then MvPolynomial.X 3 - MvPolynomial.X 2 else MvPolynomial.X i)
  left_inv p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u i ih =>
      simp only [map_mul, ih, MvPolynomial.aeval_X]
      fin_cases i <;> simp
  right_inv p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u i ih =>
      simp only [map_mul, ih, MvPolynomial.aeval_X]
      fin_cases i <;> simp
  map_add' := map_add _
  map_mul' := map_mul _
  commutes' := MvPolynomial.aeval_C _

private theorem shear1_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous d) :
    (shear1 R p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hdeg : m 0 + m 1 + m 2 + m 3 = d := isHomogeneous_coeff_deg hp (MvPolynomial.mem_support_iff.mp hm)
  have hdef : ∀ q, shear1 R q =
      MvPolynomial.aeval (fun i : Fin 4 => if i = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X i) q :=
    fun _ => rfl
  rw [hdef, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
  have h0 : (MvPolynomial.X 0 ^ m 0 : MvPolynomial (Fin 4) R).IsHomogeneous (m 0) := by
    simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 4)).pow (m 0)
  have h1 : (MvPolynomial.X 1 ^ m 1 : MvPolynomial (Fin 4) R).IsHomogeneous (m 1) := by
    simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 4)).pow (m 1)
  have h2 : (MvPolynomial.X 2 ^ m 2 : MvPolynomial (Fin 4) R).IsHomogeneous (m 2) := by
    simpa using (MvPolynomial.isHomogeneous_X R (2 : Fin 4)).pow (m 2)
  have h3 : ((MvPolynomial.X 3 + MvPolynomial.X 2) ^ m 3 : MvPolynomial (Fin 4) R).IsHomogeneous (m 3) := by
    simpa using ((MvPolynomial.isHomogeneous_X R (3 : Fin 4)).add (MvPolynomial.isHomogeneous_X R (2 : Fin 4))).pow (m 3)
  have hall := (MvPolynomial.isHomogeneous_C (Fin 4) (p.coeff m)).mul (((h0.mul h1).mul h2).mul h3)
  rwa [show 0 + (m 0 + m 1 + m 2 + m 3) = d by omega] at hall

private theorem shear1_symm_isHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous d) :
    ((shear1 R).symm p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hdeg : m 0 + m 1 + m 2 + m 3 = d := isHomogeneous_coeff_deg hp (MvPolynomial.mem_support_iff.mp hm)
  have hdef : ∀ q, (shear1 R).symm q =
      MvPolynomial.aeval (fun i : Fin 4 => if i = 3 then MvPolynomial.X 3 - MvPolynomial.X 2 else MvPolynomial.X i) q :=
    fun _ => rfl
  rw [hdef, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
  have h0 : (MvPolynomial.X 0 ^ m 0 : MvPolynomial (Fin 4) R).IsHomogeneous (m 0) := by
    simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 4)).pow (m 0)
  have h1 : (MvPolynomial.X 1 ^ m 1 : MvPolynomial (Fin 4) R).IsHomogeneous (m 1) := by
    simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 4)).pow (m 1)
  have h2 : (MvPolynomial.X 2 ^ m 2 : MvPolynomial (Fin 4) R).IsHomogeneous (m 2) := by
    simpa using (MvPolynomial.isHomogeneous_X R (2 : Fin 4)).pow (m 2)
  have h3 : ((MvPolynomial.X 3 - MvPolynomial.X 2) ^ m 3 : MvPolynomial (Fin 4) R).IsHomogeneous (m 3) := by
    simpa using ((MvPolynomial.isHomogeneous_X R (3 : Fin 4)).sub (MvPolynomial.isHomogeneous_X R (2 : Fin 4))).pow (m 3)
  have hall := (MvPolynomial.isHomogeneous_C (Fin 4) (p.coeff m)).mul (((h0.mul h1).mul h2).mul h3)
  rwa [show 0 + (m 0 + m 1 + m 2 + m 3) = d by omega] at hall

private theorem shear1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : MvPolynomial (Fin 4) R) :
    shear1 S (MvPolynomial.map φ p) = MvPolynomial.map φ (shear1 R p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C]
    change MvPolynomial.aeval _ (MvPolynomial.C (φ c)) = MvPolynomial.map φ (MvPolynomial.aeval _ (MvPolynomial.C c))
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u i ih =>
    simp only [map_mul, ih, MvPolynomial.map_X]
    congr 1
    change MvPolynomial.aeval (fun j : Fin 4 => if j = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X j) (MvPolynomial.X i) =
      MvPolynomial.map φ (MvPolynomial.aeval (fun j : Fin 4 => if j = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X j) (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    fin_cases i <;> simp

private theorem map_eval_eq_eval_map {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (v : σ → R) (p : MvPolynomial σ R) :
    φ (MvPolynomial.eval v p) = MvPolynomial.eval (φ ∘ v) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add u w hu hw => simp [hu, hw]
  | mul_X u i ih => simp [ih]

private theorem finSuccEquiv_C' {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using
    (MvPolynomial.finSuccEquiv R n).commutes a

private theorem coeff_finSuccEquiv_homog {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous d) (k : ℕ) :
    (k ≤ d → ((MvPolynomial.finSuccEquiv R 3 p).coeff k).IsHomogeneous (d - k)) ∧
    (d < k → (MvPolynomial.finSuccEquiv R 3 p).coeff k = 0) := by
  constructor
  · intro hkd m hm
    rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
    have hdeg := isHomogeneous_coeff_deg hp hm
    have h0 : (Finsupp.cons k m) 0 = k := Finsupp.cons_zero k m
    have h1 : (Finsupp.cons k m) 1 = m 0 := Finsupp.cons_succ 0 k m
    have h2 : (Finsupp.cons k m) 2 = m 1 := Finsupp.cons_succ 1 k m
    have h3 : (Finsupp.cons k m) 3 = m 2 := Finsupp.cons_succ 2 k m
    rw [h0, h1, h2, h3] at hdeg
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    omega
  · intro hdk
    ext m
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_zero]
    by_contra hne
    have hdeg := isHomogeneous_coeff_deg hp hne
    have h0 : (Finsupp.cons k m) 0 = k := Finsupp.cons_zero k m
    rw [h0] at hdeg
    omega

/-- Helper for `exists_sheared_monic_generators`: evaluate the coefficients of `shear1 Q2` and
`shear1 h` at the seed `seedZ` along the line `(a, b, c, d) = (X, 0, 1, 1)`. -/
private theorem sheared_seed_line_evals :
    let eZ := MvPolynomial.finSuccEquiv ZPoly 3
    let ptC : Fin 3 → ZPoly := ![0, 1, 0]
    let Q2shZ : MvPolynomial (Fin 4) ZPoly := shear1 ZPoly (polyQ2 zVars)
    let hshZ : MvPolynomial (Fin 4) ZPoly := shear1 ZPoly (polyCurveH zVars)
    evalSeedZ (MvPolynomial.eval ptC ((eZ Q2shZ).coeff 2)) = -1 ∧
    evalSeedZ (MvPolynomial.eval ptC ((eZ Q2shZ).coeff 1)) = 0 ∧
    evalSeedZ (MvPolynomial.eval ptC ((eZ Q2shZ).coeff 0)) = 1 ∧
    evalSeedZ (MvPolynomial.eval ptC ((eZ hshZ).coeff 3)) = 1 ∧
    evalSeedZ (MvPolynomial.eval ptC ((eZ hshZ).coeff 2)) = 2 ∧
    evalSeedZ (MvPolynomial.eval ptC ((eZ hshZ).coeff 1)) = 0 ∧
    evalSeedZ (MvPolynomial.eval ptC ((eZ hshZ).coeff 0)) = 1 := by
  let Q2Z : MvPolynomial (Fin 4) ZPoly := polyQ2 zVars
  let hZ : MvPolynomial (Fin 4) ZPoly := polyCurveH zVars
  let eZ := MvPolynomial.finSuccEquiv ZPoly 3
  let ptC : Fin 3 → ZPoly := ![0, 1, 0]
  have heval_coeff : ∀ (p : MvPolynomial (Fin 4) ZPoly) (k : ℕ),
      evalSeedZ (MvPolynomial.eval ptC ((eZ (shear1 ZPoly p)).coeff k)) =
        MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)
          ((MvPolynomial.finSuccEquiv ℂ 3 (shear1 ℂ (MvPolynomial.map evalSeedZ p))).coeff k) := by
    intro p k
    have hmap1 : MvPolynomial.map evalSeedZ (shear1 ZPoly p) = shear1 ℂ (MvPolynomial.map evalSeedZ p) :=
      (shear1_map evalSeedZ p).symm
    rw [← hmap1, map_eval_eq_eval_map]
    have hpt : evalSeedZ ∘ ptC = (![0, 1, 0] : Fin 3 → ℂ) := by
      funext i; fin_cases i <;> simp [ptC]
    rw [hpt]
    refine congrArg (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)) ?_
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.finSuccEquiv_coeff_coeff,
      MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_map]
  have hQ2_seed : MvPolynomial.map evalSeedZ Q2Z =
      MvPolynomial.map (Int.castRingHom ℂ) seedQ2 := by
    rw [show Q2Z = polyQ2 zVars from rfl, map_polyQ2, evalSeedZ_zVars]
    change polyQ2 (fun j => (seedZ j : ℂ)) = MvPolynomial.map (Int.castRingHom ℂ) (polyQ2 seedZ)
    rw [map_polyQ2]; rfl
  have hh_seed : MvPolynomial.map evalSeedZ hZ =
      MvPolynomial.map (Int.castRingHom ℂ) seedCurveH := by
    rw [show hZ = polyCurveH zVars from rfl, map_polyCurveH, evalSeedZ_zVars]
    change polyCurveH (fun j => (seedZ j : ℂ)) = MvPolynomial.map (Int.castRingHom ℂ) (polyCurveH seedZ)
    rw [map_polyCurveH]; rfl
  let evalLineZ : MvPolynomial (Fin 4) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1, 1]
  have heval_line_eq : ∀ (p : MvPolynomial (Fin 4) ℤ) (k : ℕ),
      MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)
        ((MvPolynomial.finSuccEquiv ℂ 3 (shear1 ℂ (MvPolynomial.map (Int.castRingHom ℂ) p))).coeff k) =
        ((evalLineZ p).coeff k : ℂ) := by
    let φ1 : MvPolynomial (Fin 4) ℤ →+* Polynomial ℂ :=
      (Polynomial.mapRingHom (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))).comp
        (((MvPolynomial.finSuccEquiv ℂ 3).toRingHom.comp (shear1 ℂ).toRingHom).comp
          (MvPolynomial.map (Int.castRingHom ℂ)))
    let φ2 : MvPolynomial (Fin 4) ℤ →+* Polynomial ℂ :=
      (Polynomial.mapRingHom (Int.castRingHom ℂ)).comp evalLineZ
    have hφ : φ1 = φ2 := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change (MvPolynomial.finSuccEquiv ℂ 3 (shear1 ℂ (MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.C c)))).map
            (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)) = (evalLineZ (MvPolynomial.C c)).map (Int.castRingHom ℂ)
        rw [MvPolynomial.map_C]
        have hshC : shear1 ℂ (MvPolynomial.C ((Int.castRingHom ℂ) c)) = MvPolynomial.C ((Int.castRingHom ℂ) c) :=
          AlgEquiv.commutes (shear1 ℂ) ((Int.castRingHom ℂ) c)
        rw [hshC, finSuccEquiv_C', Polynomial.map_C, MvPolynomial.eval_C]
        change Polynomial.C ((c : ℂ)) =
          (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1, 1] (MvPolynomial.C c)).map (Int.castRingHom ℂ)
        rw [MvPolynomial.eval₂Hom_C, Polynomial.map_C]
        rfl
      · intro i
        change (MvPolynomial.finSuccEquiv ℂ 3 (shear1 ℂ (MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.X i)))).map
            (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ)) = (evalLineZ (MvPolynomial.X i)).map (Int.castRingHom ℂ)
        have hshX : shear1 ℂ (MvPolynomial.X i) =
            if i = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X i :=
          MvPolynomial.aeval_X _ i
        rw [MvPolynomial.map_X, hshX]
        change _ = (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1, 1] (MvPolynomial.X i)).map (Int.castRingHom ℂ)
        rw [MvPolynomial.eval₂Hom_X']
        fin_cases i
        · change Polynomial.map (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))
              (MvPolynomial.finSuccEquiv ℂ 3 (if (0 : Fin 4) = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X 0)) =
            Polynomial.map (Int.castRingHom ℂ) (![Polynomial.X, 0, 1, 1] 0)
          simp only [show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, MvPolynomial.finSuccEquiv_X_zero,
            Polynomial.map_X, Matrix.cons_val_zero]
        · change Polynomial.map (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))
              (MvPolynomial.finSuccEquiv ℂ 3 (if (1 : Fin 4) = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X (Fin.succ 0))) =
            Polynomial.map (Int.castRingHom ℂ) (![Polynomial.X, 0, 1, 1] 1)
          simp only [show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte, MvPolynomial.finSuccEquiv_X_succ,
            Polynomial.map_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Polynomial.C_0, Polynomial.map_zero]
        · change Polynomial.map (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))
              (MvPolynomial.finSuccEquiv ℂ 3 (if (2 : Fin 4) = 3 then MvPolynomial.X 3 + MvPolynomial.X 2 else MvPolynomial.X (Fin.succ 1))) =
            Polynomial.map (Int.castRingHom ℂ) (![Polynomial.X, 0, 1, 1] 2)
          simp only [show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, MvPolynomial.finSuccEquiv_X_succ,
            Polynomial.map_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Polynomial.C_1,
            Polynomial.map_one]
        · change Polynomial.map (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ))
              (MvPolynomial.finSuccEquiv ℂ 3 (if (3 : Fin 4) = 3 then MvPolynomial.X (Fin.succ 2) + MvPolynomial.X (Fin.succ 1) else MvPolynomial.X 3)) =
            Polynomial.map (Int.castRingHom ℂ) (![Polynomial.X, 0, 1, 1] 3)
          simp only [↓reduceIte, map_add, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_add,
            Polynomial.map_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
            Polynomial.C_0, Polynomial.C_1, zero_add, Polynomial.map_one]
    intro p k
    have hc := congrArg (fun f : Polynomial ℂ => f.coeff k) (congrArg (fun f => f p) hφ)
    simp only [φ1, φ2, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, eq_intCast] at hc
    exact hc
  have hevalLineZ_mon : ∀ (e : Fin 4 → ℕ) (c : ℤ),
      evalLineZ (MvPolynomial.monomial (toExp e) c) =
        Polynomial.C (if e 1 = 0 then c else 0) * Polynomial.X ^ (e 0) := by
    intro e c
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_four]
    simp only [toExp_apply, map_mul, map_pow, evalLineZ, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    by_cases h1 : e 1 = 0
    · rw [h1]; simp
    · simp [h1, zero_pow h1]
  have hQ2_line : evalLineZ seedQ2 = -(Polynomial.X ^ 2) + 1 := by
    change evalLineZ (polyQ2 seedZ) = _
    have hcQ2 : ∀ i : Fin 5, (if Q2Mons i 1 = 0 then seedZ ⟨5 + i.val, by omega⟩ else 0) =
        if i = 1 then 1 else if i = 4 then -1 else 0 := by decide
    have heQ2 : ∀ i : Fin 5, Q2Mons i 0 = if i = 4 then 2 else 0 := by decide
    rw [polyQ2, map_add, map_sum, hevalLineZ_mon]
    simp_rw [hevalLineZ_mon, hcQ2, heQ2]
    rw [Fin.sum_univ_five]
    simp
    ring
  have hh_line : evalLineZ seedCurveH = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 1 := by
    change evalLineZ (polyA seedZ + polyB seedZ) = _
    have hcA : ∀ i : Fin 8, (if AMons i 1 = 0 then seedZ ⟨29 + i.val, by omega⟩ else 0) =
        if i = 5 then -1 else if i = 6 then 1 else if i = 7 then 1 else 0 := by decide
    have heA : ∀ i : Fin 8, AMons i 0 =
        if i = 4 then 1 else if i = 5 then 1 else if i = 6 then 1 else if i = 7 then 3 else 0 := by decide
    have hcB : ∀ i : Fin 8, (if BMons i 1 = 0 then seedZ ⟨37 + i.val, by omega⟩ else 0) =
        if i = 1 then 1 else if i = 6 then 1 else if i = 7 then 1 else 0 := by decide
    have heB : ∀ i : Fin 8, BMons i 0 =
        if i = 6 then 2 else if i = 7 then 2 else 0 := by decide
    rw [map_add, polyA, polyB, map_sum, map_sum]
    simp_rw [hevalLineZ_mon, hcA, heA, hcB, heB]
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heval_coeff Q2Z 2, hQ2_seed, heval_line_eq seedQ2 2, hQ2_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · rw [heval_coeff Q2Z 1, hQ2_seed, heval_line_eq seedQ2 1, hQ2_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · rw [heval_coeff Q2Z 0, hQ2_seed, heval_line_eq seedQ2 0, hQ2_line]
    simp [Polynomial.coeff_X_pow]
  · rw [heval_coeff hZ 3, hh_seed, heval_line_eq seedCurveH 3, hh_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · rw [heval_coeff hZ 2, hh_seed, heval_line_eq seedCurveH 2, hh_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · rw [heval_coeff hZ 1, hh_seed, heval_line_eq seedCurveH 1, hh_line]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · rw [heval_coeff hZ 0, hh_seed, heval_line_eq seedCurveH 0, hh_line]
    simp [Polynomial.coeff_X_pow]

/-- Step 1 of the off-graph divisor construction: in sheared coordinates `(a, b, c, d + c)`,
construct homogeneous generators `Q2_monic` (degree 2, `a²`-coeff = `1`) and `R_monic`
(degree 6, no `a`, `c⁶`-coeff = `1`, from the 3-term resultant `R₃` whose `c⁶`-coeff evaluates
to `8 ≠ 0` at `seedZ`) inside `(shear1 Q2_L, shear1 h_L)`. -/
private theorem exists_sheared_monic_generators :
    ∃ (Q2_monic R_monic : MvPolynomial (Fin 4) LGamma),
      Q2_monic.IsHomogeneous 2 ∧
      R_monic.IsHomogeneous 6 ∧
      Q2_monic.coeff (Finsupp.single 0 2) = 1 ∧
      R_monic.coeff (Finsupp.single 2 6) = 1 ∧
      (∀ m ∈ R_monic.support, m 0 = 0) ∧
      Q2_monic ∈ Ideal.span ({shear1 LGamma Q2_L, shear1 LGamma h_L} : Set (MvPolynomial (Fin 4) LGamma)) ∧
      R_monic ∈ Ideal.span ({shear1 LGamma Q2_L, shear1 LGamma h_L} : Set (MvPolynomial (Fin 4) LGamma)) := by
  classical
  let Q2Z : MvPolynomial (Fin 4) ZPoly := polyQ2 zVars
  let hZ : MvPolynomial (Fin 4) ZPoly := polyCurveH zVars
  let Q2shZ : MvPolynomial (Fin 4) ZPoly := shear1 ZPoly Q2Z
  let hshZ : MvPolynomial (Fin 4) ZPoly := shear1 ZPoly hZ
  let Q2shL : MvPolynomial (Fin 4) LGamma := shear1 LGamma Q2_L
  let hshL : MvPolynomial (Fin 4) LGamma := shear1 LGamma h_L
  have hQ2sh_map : MvPolynomial.map (algebraMap ZPoly LGamma) Q2shZ = Q2shL := by
    rw [← shear1_map, show MvPolynomial.map (algebraMap ZPoly LGamma) Q2Z = Q2_L from map_polyQ2 _ _]
  have hhsh_map : MvPolynomial.map (algebraMap ZPoly LGamma) hshZ = hshL := by
    rw [← shear1_map, show MvPolynomial.map (algebraMap ZPoly LGamma) hZ = h_L from map_polyCurveH _ _]
  have hQ2shL_hom : Q2shL.IsHomogeneous 2 := shear1_isHomogeneous (polyQ2_isHomogeneous _)
  have hhshL_hom : hshL.IsHomogeneous 3 := shear1_isHomogeneous (polyCurveH_isHomogeneous _)
  let eZ := MvPolynomial.finSuccEquiv ZPoly 3
  let eL := MvPolynomial.finSuccEquiv LGamma 3
  let ptC : Fin 3 → ZPoly := ![0, 1, 0]
  let q2_2Z : ZPoly := MvPolynomial.eval ptC ((eZ Q2shZ).coeff 2)
  let q2_1Z : ZPoly := MvPolynomial.eval ptC ((eZ Q2shZ).coeff 1)
  let q2_0Z : ZPoly := MvPolynomial.eval ptC ((eZ Q2shZ).coeff 0)
  let h_3Z : ZPoly := MvPolynomial.eval ptC ((eZ hshZ).coeff 3)
  let h_2Z : ZPoly := MvPolynomial.eval ptC ((eZ hshZ).coeff 2)
  let h_1Z : ZPoly := MvPolynomial.eval ptC ((eZ hshZ).coeff 1)
  let h_0Z : ZPoly := MvPolynomial.eval ptC ((eZ hshZ).coeff 0)
  have hq2_2_eval : evalSeedZ q2_2Z = -1 := sheared_seed_line_evals.1
  have hq2_1_eval : evalSeedZ q2_1Z = 0 := sheared_seed_line_evals.2.1
  have hq2_0_eval : evalSeedZ q2_0Z = 1 := sheared_seed_line_evals.2.2.1
  have hh_3_eval : evalSeedZ h_3Z = 1 := sheared_seed_line_evals.2.2.2.1
  have hh_2_eval : evalSeedZ h_2Z = 2 := sheared_seed_line_evals.2.2.2.2.1
  have hh_1_eval : evalSeedZ h_1Z = 0 := sheared_seed_line_evals.2.2.2.2.2.1
  have hh_0_eval : evalSeedZ h_0Z = 1 := sheared_seed_line_evals.2.2.2.2.2.2
  let c2 : LGamma := Q2shL.coeff (Finsupp.single 0 2)
  have hC2_eq : (eL Q2shL).coeff 2 = MvPolynomial.C c2 := by
    have hdeg0 : ((eL Q2shL).coeff 2).IsHomogeneous 0 := (coeff_finSuccEquiv_homog hQ2shL_hom 2).1 le_rfl
    ext m
    by_cases hm : m = 0
    · subst hm
      rw [MvPolynomial.coeff_C]; simp only [↓reduceIte]
      change ((MvPolynomial.finSuccEquiv LGamma 3 Q2shL).coeff 2).coeff 0 = Q2shL.coeff (Finsupp.single 0 2)
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      refine congrArg Q2shL.coeff (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp
      · exact (Finsupp.cons_succ (0 : Fin 3) 2 0).trans (by simp)
      · exact (Finsupp.cons_succ (1 : Fin 3) 2 0).trans (by simp)
      · exact (Finsupp.cons_succ (2 : Fin 3) 2 0).trans (by simp)
    · have hm' : (0 : Fin 3 →₀ ℕ) ≠ m := Ne.symm hm
      rw [MvPolynomial.coeff_C]; simp only [hm', ↓reduceIte]
      by_contra hne
      have hdeg := hdeg0 hne
      rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
      exact hm (Finsupp.ext fun i => if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
  have hc2_eq : c2 = algebraMap ZPoly LGamma q2_2Z := by
    have hevL : MvPolynomial.eval (![0, 1, 0] : Fin 3 → LGamma) ((eL Q2shL).coeff 2) = c2 := by
      rw [hC2_eq, MvPolynomial.eval_C]
    rw [← hevL, map_eval_eq_eval_map]
    have hptL : (algebraMap ZPoly LGamma) ∘ ptC = (![0, 1, 0] : Fin 3 → LGamma) := by
      funext i; fin_cases i <;> simp [ptC]
    rw [hptL]
    refine congrArg (MvPolynomial.eval (![0, 1, 0] : Fin 3 → LGamma)) ?_
    ext m
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_map,
      MvPolynomial.finSuccEquiv_coeff_coeff, ← hQ2sh_map, MvPolynomial.coeff_map]
  have hc2_ne : c2 ≠ 0 := by
    rw [hc2_eq]
    intro h0
    have hZ0 : q2_2Z = 0 := IsFractionRing.injective ZPoly LGamma (h0.trans (map_zero _).symm)
    rw [hZ0, map_zero] at hq2_2_eval
    norm_num at hq2_2_eval
  let c1 : MvPolynomial (Fin 3) LGamma := c2⁻¹ • (eL Q2shL).coeff 1
  let c0 : MvPolynomial (Fin 3) LGamma := c2⁻¹ • (eL Q2shL).coeff 0
  let h3 : MvPolynomial (Fin 3) LGamma := (eL hshL).coeff 3
  let h2 : MvPolynomial (Fin 3) LGamma := (eL hshL).coeff 2
  let h1 : MvPolynomial (Fin 3) LGamma := (eL hshL).coeff 1
  let h0 : MvPolynomial (Fin 3) LGamma := (eL hshL).coeff 0
  let r1 : MvPolynomial (Fin 3) LGamma := h1 - c1 * h2 + (c1 ^ 2 - c0) * h3
  let r0 : MvPolynomial (Fin 3) LGamma := h0 - c0 * h2 + c1 * c0 * h3
  let R3 : MvPolynomial (Fin 3) LGamma := r0 ^ 2 - c1 * r0 * r1 + c0 * r1 ^ 2
  have hc1_hom : c1.IsHomogeneous 1 := by
    rw [show c1 = MvPolynomial.C c2⁻¹ * (eL Q2shL).coeff 1 from MvPolynomial.smul_eq_C_mul _ _]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) c2⁻¹).mul
      ((coeff_finSuccEquiv_homog hQ2shL_hom 1).1 (by omega))
  have hc0_hom : c0.IsHomogeneous 2 := by
    rw [show c0 = MvPolynomial.C c2⁻¹ * (eL Q2shL).coeff 0 from MvPolynomial.smul_eq_C_mul _ _]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) c2⁻¹).mul
      ((coeff_finSuccEquiv_homog hQ2shL_hom 0).1 (by omega))
  have hh3_hom : h3.IsHomogeneous 0 := (coeff_finSuccEquiv_homog hhshL_hom 3).1 (by omega)
  have hh2_hom : h2.IsHomogeneous 1 := (coeff_finSuccEquiv_homog hhshL_hom 2).1 (by omega)
  have hh1_hom : h1.IsHomogeneous 2 := (coeff_finSuccEquiv_homog hhshL_hom 1).1 (by omega)
  have hh0_hom : h0.IsHomogeneous 3 := (coeff_finSuccEquiv_homog hhshL_hom 0).1 (by omega)
  have hr1_hom : r1.IsHomogeneous 2 := by
    have h12 : (c1 * h2).IsHomogeneous 2 := by simpa using hc1_hom.mul hh2_hom
    have hc1sq : (c1 ^ 2).IsHomogeneous 2 := by simpa using hc1_hom.pow 2
    have h3t : ((c1 ^ 2 - c0) * h3).IsHomogeneous 2 := by simpa using (hc1sq.sub hc0_hom).mul hh3_hom
    exact (hh1_hom.sub h12).add h3t
  have hr0_hom : r0.IsHomogeneous 3 := by
    have h02 : (c0 * h2).IsHomogeneous 3 := by simpa using hc0_hom.mul hh2_hom
    have h10 : (c1 * c0).IsHomogeneous 3 := by simpa using hc1_hom.mul hc0_hom
    have h3t : (c1 * c0 * h3).IsHomogeneous 3 := by simpa using h10.mul hh3_hom
    exact (hh0_hom.sub h02).add h3t
  have hR3_hom : R3.IsHomogeneous 6 := by
    have t1 : (r0 ^ 2).IsHomogeneous 6 := by simpa using hr0_hom.pow 2
    have t2 : (c1 * r0 * r1).IsHomogeneous 6 := by
      have := (hc1_hom.mul hr0_hom).mul hr1_hom
      simpa using this
    have t3 : (c0 * r1 ^ 2).IsHomogeneous 6 := by
      have := hc0_hom.mul (hr1_hom.pow 2)
      simpa using this
    exact (t1.sub t2).add t3
  let Q2_monic : MvPolynomial (Fin 4) LGamma := c2⁻¹ • Q2shL
  have heL_Q2 : eL Q2_monic = Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
    apply Polynomial.ext
    intro k
    have hsm : (eL Q2_monic).coeff k = c2⁻¹ • (eL Q2shL).coeff k := by
      rw [show Q2_monic = MvPolynomial.C c2⁻¹ * Q2shL from MvPolynomial.smul_eq_C_mul _ _,
        map_mul, finSuccEquiv_C', Polynomial.coeff_C_mul, ← MvPolynomial.smul_eq_C_mul]
    rw [hsm]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    match k with
    | 0 => simp [c0]
    | 1 => simp [c1]
    | 2 =>
      simp only [hC2_eq, MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hc2_ne, map_one,
        ↓reduceIte, mul_zero, add_zero, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide]
    | n + 3 =>
      have hz : (eL Q2shL).coeff (n + 3) = 0 := (coeff_finSuccEquiv_homog hQ2shL_hom (n + 3)).2 (by omega)
      simp [hz]
  have heL_h : eL hshL = Polynomial.C h3 * Polynomial.X ^ 3 + Polynomial.C h2 * Polynomial.X ^ 2 +
      Polynomial.C h1 * Polynomial.X + Polynomial.C h0 := by
    apply Polynomial.ext
    intro k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    match k with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | 2 => simp [h2]
    | 3 => simp [h3]
    | n + 4 =>
      have hz : (eL hshL).coeff (n + 4) = 0 := (coeff_finSuccEquiv_homog hhshL_hom (n + 4)).2 (by omega)
      simp [hz]
  let R4 : MvPolynomial (Fin 4) LGamma := MvPolynomial.rename Fin.succ R3
  have hQ2m_mem : Q2_monic ∈ Ideal.span ({Q2shL, hshL} : Set (MvPolynomial (Fin 4) LGamma)) := by
    rw [show Q2_monic = MvPolynomial.C c2⁻¹ * Q2shL from MvPolynomial.smul_eq_C_mul _ _]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have hR4_mem : R4 ∈ Ideal.span ({Q2shL, hshL} : Set (MvPolynomial (Fin 4) LGamma)) := by
    have hpoly_id : Polynomial.C R3 =
        (Polynomial.C r0 - Polynomial.C r1 * (Polynomial.X + Polynomial.C c1)) *
          (eL hshL - (Polynomial.C h3 * Polynomial.X + Polynomial.C (h2 - c1 * h3)) * eL Q2_monic) +
        Polynomial.C (r1 ^ 2) * eL Q2_monic := by
      rw [heL_Q2, heL_h]
      simp only [R3, r1, r0, map_sub, map_add, map_mul, map_pow]
      ring
    have h4 : R4 = eL.symm (Polynomial.C R3) := by
      apply eL.injective
      rw [eL.apply_symm_apply]
      change eL (MvPolynomial.rename Fin.succ R3) = Polynomial.C R3
      induction R3 using MvPolynomial.induction_on with
      | C a => simp only [eL, MvPolynomial.rename_C, finSuccEquiv_C']
      | add u v hu hv => simp [eL, map_add, hu, hv]
      | mul_X u i ih => simp [eL, map_mul, ih, MvPolynomial.finSuccEquiv_X_succ]
    rw [h4, hpoly_id, map_add, map_mul, map_mul, eL.symm_apply_apply]
    have hB : eL.symm (eL hshL - (Polynomial.C h3 * Polynomial.X + Polynomial.C (h2 - c1 * h3)) * eL Q2_monic) ∈
        Ideal.span ({Q2shL, hshL} : Set (MvPolynomial (Fin 4) LGamma)) := by
      have hB_eq : eL.symm (eL hshL - (Polynomial.C h3 * Polynomial.X + Polynomial.C (h2 - c1 * h3)) * eL Q2_monic) =
          hshL - eL.symm (Polynomial.C h3 * Polynomial.X + Polynomial.C (h2 - c1 * h3)) * Q2_monic := by
        rw [eq_sub_iff_add_eq]
        apply eL.injective
        rw [map_add eL, map_mul eL, eL.apply_symm_apply, eL.apply_symm_apply]
        exact sub_add_cancel (G := Polynomial (MvPolynomial (Fin 3) LGamma)) (eL hshL)
          ((Polynomial.C h3 * Polynomial.X + Polynomial.C (h2 - c1 * h3)) * eL Q2_monic)
      rw [hB_eq]
      have hh_mem : hshL ∈ Ideal.span ({Q2shL, hshL} : Set (MvPolynomial (Fin 4) LGamma)) :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      exact Ideal.sub_mem _ hh_mem (Ideal.mul_mem_left _ _ hQ2m_mem)
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hB) (Ideal.mul_mem_left _ _ hQ2m_mem)
  let c6 : LGamma := R3.coeff (Finsupp.single 1 6)
  have hc6_ne : c6 ≠ 0 := by
    have hev_eq : MvPolynomial.eval (![0, 1, 0] : Fin 3 → LGamma) R3 = c6 := by
      rw [R3.as_sum, map_sum]
      rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 3) 6)]
      · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
        simp [c6]
      · intro m hm hne
        have hdeg := hR3_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons]
        by_cases h0 : m 0 = 0
        · by_cases h2 : m 2 = 0
          · exfalso; apply hne; ext i; fin_cases i <;> simp [h0, h2]; omega
          · rw [zero_pow h2, mul_zero, mul_zero]
        · rw [zero_pow h0, zero_mul, zero_mul, mul_zero]
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    have hev_coeff_L : ∀ (pZ : MvPolynomial (Fin 4) ZPoly) (pL : MvPolynomial (Fin 4) LGamma)
        (hp : MvPolynomial.map (algebraMap ZPoly LGamma) pZ = pL) (k : ℕ),
        MvPolynomial.eval (![0, 1, 0] : Fin 3 → LGamma) ((eL pL).coeff k) =
          algebraMap ZPoly LGamma (MvPolynomial.eval ptC ((eZ pZ).coeff k)) := by
      intro pZ pL hp k
      rw [map_eval_eq_eval_map]
      have hptL : (algebraMap ZPoly LGamma) ∘ ptC = (![0, 1, 0] : Fin 3 → LGamma) := by
        funext i; fin_cases i <;> simp [ptC]
      rw [hptL]
      refine congrArg (MvPolynomial.eval (![0, 1, 0] : Fin 3 → LGamma)) ?_
      ext m
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_map,
        MvPolynomial.finSuccEquiv_coeff_coeff, ← hp, MvPolynomial.coeff_map]
    let r1Z : ZPoly := q2_2Z ^ 2 * h_1Z - q2_2Z * q2_1Z * h_2Z + (q2_1Z ^ 2 - q2_2Z * q2_0Z) * h_3Z
    let r0Z : ZPoly := q2_2Z ^ 2 * h_0Z - q2_2Z * q2_0Z * h_2Z + q2_1Z * q2_0Z * h_3Z
    let R3Z : ZPoly := q2_2Z * r0Z ^ 2 - q2_1Z * r0Z * r1Z + q2_0Z * r1Z ^ 2
    have hR3_clear : c2 ^ 5 * c6 = algebraMap ZPoly LGamma R3Z := by
      rw [← hev_eq]
      simp only [R3, r1, r0, c1, c0, h3, h2, h1, h0, MvPolynomial.smul_eq_C_mul,
        map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C,
        hev_coeff_L Q2shZ Q2shL hQ2sh_map, hev_coeff_L hshZ hshL hhsh_map]
      simp only [R3Z, r1Z, r0Z, q2_2Z, q2_1Z, q2_0Z, h_3Z, h_2Z, h_1Z, h_0Z,
        map_sub, map_add, map_mul, map_pow, ← hc2_eq]
      field_simp [hc2_ne]
    intro h0
    rw [h0, mul_zero] at hR3_clear
    have hZ0 : R3Z = 0 := IsFractionRing.injective ZPoly LGamma (hR3_clear.symm.trans (map_zero _).symm)
    have hev0 := congrArg evalSeedZ hZ0
    simp only [R3Z, r1Z, r0Z, map_sub, map_add, map_mul, map_pow, map_zero,
      hq2_2_eval, hq2_1_eval, hq2_0_eval, hh_3_eval, hh_2_eval, hh_1_eval, hh_0_eval] at hev0
    norm_num at hev0
  let R_monic : MvPolynomial (Fin 4) LGamma := c6⁻¹ • R4
  have hQ2m_hom : Q2_monic.IsHomogeneous 2 := by
    rw [show Q2_monic = MvPolynomial.C c2⁻¹ * Q2shL from MvPolynomial.smul_eq_C_mul _ _]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c2⁻¹).mul hQ2shL_hom
  have hR4_hom : R4.IsHomogeneous 6 := by
    rw [show R4 = MvPolynomial.rename Fin.succ R3 from rfl, R3.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    rw [MvPolynomial.rename_monomial]
    apply MvPolynomial.isHomogeneous_monomial
    have hdeg := hR3_hom (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [exp_degree_eq]
    have hms : ∀ j : Fin 3, (Finsupp.mapDomain Fin.succ m) j.succ = m j :=
      fun j => Finsupp.mapDomain_apply (Fin.succ_injective 3) m j
    have hm0' : (Finsupp.mapDomain Fin.succ m) 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range m 0 (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)
    rw [hm0']
    change 0 + (Finsupp.mapDomain Fin.succ m) (Fin.succ 0) +
        (Finsupp.mapDomain Fin.succ m) (Fin.succ 1) + (Finsupp.mapDomain Fin.succ m) (Fin.succ 2) = 6
    rw [hms 0, hms 1, hms 2]; omega
  have hRm_hom : R_monic.IsHomogeneous 6 := by
    rw [show R_monic = MvPolynomial.C c6⁻¹ * R4 from MvPolynomial.smul_eq_C_mul _ _]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c6⁻¹).mul hR4_hom
  have hQ2m_a2 : Q2_monic.coeff (Finsupp.single 0 2) = 1 := by
    simp [Q2_monic, c2, inv_mul_cancel₀ hc2_ne]
  have hRm_c6 : R_monic.coeff (Finsupp.single 2 6) = 1 := by
    have hR4_c6 : R4.coeff (Finsupp.single 2 6) = c6 := by
      have h1 : Finsupp.single (2 : Fin 4) 6 = Finsupp.mapDomain Fin.succ (Finsupp.single (1 : Fin 3) 6) := by
        rw [Finsupp.mapDomain_single]; rfl
      rw [h1, show R4 = MvPolynomial.rename Fin.succ R3 from rfl,
        MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective 3)]
    simp [R_monic, hR4_c6, inv_mul_cancel₀ hc6_ne]
  have hRm_no_a : ∀ m ∈ R_monic.support, m 0 = 0 := by
    intro m hm
    have hne : R_monic.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hne4 : R4.coeff m ≠ 0 := fun h0 => hne (by simp [R_monic, h0])
    by_contra hm0
    have hnotin : m ∉ Set.range (Finsupp.mapDomain Fin.succ) := by
      rintro ⟨n, rfl⟩
      exact hm0 (Finsupp.mapDomain_of_notMem_range n 0 (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj))
    have hz : R4.coeff m = 0 := by
      rw [show R4 = MvPolynomial.rename Fin.succ R3 from rfl, R3.as_sum, map_sum, mv_coeff_sum]
      apply Finset.sum_eq_zero; intro n _
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
      have hne' : Finsupp.mapDomain Fin.succ n ≠ m := fun h => hnotin ⟨n, h⟩
      simp [hne']
    exact hne4 hz
  have hRm_mem : R_monic ∈ Ideal.span ({Q2shL, hshL} : Set (MvPolynomial (Fin 4) LGamma)) := by
    rw [show R_monic = MvPolynomial.C c6⁻¹ * R4 from MvPolynomial.smul_eq_C_mul _ _]
    exact Ideal.mul_mem_left _ _ hR4_mem
  exact ⟨Q2_monic, R_monic, hQ2m_hom, hRm_hom, hQ2m_a2, hRm_c6, hRm_no_a, hQ2m_mem, hRm_mem⟩

/-- Existence of a nonzero homogeneous `K`-polynomial `F₀` in `(Q2_L, h_L)` proved via the
sheared monic generators `(Q2_monic, R_monic)` and `O(D²) < Θ(D³)` pigeonhole over `K`. -/
private theorem exists_offGraph_poly_raw :
    ∃ (D : ℕ) (F0 : MvPolynomial (Fin 4) K),
      0 < D ∧ F0 ≠ 0 ∧ F0.IsHomogeneous D ∧
      MvPolynomial.map kToLGamma F0 ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) := by
  classical
  let Q2shL : MvPolynomial (Fin 4) LGamma := shear1 LGamma Q2_L
  let hshL : MvPolynomial (Fin 4) LGamma := shear1 LGamma h_L
  let I_sh : Ideal (MvPolynomial (Fin 4) LGamma) := Ideal.span {Q2shL, hshL}
  obtain ⟨Q2_monic, R_monic, hQ2m_hom, hRm_hom, hQ2m_a2, hRm_c6, hRm_no_a, hQ2m_I, hRm_I⟩ :=
    exists_sheared_monic_generators
  -- Build a finite `KtField`-spanning set `e : Fin r → LGamma` and clear all structure constants +
  -- coefficients of `Q2_monic, R_monic` with a single `g0 ∈ Polynomial K` (`g0 ≠ 0`)!
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  have hfgL : (⊤ : Submodule KtField LGamma).FG := Module.Finite.fg_top
  obtain ⟨BL, hBL⟩ := hfgL
  let r : ℕ := BL.card
  let e : Fin r → LGamma := fun i => (BL.equivFin.symm i).1
  have he_span : ∀ x : LGamma, ∃ u : Fin r → KtField, x = ∑ i : Fin r, ktToLGamma (u i) * e i := by
    intro x
    have hx : x ∈ Submodule.span KtField (BL : Set LGamma) := by rw [hBL]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨f, hf⟩ := hx
    refine ⟨fun i => f (BL.equivFin.symm i), ?_⟩
    rw [← hf, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ _ (fun i => zero_smul KtField i.1)]
    exact (Fintype.sum_equiv BL.equivFin.symm _ _ (fun i => by
      simp only [e, Algebra.smul_def]; rfl)).symm
  -- Express `1`, `e i * e j`, and every coeff of `Q2_monic` and `R_monic` in the spanning set `e`:
  choose u1 hu1 using he_span 1
  choose uMul huMul using fun p : Fin r × Fin r => he_span (e p.1 * e p.2)
  let Scoef : Finset LGamma :=
    (Q2_monic.support.image Q2_monic.coeff) ∪ (R_monic.support.image R_monic.coeff)
  choose uCoef huCoef using fun x : Scoef => he_span x.1
  -- Clear denominators of every `KtField` scalar into `Polynomial K`:
  have hfrac_kt : ∀ u : KtField, ∃ (n d : Polynomial K), d ≠ 0 ∧
      algebraMap (Polynomial K) KtField d * u = algebraMap (Polynomial K) KtField n := by
    intro u
    obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) u
    exact ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, IsLocalization.mk'_spec' KtField n d⟩
  choose n1 d1 hd1 hEq1 using fun i => hfrac_kt (u1 i)
  choose nM dM hdM hEqM using fun p : (Fin r × Fin r) × Fin r => hfrac_kt (uMul p.1 p.2)
  choose nC dC hdC hEqC using fun p : Scoef × Fin r => hfrac_kt (uCoef p.1 p.2)
  let g0 : Polynomial K :=
    (∏ i : Fin r, d1 i) * (∏ p : (Fin r × Fin r) × Fin r, dM p) * (∏ p : Scoef × Fin r, dC p)
  have hg0_ne : g0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hd1 i)
      (Finset.prod_ne_zero_iff.mpr fun p _ => hdM p))
      (Finset.prod_ne_zero_iff.mpr fun p _ => hdC p)
  have hg0L_ne : polyKToLGamma g0 ≠ 0 := fun h0 => hg0_ne (tParamL_transcendental (h0.trans (map_zero _).symm))
  have hclear_prod : ∀ {ι : Type} [Fintype ι] (dF : ι → Polynomial K) (nF : ι → Polynomial K)
      (uF : ι → KtField) (hEq : ∀ i, algebraMap (Polynomial K) KtField (dF i) * uF i = algebraMap (Polynomial K) KtField (nF i))
      (mulRest : Polynomial K) (i : ι),
      ∃ num : Polynomial K,
        polyKToLGamma (mulRest * ∏ j : ι, dF j) * ktToLGamma (uF i) = polyKToLGamma num := by
    intro ι _ dF nF uF hEq mulRest i
    refine ⟨mulRest * (∏ j ∈ Finset.univ.erase i, dF j) * nF i, ?_⟩
    have hsplit : ∏ j : ι, dF j = dF i * ∏ j ∈ Finset.univ.erase i, dF j :=
      (Finset.mul_prod_erase Finset.univ dF (Finset.mem_univ i)).symm
    have hEqL := congrArg ktToLGamma (hEq i)
    rw [map_mul, ktToLGamma_algebraMap_poly, ktToLGamma_algebraMap_poly] at hEqL
    rw [hsplit, map_mul, map_mul, map_mul, map_mul]
    calc
      polyKToLGamma mulRest * (polyKToLGamma (dF i) * polyKToLGamma (∏ j ∈ Finset.univ.erase i, dF j)) *
          ktToLGamma (uF i)
        = polyKToLGamma mulRest * polyKToLGamma (∏ j ∈ Finset.univ.erase i, dF j) *
            (polyKToLGamma (dF i) * ktToLGamma (uF i)) := by ring
      _ = polyKToLGamma mulRest * polyKToLGamma (∏ j ∈ Finset.univ.erase i, dF j) * polyKToLGamma (nF i) := by
          rw [hEqL]
  have h1_clear : ∀ i : Fin r, ∃ num : Polynomial K, polyKToLGamma g0 * ktToLGamma (u1 i) = polyKToLGamma num := by
    intro i
    obtain ⟨num, hnum⟩ := hclear_prod d1 n1 u1 hEq1 ((∏ p, dM p) * (∏ p, dC p)) i
    refine ⟨num, ?_⟩
    rw [show g0 = ((∏ p, dM p) * (∏ p, dC p)) * ∏ j, d1 j by simp only [g0]; ring]
    exact hnum
  have hM_clear : ∀ p : (Fin r × Fin r) × Fin r, ∃ num : Polynomial K,
      polyKToLGamma g0 * ktToLGamma (uMul p.1 p.2) = polyKToLGamma num := by
    intro p
    obtain ⟨num, hnum⟩ := hclear_prod dM nM (fun q => uMul q.1 q.2) hEqM ((∏ i, d1 i) * (∏ q, dC q)) p
    refine ⟨num, ?_⟩
    rw [show g0 = ((∏ i, d1 i) * (∏ q, dC q)) * ∏ q, dM q by simp only [g0]; ring]
    exact hnum
  have hC_clear : ∀ p : Scoef × Fin r, ∃ num : Polynomial K,
      polyKToLGamma g0 * ktToLGamma (uCoef p.1 p.2) = polyKToLGamma num := by
    intro p
    obtain ⟨num, hnum⟩ := hclear_prod dC nC (fun q => uCoef q.1 q.2) hEqC ((∏ i, d1 i) * (∏ q, dM q)) p
    refine ⟨num, ?_⟩
    exact hnum
  choose p1 hp1 using h1_clear
  choose pM hpM using hM_clear
  choose pC hpC using hC_clear
  let N0 : ℕ := max g0.natDegree
    (max (Finset.univ.sup fun i => (p1 i).natDegree)
      (max (Finset.univ.sup fun p => (pM p).natDegree)
        (Finset.univ.sup fun p => (pC p).natDegree))) + 1
  -- Define `W_mem k x` = `x` has the form `g0^(-k) * ∑ i, p_i(t) * e_i` with `deg p_i ≤ k * N0`:
  let W_mem (k : ℕ) (x : LGamma) : Prop :=
    ∃ q : Fin r → Polynomial K,
      (∀ i, (q i).natDegree ≤ k * N0) ∧
      (polyKToLGamma g0) ^ k * x = ∑ i : Fin r, polyKToLGamma (q i) * e i
  have hW_zero : ∀ k, W_mem k 0 := fun k =>
    ⟨fun _ => 0, fun _ => by simp, by simp⟩
  have hW_add : ∀ {k x y}, W_mem k x → W_mem k y → W_mem k (x + y) := by
    rintro k x y ⟨qx, hqx, hEx⟩ ⟨qy, hqy, hEy⟩
    refine ⟨fun i => qx i + qy i, fun i => le_trans (Polynomial.natDegree_add_le _ _) (max_le (hqx i) (hqy i)), ?_⟩
    rw [mul_add, hEx, hEy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [map_add, add_mul]
  have hW_neg : ∀ {k x}, W_mem k x → W_mem k (-x) := by
    rintro k x ⟨qx, hqx, hEx⟩
    refine ⟨fun i => -qx i, fun i => by rw [Polynomial.natDegree_neg]; exact hqx i, ?_⟩
    rw [mul_neg, hEx, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [map_neg, neg_mul]
  have hW_mono : ∀ {k₁ k₂ x}, k₁ ≤ k₂ → W_mem k₁ x → W_mem k₂ x := by
    rintro k₁ k₂ x hle ⟨q, hq, hEq⟩
    refine ⟨fun i => g0 ^ (k₂ - k₁) * q i, fun i => ?_, ?_⟩
    · calc
        (g0 ^ (k₂ - k₁) * q i).natDegree
          ≤ (g0 ^ (k₂ - k₁)).natDegree + (q i).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (k₂ - k₁) * g0.natDegree + k₁ * N0 := Nat.add_le_add Polynomial.natDegree_pow_le (hq i)
        _ ≤ (k₂ - k₁) * N0 + k₁ * N0 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
        _ = k₂ * N0 := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    · have hk : k₂ = (k₂ - k₁) + k₁ := by omega
      conv_lhs => rw [hk]
      rw [pow_add, mul_assoc, hEq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg0p : polyKToLGamma g0 ^ (k₂ - k₁) = polyKToLGamma (g0 ^ (k₂ - k₁)) :=
        (map_pow polyKToLGamma g0 (k₂ - k₁)).symm
      rw [hg0p, ← mul_assoc, ← map_mul]
  have hW_one : W_mem 1 1 := by
    refine ⟨p1, fun i => ?_, ?_⟩
    · have hle : (p1 i).natDegree ≤ Finset.univ.sup (fun j => (p1 j).natDegree) :=
        Finset.le_sup (f := fun j => (p1 j).natDegree) (Finset.mem_univ i)
      omega
    · rw [pow_one]
      conv_lhs => arg 2; rw [hu1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hp1 i]
  have hW_mul_Scoef : ∀ {k x α}, α ∈ Scoef → W_mem k x → W_mem (k + 2) (α * x) := by
    rintro k x α hα ⟨q, hq, hEq⟩
    let α' : Scoef := ⟨α, hα⟩
    refine ⟨fun l => ∑ i : Fin r, ∑ j : Fin r, pC (α', i) * q j * pM ((i, j), l), fun l => ?_, ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      have hiC : (pC (α', i)).natDegree ≤ N0 := by
        have := Finset.le_sup (f := fun p => (pC p).natDegree) (Finset.mem_univ (α', i))
        omega
      have hijM : (pM ((i, j), l)).natDegree ≤ N0 := by
        have := Finset.le_sup (f := fun p => (pM p).natDegree) (Finset.mem_univ ((i, j), l))
        omega
      have hqj := hq j
      calc
        (pC (α', i) * q j * pM ((i, j), l)).natDegree
          ≤ (pC (α', i) * q j).natDegree + (pM ((i, j), l)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (pC (α', i)).natDegree + (q j).natDegree + (pM ((i, j), l)).natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ N0 + k * N0 + N0 := by omega
        _ = (k + 2) * N0 := by ring
    · have hα_eq : polyKToLGamma g0 * α = ∑ i : Fin r, polyKToLGamma (pC (α', i)) * e i := by
        have hα1 : α = ∑ i : Fin r, ktToLGamma (uCoef α' i) * e i := huCoef α'
        rw [hα1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hpC (α', i)]
      have heij : ∀ i j : Fin r, polyKToLGamma g0 * (e i * e j) =
          ∑ l : Fin r, polyKToLGamma (pM ((i, j), l)) * e l := by
        intro i j
        conv_lhs => arg 2; rw [huMul (i, j)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, hpM ((i, j), l)]
      calc
        polyKToLGamma g0 ^ (k + 2) * (α * x)
          = polyKToLGamma g0 * ((polyKToLGamma g0 * α) * (polyKToLGamma g0 ^ k * x)) := by
              rw [pow_add, pow_two]; ring
        _ = polyKToLGamma g0 * ((∑ i, polyKToLGamma (pC (α', i)) * e i) * (∑ j, polyKToLGamma (q j) * e j)) := by
              rw [hα_eq, hEq]
        _ = ∑ i, ∑ j, polyKToLGamma (pC (α', i)) * polyKToLGamma (q j) * (polyKToLGamma g0 * (e i * e j)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ j, ∑ l, (polyKToLGamma (pC (α', i)) * polyKToLGamma (q j) * polyKToLGamma (pM ((i, j), l))) * e l := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [heij i j, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l, polyKToLGamma (∑ i, ∑ j, pC (α', i) * q j * pM ((i, j), l)) * e l := by
              simp only [map_sum, map_mul, Finset.sum_mul]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
  -- Step 3: Strong-induction normal form mod `(Q2_monic, R_monic)` with explicit `W`-index bound!
  let inWPoly (k : ℕ) (P : MvPolynomial (Fin 4) LGamma) : Prop := ∀ m, W_mem k (P.coeff m)
  have hinW_add : ∀ {k P Q}, inWPoly k P → inWPoly k Q → inWPoly k (P + Q) := by
    intro k P Q hP hQ m
    rw [MvPolynomial.coeff_add]
    exact hW_add (hP m) (hQ m)
  have hinW_mono : ∀ {k₁ k₂ P}, k₁ ≤ k₂ → inWPoly k₁ P → inWPoly k₂ P :=
    fun hle hP m => hW_mono hle (hP m)
  have hinW_sum : ∀ {ι : Type} (s : Finset ι) (k : ℕ) (f : ι → MvPolynomial (Fin 4) LGamma),
      (∀ i ∈ s, inWPoly k (f i)) → inWPoly k (∑ i ∈ s, f i) := by
    intro ι s k f hf
    induction s using Finset.induction_on with
    | empty => intro m; simp [hW_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hinW_add (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  -- Step 1: Reduce `a`-degree of a degree-`D` monomial down to `< 2` mod `Q2_monic`.
  have hredA : ∀ (D aDeg : ℕ) (m : Exp),
      m 0 + m 1 + m 2 + m 3 = D → m 0 ≤ aDeg →
      ∃ P : MvPolynomial (Fin 4) LGamma,
        P.IsHomogeneous D ∧ (∀ e' ∈ P.support, e' 0 < 2) ∧
        inWPoly (2 * aDeg + 1) P ∧
        MvPolynomial.monomial m (1 : LGamma) - P ∈ I_sh := by
    intro D aDeg
    induction aDeg with
    | zero =>
      intro m hdeg hm0
      refine ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial (1 : LGamma) (by rw [exp_degree_eq]; exact hdeg),
        fun e' he' => by
          have h1 : e' = m := by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_monomial] at hne
            by_contra hne'
            have hne'' : m ≠ e' := Ne.symm hne'
            simp only [hne'', ↓reduceIte] at hne
            exact hne rfl
          subst h1; omega,
        fun e' => by
          rw [MvPolynomial.coeff_monomial]
          by_cases h : m = e'
          · subst h; simp [hW_one]
          · simp [h, hW_zero],
        by simp⟩
    | succ k ih =>
      intro m hdeg hm0
      by_cases hlt : m 0 < 2
      · refine ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial (1 : LGamma) (by rw [exp_degree_eq]; exact hdeg),
          fun e' he' => by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_monomial] at hne
            by_cases h : m = e'
            · subst h; exact hlt
            · simp only [h, ↓reduceIte] at hne; exact (hne rfl).elim,
          fun e' => by
            rw [MvPolynomial.coeff_monomial]
            by_cases h : m = e'
            · subst h; simp [hW_mono (by omega : 1 ≤ 2 * (k + 1) + 1) hW_one]
            · simp [h, hW_zero],
          by simp⟩
      · -- Subtract `monomial (m - 2*e_0) 1 * Q2_monic`!
        let m' : Exp := m - Finsupp.single 0 2
        have hm_eq : m' + Finsupp.single 0 2 = m := by
          ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          fin_cases i <;> (simp; try omega)
        let Qrem : MvPolynomial (Fin 4) LGamma := Q2_monic - MvPolynomial.monomial (Finsupp.single 0 2) 1
        have hsub : MvPolynomial.monomial m (1 : LGamma) -
            (-(MvPolynomial.monomial m' 1 * Qrem)) = MvPolynomial.monomial m' 1 * Q2_monic := by
          simp only [Qrem, mul_sub, MvPolynomial.monomial_mul, hm_eq, mul_one]; ring
        -- Every term `t ∈ Qrem.support` has `t 0 < 2` and `t 0 + t 1 + t 2 + t 3 = 2`:
        have ht_info : ∀ t ∈ Qrem.support,
            t 0 + t 1 + t 2 + t 3 = 2 ∧ t 0 < 2 ∧ Qrem.coeff t = Q2_monic.coeff t ∧ Q2_monic.coeff t ∈ Scoef := by
          intro t ht
          have hne := MvPolynomial.mem_support_iff.mp ht
          have hne2 : t ≠ Finsupp.single 0 2 := by
            intro h; subst h; simp [Qrem, hQ2m_a2] at hne
          have hceq : Qrem.coeff t = Q2_monic.coeff t := by simp [Qrem, MvPolynomial.coeff_monomial, hne2.symm]
          have hneQ : Q2_monic.coeff t ≠ 0 := by rwa [← hceq]
          have hdegQ := isHomogeneous_coeff_deg hQ2m_hom hneQ
          have ht0 : t 0 < 2 := by
            by_contra hge
            have ht2 : t 0 = 2 := by omega
            apply hne2; ext i; fin_cases i <;> simp <;> omega
          exact ⟨hdegQ, ht0, hceq, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, MvPolynomial.mem_support_iff.mpr hneQ, rfl⟩)⟩
        have hstep : ∀ t : Qrem.support,
            ∃ Pt : MvPolynomial (Fin 4) LGamma,
              Pt.IsHomogeneous D ∧ (∀ e' ∈ Pt.support, e' 0 < 2) ∧
              inWPoly (2 * (k + 1) + 1) Pt ∧
              MvPolynomial.monomial (m' + t.1) (-Qrem.coeff t.1) - Pt ∈ I_sh := by
          intro ⟨t, ht⟩
          obtain ⟨htdeg, ht0, hceq, hmemS⟩ := ht_info t ht
          have hmt_deg : (m' + t) 0 + (m' + t) 1 + (m' + t) 2 + (m' + t) 3 = D := by
            have hm'deg : m' 0 + m' 1 + m' 2 + m' 3 = D - 2 := by
              have h0 := congrFun (congrArg DFunLike.coe hm_eq) 0
              have h1 := congrFun (congrArg DFunLike.coe hm_eq) 1
              have h2 := congrFun (congrArg DFunLike.coe hm_eq) 2
              have h3 := congrFun (congrArg DFunLike.coe hm_eq) 3
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
                show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
                show (0 : Fin 4) ≠ 3 by decide] at h0 h1 h2 h3
              omega
            simp only [Finsupp.add_apply]; omega
          have hmt0 : (m' + t) 0 ≤ k := by
            have h0 := congrFun (congrArg DFunLike.coe hm_eq) 0
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at h0
            simp only [Finsupp.add_apply]; omega
          obtain ⟨P0, hP0hom, hP0lt, hP0W, hP0I⟩ := ih (m' + t) hmt_deg hmt0
          refine ⟨(-Qrem.coeff t) • P0, ?_, ?_, ?_, ?_⟩
          · rw [MvPolynomial.smul_eq_C_mul]
            simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (-Qrem.coeff t)).mul hP0hom
          · intro e' he'
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
            exact hP0lt e' (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, mul_zero]))
          · intro e'
            rw [MvPolynomial.coeff_smul, smul_eq_mul, neg_mul, hceq]
            exact hW_neg (hW_mul_Scoef hmemS (hP0W e'))
          · have h1 : MvPolynomial.monomial (m' + t) (-Qrem.coeff t) - (-Qrem.coeff t) • P0 =
                MvPolynomial.C (-Qrem.coeff t) * (MvPolynomial.monomial (m' + t) 1 - P0) := by
              rw [mul_sub, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
                MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            rw [h1]; exact Ideal.mul_mem_left _ _ hP0I
        choose Pt hPthom hPtlt hPtW hPtI using hstep
        refine ⟨∑ t : Qrem.support, Pt t,
          MvPolynomial.IsHomogeneous.sum _ _ _ (fun t _ => hPthom t),
          fun e' he' => by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [mv_coeff_sum] at hne
            obtain ⟨t, _, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            exact hPtlt t e' (MvPolynomial.mem_support_iff.mpr htne),
          hinW_sum Finset.univ _ _ (fun t _ => hPtW t), ?_⟩
        have hdecomp : -(MvPolynomial.monomial m' 1 * Qrem) =
            ∑ t : Qrem.support, MvPolynomial.monomial (m' + t.1) (-Qrem.coeff t.1) := by
          conv_lhs => rw [Qrem.as_sum]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort Qrem.support]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [MvPolynomial.monomial_mul, one_mul, ← map_neg (MvPolynomial.monomial (m' + t.1))]
        have hdiff : MvPolynomial.monomial m (1 : LGamma) - ∑ t : Qrem.support, Pt t =
            MvPolynomial.monomial m' 1 * Q2_monic +
              ∑ t : Qrem.support, (MvPolynomial.monomial (m' + t.1) (-Qrem.coeff t.1) - Pt t) := by
          rw [← hsub, hdecomp, Finset.sum_sub_distrib]; ring
        rw [hdiff]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hQ2m_I) (Ideal.sum_mem _ fun t _ => hPtI t)
  -- Step 2: Reduce `c`-degree of a degree-`D` monomial (with `a`-deg `< 2`) down to `< 6` mod `R_monic`.
  have hredC : ∀ (D cDeg : ℕ) (m : Exp),
      m 0 + m 1 + m 2 + m 3 = D → m 0 < 2 → m 2 ≤ cDeg →
      ∃ P : MvPolynomial (Fin 4) LGamma,
        P.IsHomogeneous D ∧ (∀ e' ∈ P.support, e' 0 < 2 ∧ e' 2 < 6) ∧
        inWPoly (2 * cDeg + 1) P ∧
        MvPolynomial.monomial m (1 : LGamma) - P ∈ I_sh := by
    intro D cDeg
    induction cDeg with
    | zero =>
      intro m hdeg hm0 hm2
      refine ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial (1 : LGamma) (by rw [exp_degree_eq]; exact hdeg),
        fun e' he' => by
          have hne := MvPolynomial.mem_support_iff.mp he'
          rw [MvPolynomial.coeff_monomial] at hne
          by_cases h : m = e'
          · subst h; exact ⟨hm0, by omega⟩
          · simp only [h, ↓reduceIte] at hne; exact (hne rfl).elim,
        fun e' => by
          rw [MvPolynomial.coeff_monomial]
          by_cases h : m = e'
          · subst h; simp [hW_one]
          · simp [h, hW_zero],
        by simp⟩
    | succ k ih =>
      intro m hdeg hm0 hm2
      by_cases hlt : m 2 < 6
      · refine ⟨MvPolynomial.monomial m 1, MvPolynomial.isHomogeneous_monomial (1 : LGamma) (by rw [exp_degree_eq]; exact hdeg),
          fun e' he' => by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_monomial] at hne
            by_cases h : m = e'
            · subst h; exact ⟨hm0, hlt⟩
            · simp only [h, ↓reduceIte] at hne; exact (hne rfl).elim,
          fun e' => by
            rw [MvPolynomial.coeff_monomial]
            by_cases h : m = e'
            · subst h; simp [hW_mono (by omega : 1 ≤ 2 * (k + 1) + 1) hW_one]
            · simp [h, hW_zero],
          by simp⟩
      · let m' : Exp := m - Finsupp.single 2 6
        have hm_eq : m' + Finsupp.single 2 6 = m := by
          ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          fin_cases i <;> (simp; try omega)
        let Rrem : MvPolynomial (Fin 4) LGamma := R_monic - MvPolynomial.monomial (Finsupp.single 2 6) 1
        have hsub : MvPolynomial.monomial m (1 : LGamma) -
            (-(MvPolynomial.monomial m' 1 * Rrem)) = MvPolynomial.monomial m' 1 * R_monic := by
          simp only [Rrem, mul_sub, MvPolynomial.monomial_mul, hm_eq, mul_one]; ring
        have ht_info : ∀ t ∈ Rrem.support,
            t 0 + t 1 + t 2 + t 3 = 6 ∧ t 0 = 0 ∧ t 2 < 6 ∧ Rrem.coeff t = R_monic.coeff t ∧ R_monic.coeff t ∈ Scoef := by
          intro t ht
          have hne := MvPolynomial.mem_support_iff.mp ht
          have hne6 : t ≠ Finsupp.single 2 6 := by
            intro h; subst h; simp [Rrem, hRm_c6] at hne
          have hceq : Rrem.coeff t = R_monic.coeff t := by simp [Rrem, MvPolynomial.coeff_monomial, hne6.symm]
          have hneR : R_monic.coeff t ≠ 0 := by rwa [← hceq]
          have hdegR := isHomogeneous_coeff_deg hRm_hom hneR
          have ht0 : t 0 = 0 := hRm_no_a t (MvPolynomial.mem_support_iff.mpr hneR)
          have ht2 : t 2 < 6 := by
            by_contra hge
            have ht6 : t 2 = 6 := by omega
            apply hne6; ext i; fin_cases i <;> simp <;> omega
          exact ⟨hdegR, ht0, ht2, hceq, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, MvPolynomial.mem_support_iff.mpr hneR, rfl⟩)⟩
        have hstep : ∀ t : Rrem.support,
            ∃ Pt : MvPolynomial (Fin 4) LGamma,
              Pt.IsHomogeneous D ∧ (∀ e' ∈ Pt.support, e' 0 < 2 ∧ e' 2 < 6) ∧
              inWPoly (2 * (k + 1) + 1) Pt ∧
              MvPolynomial.monomial (m' + t.1) (-Rrem.coeff t.1) - Pt ∈ I_sh := by
          intro ⟨t, ht⟩
          obtain ⟨htdeg, ht0, ht2, hceq, hmemS⟩ := ht_info t ht
          have hmt_deg : (m' + t) 0 + (m' + t) 1 + (m' + t) 2 + (m' + t) 3 = D := by
            have hm'deg : m' 0 + m' 1 + m' 2 + m' 3 = D - 6 := by
              have h0 := congrFun (congrArg DFunLike.coe hm_eq) 0
              have h1 := congrFun (congrArg DFunLike.coe hm_eq) 1
              have h2 := congrFun (congrArg DFunLike.coe hm_eq) 2
              have h3 := congrFun (congrArg DFunLike.coe hm_eq) 3
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
                show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
                show (2 : Fin 4) ≠ 3 by decide] at h0 h1 h2 h3
              omega
            simp only [Finsupp.add_apply]; omega
          have hmt0 : (m' + t) 0 < 2 := by
            have h0 := congrFun (congrArg DFunLike.coe hm_eq) 0
            simp only [Finsupp.add_apply, Finsupp.single_apply, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte] at h0
            simp only [Finsupp.add_apply]; omega
          have hmt2 : (m' + t) 2 ≤ k := by
            have h2 := congrFun (congrArg DFunLike.coe hm_eq) 2
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at h2
            simp only [Finsupp.add_apply]; omega
          obtain ⟨P0, hP0hom, hP0lt, hP0W, hP0I⟩ := ih (m' + t) hmt_deg hmt0 hmt2
          refine ⟨(-Rrem.coeff t) • P0, ?_, ?_, ?_, ?_⟩
          · rw [MvPolynomial.smul_eq_C_mul]
            simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (-Rrem.coeff t)).mul hP0hom
          · intro e' he'
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
            exact hP0lt e' (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, mul_zero]))
          · intro e'
            rw [MvPolynomial.coeff_smul, smul_eq_mul, neg_mul, hceq]
            exact hW_neg (hW_mul_Scoef hmemS (hP0W e'))
          · have h1 : MvPolynomial.monomial (m' + t) (-Rrem.coeff t) - (-Rrem.coeff t) • P0 =
                MvPolynomial.C (-Rrem.coeff t) * (MvPolynomial.monomial (m' + t) 1 - P0) := by
              rw [mul_sub, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
                MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            rw [h1]; exact Ideal.mul_mem_left _ _ hP0I
        choose Pt hPthom hPtlt hPtW hPtI using hstep
        refine ⟨∑ t : Rrem.support, Pt t,
          MvPolynomial.IsHomogeneous.sum _ _ _ (fun t _ => hPthom t),
          fun e' he' => by
            have hne := MvPolynomial.mem_support_iff.mp he'
            rw [mv_coeff_sum] at hne
            obtain ⟨t, _, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            exact hPtlt t e' (MvPolynomial.mem_support_iff.mpr htne),
          hinW_sum Finset.univ _ _ (fun t _ => hPtW t), ?_⟩
        have hdecomp : -(MvPolynomial.monomial m' 1 * Rrem) =
            ∑ t : Rrem.support, MvPolynomial.monomial (m' + t.1) (-Rrem.coeff t.1) := by
          conv_lhs => rw [Rrem.as_sum]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort Rrem.support]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [MvPolynomial.monomial_mul, one_mul, ← map_neg (MvPolynomial.monomial (m' + t.1))]
        have hdiff : MvPolynomial.monomial m (1 : LGamma) - ∑ t : Rrem.support, Pt t =
            MvPolynomial.monomial m' 1 * R_monic +
              ∑ t : Rrem.support, (MvPolynomial.monomial (m' + t.1) (-Rrem.coeff t.1) - Pt t) := by
          rw [← hsub, hdecomp, Finset.sum_sub_distrib]; ring
        rw [hdiff]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hRm_I) (Ideal.sum_mem _ fun t _ => hPtI t)
  -- Helper: `W_mem k1 x` and `W_mem k2 y` imply `W_mem (k1 + k2 + 1) (x * y)`:
  have hW_mul : ∀ {k₁ k₂ x y}, W_mem k₁ x → W_mem k₂ y → W_mem (k₁ + k₂ + 1) (x * y) := by
    rintro k₁ k₂ x y ⟨qx, hqx, hEx⟩ ⟨qy, hqy, hEy⟩
    refine ⟨fun l => ∑ i : Fin r, ∑ j : Fin r, qx i * qy j * pM ((i, j), l), fun l => ?_, ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      have hijM : (pM ((i, j), l)).natDegree ≤ N0 := by
        have := Finset.le_sup (f := fun p => (pM p).natDegree) (Finset.mem_univ ((i, j), l))
        omega
      have hqxi := hqx i
      have hqyj := hqy j
      calc
        (qx i * qy j * pM ((i, j), l)).natDegree
          ≤ (qx i * qy j).natDegree + (pM ((i, j), l)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (qx i).natDegree + (qy j).natDegree + (pM ((i, j), l)).natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ k₁ * N0 + k₂ * N0 + N0 := by omega
        _ = (k₁ + k₂ + 1) * N0 := by ring
    · have heij : ∀ i j : Fin r, polyKToLGamma g0 * (e i * e j) =
          ∑ l : Fin r, polyKToLGamma (pM ((i, j), l)) * e l := by
        intro i j
        conv_lhs => arg 2; rw [huMul (i, j)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, hpM ((i, j), l)]
      calc
        polyKToLGamma g0 ^ (k₁ + k₂ + 1) * (x * y)
          = polyKToLGamma g0 * ((polyKToLGamma g0 ^ k₁ * x) * (polyKToLGamma g0 ^ k₂ * y)) := by
              rw [pow_add, pow_add, pow_one]; ring
        _ = polyKToLGamma g0 * ((∑ i, polyKToLGamma (qx i) * e i) * (∑ j, polyKToLGamma (qy j) * e j)) := by
              rw [hEx, hEy]
        _ = ∑ i, ∑ j, polyKToLGamma (qx i) * polyKToLGamma (qy j) * (polyKToLGamma g0 * (e i * e j)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ j, ∑ l, (polyKToLGamma (qx i) * polyKToLGamma (qy j) * polyKToLGamma (pM ((i, j), l))) * e l := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [heij i j, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l, polyKToLGamma (∑ i, ∑ j, qx i * qy j * pM ((i, j), l)) * e l := by
              simp only [map_sum, map_mul, Finset.sum_mul]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
  -- Combine Steps 1 and 2 for any degree-`D` monomial:
  have hredAC : ∀ (D : ℕ) (m : Exp), m 0 + m 1 + m 2 + m 3 = D →
      ∃ P : MvPolynomial (Fin 4) LGamma,
        P.IsHomogeneous D ∧ (∀ e' ∈ P.support, e' 0 < 2 ∧ e' 2 < 6) ∧
        inWPoly (4 * D + 3) P ∧
        MvPolynomial.monomial m (1 : LGamma) - P ∈ I_sh := by
    intro D m hdeg
    obtain ⟨PA, hPAhom, hPAlt, hPAW, hPAI⟩ := hredA D D m hdeg (by omega)
    have hstepC : ∀ t : PA.support,
        ∃ Pt : MvPolynomial (Fin 4) LGamma,
          Pt.IsHomogeneous D ∧ (∀ e' ∈ Pt.support, e' 0 < 2 ∧ e' 2 < 6) ∧
          inWPoly (4 * D + 3) Pt ∧
          MvPolynomial.monomial t.1 (PA.coeff t.1) - Pt ∈ I_sh := by
      intro ⟨t, ht⟩
      have htdeg := isHomogeneous_coeff_deg hPAhom (MvPolynomial.mem_support_iff.mp ht)
      obtain ⟨PC, hPChom, hPClt, hPCW, hPCI⟩ := hredC D D t htdeg (hPAlt t ht) (by omega)
      refine ⟨PA.coeff t • PC, ?_, ?_, ?_, ?_⟩
      · rw [MvPolynomial.smul_eq_C_mul]
        simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (PA.coeff t)).mul hPChom
      · intro e' he'
        have hne := MvPolynomial.mem_support_iff.mp he'
        rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
        exact hPClt e' (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, mul_zero]))
      · intro e'
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        have h1 := hW_mul (hPAW t) (hPCW e')
        rwa [show (2 * D + 1) + (2 * D + 1) + 1 = 4 * D + 3 by omega] at h1
      · have h1 : MvPolynomial.monomial t (PA.coeff t) - PA.coeff t • PC =
            MvPolynomial.C (PA.coeff t) * (MvPolynomial.monomial t 1 - PC) := by
          rw [mul_sub, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [h1]; exact Ideal.mul_mem_left _ _ hPCI
    choose Pt hPthom hPtlt hPtW hPtI using hstepC
    refine ⟨∑ t : PA.support, Pt t,
      MvPolynomial.IsHomogeneous.sum _ _ _ (fun t _ => hPthom t),
      fun e' he' => by
        have hne := MvPolynomial.mem_support_iff.mp he'
        rw [mv_coeff_sum] at hne
        obtain ⟨t, _, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact hPtlt t e' (MvPolynomial.mem_support_iff.mpr htne),
      hinW_sum Finset.univ _ _ (fun t _ => hPtW t), ?_⟩
    have hdiff : MvPolynomial.monomial m 1 - ∑ t : PA.support, Pt t =
        (MvPolynomial.monomial m 1 - PA) +
          ∑ t : PA.support, (MvPolynomial.monomial t.1 (PA.coeff t.1) - Pt t) := by
      have hPA : ∑ t : PA.support, MvPolynomial.monomial t.1 (PA.coeff t.1) = PA :=
        (Finset.sum_coe_sort PA.support (fun t => MvPolynomial.monomial t (PA.coeff t))).trans PA.as_sum.symm
      rw [Finset.sum_sub_distrib, hPA]; ring
    rw [hdiff]
    exact Ideal.add_mem _ hPAI (Ideal.sum_mem _ fun t _ => hPtI t)
  -- Step 4: Pigeonhole on `D = 3 * m` with `Src = Fin m × Fin m × Fin m` (`m^3`) vs
  -- `Targ = (Fin 2 × Fin 6 × Fin (D + 1)) × Fin r × Fin ((4*D + 3)*N0 + 1)` (`O(m^2)`)!
  let m : ℕ := 12 * 4 * (r + 1) * (13 * N0 + 1) + 100
  let D : ℕ := 3 * m
  let Src := Fin m × Fin m × Fin m
  let Kdeg : ℕ := (4 * D + 3) * N0 + 1
  let Targ := (Fin 2 × Fin 6 × Fin (D + 1)) × Fin r × Fin Kdeg
  have hcard_lt : Fintype.card Targ < Fintype.card Src := by
    simp only [Targ, Src, Fintype.card_prod, Fintype.card_fin]
    have haux : ∀ (a b c : ℕ), 12 * 4 * (b + 1) * (13 * c + 1) < a → 3 ≤ a →
        2 * (6 * (3 * a + 1)) * (b * ((4 * (3 * a) + 3) * c + 1)) < a * (a * a) := by
      intro a b c hcoef ha3
      have hD1 : 3 * a + 1 ≤ 4 * a := by omega
      have hK : (4 * (3 * a) + 3) * c + 1 ≤ (13 * c + 1) * a := by
        have h1 : 3 * c ≤ a * c := Nat.mul_le_mul_right c ha3
        have h2 : 1 ≤ a := by omega
        linarith
      have hstep1 : 2 * (6 * (3 * a + 1)) * (b * ((4 * (3 * a) + 3) * c + 1)) ≤
          12 * (4 * a) * ((b + 1) * ((13 * c + 1) * a)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.le_succ b) hK)
      have hstep2 : 12 * (4 * a) * ((b + 1) * ((13 * c + 1) * a)) < a * (a * a) := by
        have hapos : 0 < a * a := by positivity
        calc
          12 * (4 * a) * ((b + 1) * ((13 * c + 1) * a))
            = (12 * 4 * (b + 1) * (13 * c + 1)) * (a * a) := by ring
          _ < a * (a * a) := Nat.mul_lt_mul_of_pos_right hcoef hapos
      exact lt_of_le_of_lt hstep1 hstep2
    exact haux m r N0 (Nat.lt_add_of_pos_right (by decide))
      (le_trans (by decide : 3 ≤ 100) (Nat.le_add_left 100 _))
  let expOfSrc : Src → Exp := fun ⟨i, j, k⟩ => toExp ![i.1, j.1, k.1, D - i.1 - j.1 - k.1]
  have hexpOfSrc_deg : ∀ s : Src, expOfSrc s 0 + expOfSrc s 1 + expOfSrc s 2 + expOfSrc s 3 = D := by
    rintro ⟨i, j, k⟩
    simp only [expOfSrc, toExp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three]
    have hi := i.2; have hj := j.2; have hk := k.2; omega
  have hexpOfSrc_inj : Function.Injective expOfSrc := by
    rintro ⟨i1, j1, k1⟩ ⟨i2, j2, k2⟩ h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    have h1 := congrFun (congrArg DFunLike.coe h) 1
    have h2 := congrFun (congrArg DFunLike.coe h) 2
    simp only [expOfSrc, toExp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_two] at h0 h1 h2
    exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))
  choose redOf hred_hom hred_lt hred_W hred_I using fun s : Src => hredAC D (expOfSrc s) (hexpOfSrc_deg s)
  -- For each `s : Src` and each target exponent `t : Fin 2 × Fin 6 × Fin (D + 1)`, pick its `W`-coeffs:
  let expOfTarg : Fin 2 × Fin 6 × Fin (D + 1) → Exp := fun ⟨a, c, b⟩ =>
    toExp ![a.1, b.1, c.1, D - a.1 - b.1 - c.1]
  let coordOf (s : Src) (t : Fin 2 × Fin 6 × Fin (D + 1)) : Fin r → Polynomial K :=
    Classical.choose (hred_W s (expOfTarg t))
  have hcoord_deg (s : Src) (t : Fin 2 × Fin 6 × Fin (D + 1)) (i : Fin r) :
      (coordOf s t i).natDegree ≤ (4 * D + 3) * N0 :=
    (Classical.choose_spec (hred_W s (expOfTarg t))).1 i
  have hcoord_eq (s : Src) (t : Fin 2 × Fin 6 × Fin (D + 1)) :
      polyKToLGamma g0 ^ (4 * D + 3) * (redOf s).coeff (expOfTarg t) =
        ∑ i : Fin r, polyKToLGamma (coordOf s t i) * e i :=
    (Classical.choose_spec (hred_W s (expOfTarg t))).2
  -- Build the `K`-linear map `L : (Src → K) →ₗ[K] (Targ → K)`:
  let Lmap : (Src → K) →ₗ[K] (Targ → K) :=
    { toFun := fun v ⟨t, i, degIdx⟩ => ∑ s : Src, v s * (coordOf s t i).coeff degIdx.1
      map_add' := fun v w => funext fun ⟨t, i, degIdx⟩ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun ⟨t, i, degIdx⟩ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective Lmap := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv0, hvne⟩ := hnot_inj
  let Fsh : MvPolynomial (Fin 4) K := ∑ s : Src, MvPolynomial.monomial (expOfSrc s) (v s)
  have hFsh_ne : Fsh ≠ 0 := by
    obtain ⟨s0, hs0⟩ : ∃ s0 : Src, v s0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hvne (funext hall)
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (expOfSrc s0)) h0
    rw [MvPolynomial.coeff_zero, mv_coeff_sum, Finset.sum_eq_single s0] at hc
    · rw [MvPolynomial.coeff_monomial] at hc; simp only [↓reduceIte] at hc; exact hs0 hc
    · intro s _ hs
      have hne : expOfSrc s ≠ expOfSrc s0 := fun h => hs (hexpOfSrc_inj h)
      rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hFsh_hom : Fsh.IsHomogeneous D :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
      MvPolynomial.isHomogeneous_monomial (v s) (by rw [exp_degree_eq]; exact hexpOfSrc_deg s)
  -- Show `∑ s, kToLGamma (v s) • redOf s = 0` (so `map kToLGamma Fsh ∈ I_sh`!):
  have hsum_red_zero : ∑ s : Src, kToLGamma (v s) • redOf s = 0 := by
    ext e'
    rw [MvPolynomial.coeff_zero, mv_coeff_sum]
    by_cases he' : e' 0 + e' 1 + e' 2 + e' 3 = D ∧ e' 0 < 2 ∧ e' 2 < 6
    · obtain ⟨hdeg, ha, hc⟩ := he'
      let t : Fin 2 × Fin 6 × Fin (D + 1) := (⟨e' 0, ha⟩, ⟨e' 2, hc⟩, ⟨e' 1, by omega⟩)
      have he'_eq : expOfTarg t = e' := by
        ext idx; fin_cases idx <;> simp [expOfTarg, t]; omega
      rw [← he'_eq]
      apply mul_left_cancel₀ (pow_ne_zero (4 * D + 3) hg0L_ne)
      rw [mul_zero, Finset.mul_sum]
      have h1 : ∀ s : Src, polyKToLGamma g0 ^ (4 * D + 3) * (kToLGamma (v s) • redOf s).coeff (expOfTarg t) =
          ∑ i : Fin r, polyKToLGamma (Polynomial.C (v s) * coordOf s t i) * e i := by
        intro s
        rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_left_comm, hcoord_eq s t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, show polyKToLGamma (Polynomial.C (v s)) = kToLGamma (v s) from polyKToLGamma.commutes (v s),
          mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.sum_mul, ← map_sum]
      have hpoly0 : ∑ s : Src, Polynomial.C (v s) * coordOf s t i = 0 := by
        ext deg
        rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        by_cases hlt : deg < Kdeg
        · have h := congrFun hv0 (t, i, ⟨deg, hlt⟩)
          exact h
        · apply Finset.sum_eq_zero; intro s _
          have hdeg_le := hcoord_deg s t i
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rw [hpoly0, map_zero, zero_mul]
    · apply Finset.sum_eq_zero; intro s _
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      have hz : (redOf s).coeff e' = 0 := by
        by_contra hne
        have hmem : e' ∈ (redOf s).support := MvPolynomial.mem_support_iff.mpr hne
        exact he' ⟨isHomogeneous_coeff_deg (hred_hom s) hne, (hred_lt s e' hmem).1, (hred_lt s e' hmem).2⟩
      rw [hz, mul_zero]
  have hFsh_mem : MvPolynomial.map kToLGamma Fsh ∈ I_sh := by
    have hmap : MvPolynomial.map kToLGamma Fsh =
        ∑ s : Src, MvPolynomial.C (kToLGamma (v s)) * (MvPolynomial.monomial (expOfSrc s) 1 - redOf s) := by
      simp only [Fsh, map_sum, MvPolynomial.map_monomial, mul_sub, ← MvPolynomial.smul_eq_C_mul,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one, Finset.sum_sub_distrib, hsum_red_zero, sub_zero]
    rw [hmap]
    exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (hred_I s)
  -- Step 5: Undo `shear1`!
  let Fraw : MvPolynomial (Fin 4) K := (shear1 K).symm Fsh
  refine ⟨D, Fraw, by omega,
    fun h0 => hFsh_ne ((shear1 K).symm.injective (h0.trans (map_zero _).symm)),
    shear1_symm_isHomogeneous hFsh_hom, ?_⟩
  rw [Ideal.mem_span_pair] at hFsh_mem ⊢
  obtain ⟨A, B, hAB⟩ := hFsh_mem
  refine ⟨(shear1 LGamma).symm A, (shear1 LGamma).symm B, ?_⟩
  have h1 := congrArg (shear1 LGamma).symm hAB
  simp only [map_add, map_mul, Q2shL, hshL, AlgEquiv.symm_apply_apply] at h1
  rw [h1]
  have h2 : MvPolynomial.map kToLGamma Fraw = (shear1 LGamma).symm (MvPolynomial.map kToLGamma Fsh) := by
    apply (shear1 LGamma).injective
    rw [AlgEquiv.apply_symm_apply, shear1_map, AlgEquiv.apply_symm_apply]
  exact h2.symm

end FptNormContactMap

end

open FptNormContactMap

theorem solution :
    ∃ (D : ℕ) (F0 : MvPolynomial (Fin 4) K),
      0 < D ∧ F0 ≠ 0 ∧ F0.IsHomogeneous D ∧
      MvPolynomial.map kToLGamma F0 ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) :=
  FptNormContactMap.exists_offGraph_poly_raw
