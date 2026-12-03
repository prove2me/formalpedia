-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_prep
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:47:26.195576+00:00
-- url     : https://prove2.me/submissions/f9c82f7e-b73a-44fc-9ab7-c75c13a2c995

import Definitions.hex_98.hex_56.Def_HodgeComputerFPT_GlobalOneForm_RegDefs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegPrepProof

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private lemma eval2_homog_monic_deg {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (a b : S) {m : ℕ} {H : MvPolynomial (Fin 4) R} (hH : H.IsHomogeneous m)
    {idx : Fin 2}
    (hno : ∀ e ∈ H.support, e (if idx = 0 then (3 : Fin 4) else 2) = 0)
    (hmon : H.coeff (Finsupp.single (if idx = 0 then (2 : Fin 4) else 3) m) = 1) :
    let v : Fin 4 → Polynomial S :=
      if idx = 0 then ![Polynomial.C a, Polynomial.C b, Polynomial.X, 0]
      else ![Polynomial.C a, Polynomial.C b, 0, Polynomial.X]
    let p : Polynomial S := MvPolynomial.eval₂ (Polynomial.C.comp φ) v H
    p.Monic ∧ p.natDegree = m := by
  intro v p
  set k : Fin 4 := if idx = 0 then 2 else 3
  set l : Fin 4 := if idx = 0 then 3 else 2
  have hidx_cases : idx = 0 ∨ idx = 1 := by
    rcases (by omega : idx.1 = 0 ∨ idx.1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hterm_deg : ∀ e ∈ H.support,
      let t : Polynomial S := Polynomial.C (φ (H.coeff e)) * e.prod (fun i n => v i ^ n)
      (e = Finsupp.single k m → t = Polynomial.X ^ m) ∧
      (e ≠ Finsupp.single k m → t.natDegree < m ∧ t.coeff m = 0) := by
    intro e he t
    have hdeg_e : e 0 + e 1 + e 2 + e 3 = m := by
      have := hH (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
      simpa using this
    have hel : e l = 0 := hno e he
    have hprod : e.prod (fun i n => v i ^ n) = Polynomial.C (a ^ e 0 * b ^ e 1) * Polynomial.X ^ e k := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
      rcases hidx_cases with rfl | rfl
      · have hk2 : k = 2 := rfl
        have hl3 : l = 3 := rfl
        have he3 : e 3 = 0 := hl3 ▸ hel
        have hv0' : v 0 = Polynomial.C a := rfl
        have hv1' : v 1 = Polynomial.C b := rfl
        have hv2' : v 2 = Polynomial.X := rfl
        rw [hk2, hv0', hv1', hv2', he3, pow_zero, mul_one, ← Polynomial.C_pow, ← Polynomial.C_pow,
          ← Polynomial.C_mul]
      · have hk3 : k = 3 := rfl
        have hl2 : l = 2 := rfl
        have he2 : e 2 = 0 := hl2 ▸ hel
        have hv0' : v 0 = Polynomial.C a := rfl
        have hv1' : v 1 = Polynomial.C b := rfl
        have hv3' : v 3 = Polynomial.X := rfl
        rw [hk3, hv0', hv1', hv3', he2, pow_zero, mul_one, ← Polynomial.C_pow, ← Polynomial.C_pow,
          ← Polynomial.C_mul]
    have ht_eq : t = Polynomial.C (φ (H.coeff e) * (a ^ e 0 * b ^ e 1)) * Polynomial.X ^ e k := by
      dsimp only [t]; rw [hprod, ← mul_assoc, ← Polynomial.C_mul]
    constructor
    · intro hEq
      subst hEq
      have h0 : (Finsupp.single k m) 0 = 0 := by rcases hidx_cases with rfl | rfl <;> simp [k]
      have h1 : (Finsupp.single k m) 1 = 0 := by rcases hidx_cases with rfl | rfl <;> simp [k]
      have hk : (Finsupp.single k m) k = m := Finsupp.single_eq_same
      rw [ht_eq, h0, h1, hk, hmon, map_one, pow_zero, pow_zero, mul_one, mul_one, map_one, one_mul]
    · intro hNe
      have hek_lt : e k < m := by
        have hle : e k ≤ m := by
          rcases hidx_cases with rfl | rfl
          · change e 2 ≤ m; omega
          · change e 3 ≤ m; omega
        by_contra hge
        have hek_eq : e k = m := by omega
        apply hNe
        ext i
        rcases hidx_cases with rfl | rfl
        · have he2 : e 2 = m := hek_eq
          have he3 : e 3 = 0 := hel
          change e i = Finsupp.single (2 : Fin 4) m i
          fin_cases i <;> simp only [Finsupp.single_apply, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> omega
        · have he3 : e 3 = m := hek_eq
          have he2 : e 2 = 0 := hel
          change e i = Finsupp.single (3 : Fin 4) m i
          fin_cases i <;> simp only [Finsupp.single_apply, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> omega
      rw [ht_eq]
      constructor
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) hek_lt
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg (ne_of_lt hek_lt).symm]
  have hp_sum : p = ∑ e ∈ H.support, Polynomial.C (φ (H.coeff e)) * e.prod (fun i n => v i ^ n) := by
    dsimp only [p]
    conv_lhs => rw [H.as_sum]
    rw [MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.eval₂_monomial, RingHom.comp_apply]
  have hmem_k : Finsupp.single k m ∈ H.support := by
    rw [MvPolynomial.mem_support_iff, hmon]
    intro h0
    have := congrArg φ h0
    rw [map_one, map_zero] at this
    exact one_ne_zero this
  have hcoeff_m : p.coeff m = 1 := by
    rw [hp_sum, poly_finset_sum_coeff, Finset.sum_eq_single (Finsupp.single k m)]
    · rw [(hterm_deg _ hmem_k).1 rfl, Polynomial.coeff_X_pow_self]
    · intro e he hne; exact (hterm_deg e he).2 hne |>.2
    · intro h; exact (h hmem_k).elim
  have hdeg_le : p.natDegree ≤ m := by
    rw [hp_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    by_cases hEq : e = Finsupp.single k m
    · rw [(hterm_deg e he).1 hEq, Polynomial.natDegree_X_pow]
    · exact le_of_lt ((hterm_deg e he).2 hEq).1
  have hdeg_ge : m ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_m]; exact one_ne_zero)
  have hdeg : p.natDegree = m := le_antisymm hdeg_le hdeg_ge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_m], hdeg⟩

private lemma normContact_linChange_identities {A : Type} [CommRing A] [Algebra K A]
    [Algebra LGamma A] [IsScalarTower K LGamma A]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → A)
    (hQ2z : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hhz : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4 : z 4 = -MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))) :
    let MR1 := M.map (algebraMap K R1)
    let _ML := M.map (algebraMap K LGamma)
    let H' := linChangeHom M FptSymbols.genericH
    let Q1' := linChangeHom MR1 Q1_R1
    let Q2' := linChangeHom MR1 Q2_R1
    let g2' := linChangeHom MR1 g2_R1
    let A' := linChangeHom MR1 A_R1
    let B' := linChangeHom MR1 B_R1
    let h' := linChangeHom MR1 h_R1
    let zbase : Fin 4 → A := fun j => z j.castSucc
    let ev : MvPolynomial (Fin 4) R1 → A := fun P => MvPolynomial.aeval zbase (MvPolynomial.map r1ToLGamma P)
    z 4 ^ 3 + MvPolynomial.aeval zbase H' = 0 ∧
    ev g2' * ev (derMvPoly derR1 Q2') + (ev A' - ev B') * ev (derMvPoly derR1 h') +
      (3 * ev Q1' ^ 2) * ev (derMvPoly derR1 Q1') = 0 ∧
    (∀ k : Fin 4, MvPolynomial.aeval zbase (MvPolynomial.pderiv k H') =
      ev g2' * ev (MvPolynomial.pderiv k Q2') + (ev A' - ev B') * ev (MvPolynomial.pderiv k h') +
      (3 * ev Q1' ^ 2) * ev (MvPolynomial.pderiv k Q1')) ∧
    3 * z 4 ^ 2 = 3 * ev Q1' ^ 2 := by
  intro MR1 ML H' Q1' Q2' g2' A' B' h' zbase ev
  have hQ2_map : MvPolynomial.map r1ToLGamma Q2_R1 = Q2_L := by
    rw [Q2_R1, map_polyQ2, Q2_L]
    congr 1; funext j; exact r1ToLGamma_zVarsR1 j
  have hh_map : MvPolynomial.map r1ToLGamma h_R1 = h_L := by
    rw [h_R1, map_polyCurveH, h_L]
    congr 1; funext j; exact r1ToLGamma_zVarsR1 j
  have hML_comp : MR1.map r1ToLGamma = ML := by
    ext i j; simp [MR1, ML, r1ToLGamma_algebraMap_K]
  have hQ2'0 : ev Q2' = 0 := by
    dsimp only [ev, Q2']
    rw [map_linChangeHom, hML_comp, hQ2_map]; exact hQ2z
  have hh'0 : ev h' = 0 := by
    dsimp only [ev, h']
    rw [map_linChangeHom, hML_comp, hh_map]; exact hhz
  have hz4' : z 4 = -ev Q1' := by
    dsimp only [ev, Q1']
    rw [map_linChangeHom, hML_comp]; exact hz4
  -- Fundamental identity in `MvPolynomial (Fin 4) R1`: `map (algebraMap K R1) H' = Q1'^3 + Q2'*g2' + h'*(A' - B')`!
  have hH_R1 : MvPolynomial.map (algebraMap K R1) H' = Q1' ^ 3 + Q2' * g2' + h' * (A' - B') := by
    have hbase : MvPolynomial.map (algebraMap K R1) FptSymbols.genericH =
        Q1_R1 ^ 3 + Q2_R1 * g2_R1 + h_R1 * (A_R1 - B_R1) := by
      rw [← psiPoly_zVarsR1_eq_genericH]
      dsimp only [psiPoly, Q1_R1, Q2_R1, g2_R1, A_R1, B_R1, h_R1, polyCurveH]
      ring
    dsimp only [H', Q1', Q2', g2', A', B', h']
    rw [map_linChangeHom, hbase, map_add, map_add, map_pow, map_mul, map_mul, map_sub]
  have hev_H' : ∀ P : MvPolynomial (Fin 4) K, ev (MvPolynomial.map (algebraMap K R1) P) = MvPolynomial.aeval zbase P := by
    intro P
    dsimp only [ev]
    rw [MvPolynomial.map_map]
    have hcomp : r1ToLGamma.comp (algebraMap K R1) = algebraMap K LGamma :=
      RingHom.ext r1ToLGamma_algebraMap_K
    rw [hcomp]
    induction P using MvPolynomial.induction_on with
    | C c => simp [IsScalarTower.algebraMap_apply K LGamma A]
    | add u v hu hv => simp [hu, hv]
    | mul_X u i hu => simp [hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hev_H' H', hH_R1]
    dsimp only [ev]
    simp only [map_add, map_pow, map_mul, map_sub]
    change (z 4) ^ 3 + (ev Q1' ^ 3 + ev Q2' * ev g2' + ev h' * (ev A' - ev B')) = 0
    rw [hz4', hQ2'0, hh'0]; ring
  · have hd := congrArg (fun P => ev (derMvPoly derR1 P)) hH_R1
    rw [derMvPoly_map_algebraMap] at hd
    have h0 : ev 0 = 0 := by simp [ev]
    rw [h0] at hd
    simp only [map_add, Derivation.leibniz, pow_succ, pow_zero, one_mul, smul_eq_mul] at hd
    have hmul : ∀ u v : MvPolynomial (Fin 4) R1, ev (u * v) = ev u * ev v := fun u v => by simp [ev]
    have hadd : ∀ u v : MvPolynomial (Fin 4) R1, ev (u + v) = ev u + ev v := fun u v => by simp [ev]
    have hsub : ∀ u v : MvPolynomial (Fin 4) R1, ev (u - v) = ev u - ev v := fun u v => by simp [ev]
    simp only [hadd, hmul, hsub, hQ2'0, hh'0] at hd
    linear_combination -hd
  · intro k
    have hd := congrArg (fun P => ev (MvPolynomial.pderiv k P)) hH_R1
    have hpdK : MvPolynomial.pderiv k (MvPolynomial.map (algebraMap K R1) H') =
        MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv k H') := MvPolynomial.pderiv_map
    rw [hpdK, hev_H'] at hd
    simp only [map_add, Derivation.leibniz, pow_succ, pow_zero, one_mul, smul_eq_mul] at hd
    have hmul : ∀ u v : MvPolynomial (Fin 4) R1, ev (u * v) = ev u * ev v := fun u v => by simp [ev]
    have hadd : ∀ u v : MvPolynomial (Fin 4) R1, ev (u + v) = ev u + ev v := fun u v => by simp [ev]
    have hsub : ∀ u v : MvPolynomial (Fin 4) R1, ev (u - v) = ev u - ev v := fun u v => by simp [ev]
    simp only [hadd, hmul, hsub, hQ2'0, hh'0] at hd
    linear_combination hd
  · rw [hz4']; ring

private lemma dvr_ML_comp (M : Matrix (Fin 4) (Fin 4) K) :
    (M.map (algebraMap K R1)).map r1ToLGamma = M.map (algebraMap K LGamma) := by
  ext a b; simp [r1ToLGamma_algebraMap_K]

private lemma dvr_Q2_R1_map (M : Matrix (Fin 4) (Fin 4) K) :
    MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) Q2_R1) =
      linChangeHom (M.map (algebraMap K LGamma)) Q2_L := by
  rw [map_linChangeHom, dvr_ML_comp, Q2_R1, map_polyQ2, Q2_L]
  congr 1; congr 1; funext l; exact r1ToLGamma_zVarsR1 l

private lemma dvr_h_R1_map (M : Matrix (Fin 4) (Fin 4) K) :
    MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) h_R1) =
      linChangeHom (M.map (algebraMap K LGamma)) h_L := by
  rw [map_linChangeHom, dvr_ML_comp, h_R1, map_polyCurveH, h_L]
  congr 1; congr 1; funext l; exact r1ToLGamma_zVarsR1 l

private lemma dvr_Q1_R1_map (M : Matrix (Fin 4) (Fin 4) K) :
    MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) Q1_R1) =
      linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1) := by
  rw [map_linChangeHom, dvr_ML_comp]

private lemma dvr_Art_map (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    let ML := M.map (algebraMap K LGamma)
    linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)) =
      match j with
      | 0 => linChangeHom ML Q2_L
      | 1 => linChangeHom ML h_L
      | 2 => (3 : LGamma) • (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) ^ 2
      | 3 => MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) g2_R1) := by
  intro ML
  have hcomp_z : ∀ k : Fin 45, (r1ToLGamma.comp zPolyToR1) (zVars k) = algebraMap ZPoly LGamma (zVars k) := fun k => by
    simp [zVars, zPolyToR1, r1ToLGamma_zVarsR1]
  fin_cases j
  · change linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (polyQ2 zVars)) = linChangeHom ML Q2_L
    rw [map_polyQ2]; simp_rw [hcomp_z]; rfl
  · change linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (polyCurveH zVars)) = linChangeHom ML h_L
    rw [map_polyCurveH]; simp_rw [hcomp_z]; rfl
  · change linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) ((3 : ZPoly) • (polyQ1 zVars) ^ 2)) =
      (3 : LGamma) • (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) ^ 2
    rw [Algebra.smul_def, map_mul, map_pow, map_polyQ1]
    have h3 : MvPolynomial.map (r1ToLGamma.comp zPolyToR1)
        (algebraMap ZPoly (MvPolynomial (Fin 4) ZPoly) 3) = MvPolynomial.C (3 : LGamma) := by
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.map_C, map_ofNat]
    rw [h3, map_mul, linChangeHom_C, map_pow, ← MvPolynomial.smul_eq_C_mul]
    congr 1; congr 1
    rw [Q1_R1, map_polyQ1]
    congr 1; congr 1; funext l; simp [zVars, zPolyToR1, r1ToLGamma_zVarsR1]
  · change linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (polyG2 zVars)) = _
    rw [map_linChangeHom, dvr_ML_comp, g2_R1, map_polyG2, map_polyG2]
    congr 1; congr 1; funext l; simp [zVars, zPolyToR1, r1ToLGamma_zVarsR1]

private theorem regPrepBundle_proof : RegPrepBundle where
  eval2_homog_monic_deg := @eval2_homog_monic_deg
  normContact_linChange_identities := @normContact_linChange_identities
  dvr_ML_comp := @dvr_ML_comp
  dvr_Q2_R1_map := @dvr_Q2_R1_map
  dvr_h_R1_map := @dvr_h_R1_map
  dvr_Q1_R1_map := @dvr_Q1_R1_map
  dvr_Art_map := @dvr_Art_map

end RegPrepProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegPrepBundle :=
  FptGlobalOneForm.regPrepBundle_proof
