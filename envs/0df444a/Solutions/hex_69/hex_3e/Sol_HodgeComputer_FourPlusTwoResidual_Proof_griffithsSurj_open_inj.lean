-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_inj
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:49:25.89608+00:00
-- url     : https://prove2.me/submissions/a5fa8e22-653d-4289-a154-ff7d75564454

import Definitions.hex_21.hex_9a.Def_HodgeComputerFPT_GriffithsSurj_OpenHelper

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenInjProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

private lemma polyFormWeight_induction (w : ℤ) (q : ℕ)
    (P : DeRhamAlg K (Poly4 K) → Prop)
    (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmon : ∀ (p : Poly4 K) (z : DeRhamAlg K (Poly4 K)),
      p ∈ homogSubZ K (w - q) → z ∈ constDeRhamAlg K →
      z ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) → P (p • z))
    {ω : deRhamModule K (Poly4 K) q} (hω : ω ∈ polyFormWeight K w q) :
    P ω.1 := by
  have hrev : ∀ (l : List (Fin 4)) (r : ℕ) (x : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r),
      koszulAllInHomog (K := K) (w - q) (l.map fun _ => (0 : Poly4 K)) r x →
      ∀ (k : ℕ) (hk : k + r = q) (u : DeRhamAlg K (Poly4 K)),
        u ∈ constDeRhamAlg K → u ∈ ⋀[Poly4 K]^k (KaehlerDifferential K (Poly4 K)) →
        P (u * koszulToExt (fun _ => 0) l r x) := by
    intro l
    induction l with
    | nil =>
      intro r x hx k hk u hu_c hu_d
      cases r with
      | zero =>
        have hk' : k = q := by omega
        subst hk'
        let x0 : Poly4 K := x
        change x0 ∈ homogSubZ K (w - k) at hx
        change P (u * algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x0)
        rw [← Algebra.commutes x0 u, ← Algebra.smul_def]
        exact hmon x0 u hx hu_c hu_d
      | succ r' =>
        change P (u * 0); rw [mul_zero]; exact h0
    | cons i tl ih =>
      intro r x hx k hk u hu_c hu_d
      cases r with
      | zero => exact ih 0 x hx k hk u hu_c hu_d
      | succ r' =>
        change P (u * (koszulToExt (fun _ => 0) tl (r' + 1) x.1 +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' x.2))
        rw [mul_add]
        refine hadd _ _ (ih (r' + 1) x.1 hx.1 k hk u hu_c hu_d) ?_
        rw [← mul_assoc]
        have hu1_c : u * ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) ∈ constDeRhamAlg K :=
          mul_mem hu_c (ι_polyBasis_mem_constDeRhamAlg i)
        have hu1_d : u * ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) ∈
            ⋀[Poly4 K]^(k + 1) (KaehlerDifferential K (Poly4 K)) :=
          (deRhamWedge K (Poly4 K) k 1 ⟨u, hu_d⟩
            ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i), by simp⟩).2
        exact ih r' x.2 hx.2 (k + 1) (by omega) _ hu1_c hu1_d
  have h1 := hrev allIdx4 q (polyDeRhamEquivKoszul (fun _ => 0) q ω) hω 0 (zero_add q) 1
    (one_mem _) ⟨1, by rw [LinearMap.toSpanSingleton_apply, one_smul]⟩
  have heq : koszulToExt (fun _ => 0) allIdx4 q (polyDeRhamEquivKoszul (fun _ => 0) q ω) = ω.1 :=
    congrArg Subtype.val ((polyDeRhamEquivKoszul (fun _ => 0) q).left_inv ω)
  rwa [one_mul, heq] at h1

omit [CharZero K] in
lemma openTH_iotaCub_u_mul_xi_sq (hH : H.IsHomogeneous 6) (r : Fin 4) :
    openTH_iotaCub hH r CubicExt.uElem *
        CubicExt.ofBase (K := K) (h := algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) H)
          ((algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) (MvPolynomial.X r)) ^ 2) =
      CubicExt.uElem := by
  apply CubicExt.ext
  · simp [openTH_iotaCub, CubicExt.uElem, CubicExt.ofBase, CubicExt.mul_p0]
  · simp only [openTH_iotaCub, CubicExt.uElem, CubicExt.ofBase, CubicExt.mul_p1,
      AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      map_zero, map_one, mul_zero, zero_mul, zero_add, mul_one]
    change (openTH_xi H r) ^ 2 * (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) (MvPolynomial.X r)) ^ 2 - 0 = 1
    rw [sub_zero, ← mul_pow, openTH_xi_mul H r, one_pow]
  · simp [openTH_iotaCub, CubicExt.uElem, CubicExt.ofBase, CubicExt.mul_p2]

private lemma locAwayXiGToProjSec_algebraMap (hH : H.IsHomogeneous 6) (i : Fin 4) (P : Poly4 K) :
    locAwayXiGToProjSec K i H (mem_P3Grad_of_isHomog K hH)
      (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) P) =
      projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) rfl
        ((p3AwayEquivPoly K i).symm (dehomogPoly K i P)) := by
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  let gAlg : Poly4 K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
    ((projAwayMapAlg (p3ZeroEquiv K) hH6 rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom).comp
      (dehomogPoly K i)
  have hu : IsUnit (gAlg.toRingHom (MvPolynomial.X i * H)) := by
    change IsUnit (gAlg (MvPolynomial.X i * H))
    rw [map_mul]
    have hXi : gAlg (MvPolynomial.X i) = 1 := by simp only [gAlg, AlgHom.comp_apply, dehomogPoly_X_self, map_one]
    have hGu : IsUnit (gAlg H) := by
      let f := (projAwayMapAlg (p3ZeroEquiv K) hH6 rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
      let _ := f.toRingHom.toAlgebra
      have := isLocalization_away_p3XiG K i H hH6
      exact IsLocalization.Away.algebraMap_isUnit (S := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H))
        (dehomogPoly K i H)
    rw [hXi, one_mul]; exact hGu
  exact IsLocalization.Away.lift_eq (MvPolynomial.X i * H) hu P

private lemma openTH_sigma_X (hH : H.IsHomogeneous 6) (i j : Fin 4) :
    ((projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)) (toPolyLoc H (MvPolynomial.X j)) =
      openTH_xi H i * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X j) := by
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  change (locAwayXiGToProjSec K i H hH6 (openTH_locHToXiH H i (toPolyLoc H (MvPolynomial.X j)))).val = _
  rw [openTH_locHToXiH_toPolyLoc H i (MvPolynomial.X j), locAwayXiGToProjSec_algebraMap hH i (MvPolynomial.X j),
      p3AwayEquivPoly_symm_dehomog K i (MvPolynomial.X j) (mem_P3Grad_X K j),
      ProjSecAway.mk, val_projAwayMapAlg, pow_one, ← Localization.mk_one_eq_algebraMap]
  dsimp only [openTH_xi]
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one]; ring⟩

private lemma openTH_sigma_homog (hH : H.IsHomogeneous 6) (i : Fin 4) {d : ℕ} {P : Poly4 K}
    (hP : P.IsHomogeneous d) :
    ((projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)) (toPolyLoc H P) =
      (openTH_xi H i) ^ d * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) P := by
  let Li := Localization.Away (MvPolynomial.X i * H)
  let σi : PolyLoc H →ₐ[K] Li := (projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)
  change σi (toPolyLoc H P) = (openTH_xi H i) ^ d * algebraMap (Poly4 K) Li P
  conv_lhs => rw [P.as_sum, map_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ j : Fin 4, e j = d := by
    have h0 := hP (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp only [zero_smul])] at h0
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using h0
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod, map_prod]
  have hX : ∀ j : Fin 4, σi (toPolyLoc H (MvPolynomial.X j)) =
      openTH_xi H i * algebraMap (Poly4 K) Li (MvPolynomial.X j) := openTH_sigma_X hH i
  simp_rw [map_pow, hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  have hC : σi (toPolyLoc H (MvPolynomial.C (P.coeff e))) = algebraMap (Poly4 K) Li (MvPolynomial.C (P.coeff e)) := by
    change σi (algebraMap K (PolyLoc H) (P.coeff e)) = algebraMap K Li (P.coeff e)
    exact σi.commutes (P.coeff e)
  rw [hC]; ring

omit [CharZero K] in
private lemma deRhamAlgMap_scale_ιMulti {L : Type u} [CommRing L] [Algebra K L]
    (f g : Poly4 K →ₐ[K] L) (ξ : L) (i : Fin 4)
    (hdx : ∀ j : Fin 4,
      ExteriorAlgebra.ι L (kaehlerMap f (polyBasis (K := K) j)) =
        ξ • (ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) j)) -
          (g (MvPolynomial.X j) * ξ) • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))))
    (r : ℕ) (idx : Fin r → Fin 4) :
    deRhamAlgMap f (ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx)) =
      ξ ^ r • (deRhamAlgMap g (ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx)) -
        (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
          deRhamAlgMap g (eulerContrS (ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx)))) := by
  induction r with
  | zero =>
    have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 (polyBasis (K := K) ∘ idx) =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) 1 := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [h1, eulerContrS, interiorContraction_algebraMap, map_zero, mul_zero, sub_zero, pow_zero, one_smul,
        map_one, map_one, map_one]
  | succ r' ih =>
    have hsplit : ExteriorAlgebra.ιMulti (Poly4 K) (r' + 1) (polyBasis (K := K) ∘ idx) =
        ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0)) *
          ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx) := by
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.prod_cons, Function.comp_apply, Fin.tail]
    rw [hsplit, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, hdx (idx 0),
        ih (Fin.tail idx), pow_succ', smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    let dxi := ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))
    let dx0 := ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) (idx 0)))
    let Y := deRhamAlgMap g (ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx))
    let EY := deRhamAlgMap g (eulerContrS (ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx)))
    have hEsplit : deRhamAlgMap g (eulerContrS (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0)) *
          ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx))) =
        g (MvPolynomial.X (idx 0)) • Y - dx0 * EY := by
      rw [eulerContrS, interiorContraction_mul, interiorContraction_ι, eulerCoordS_polyBasis,
          deRhamParity_ι, neg_mul, ← Algebra.smul_def, map_add, map_neg, map_mul,
          deRhamAlgMap_smul_alg, deRhamAlgMap_ι, ← sub_eq_add_neg]; rfl
    rw [hEsplit]
    have hac : dx0 * dxi = -(dxi * dx0) := by
      have hsq := ExteriorAlgebra.ι_sq_zero (R := L) (kaehlerMap g (polyBasis (K := K) (idx 0)) + kaehlerMap g (polyBasis (K := K) i))
      rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
      exact eq_neg_of_add_eq_zero_left hsq
    exact exterior_iota_mul_step ξ (g (MvPolynomial.X (idx 0))) dxi dx0 Y EY
      (ExteriorAlgebra.ι_sq_zero _) hac

omit [CharZero K] in
private lemma deRhamAlgMap_scale_koszul {L : Type u} [CommRing L] [Algebra K L]
    (f g : Poly4 K →ₐ[K] L) (ξ : L) (i : Fin 4)
    (hdx : ∀ j : Fin 4,
      ExteriorAlgebra.ι L (kaehlerMap f (polyBasis (K := K) j)) =
        ξ • (ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) j)) -
          (g (MvPolynomial.X j) * ξ) • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))))
    (l : List (Fin 4)) (r : ℕ)
    (x : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r)
    (hx : koszulAllInHomog (K := K) 0 (l.map fun _ => (0 : Poly4 K)) r x)
    (m : ℕ) (pre : Fin m → Fin 4) :
    deRhamAlgMap f
        (ExteriorAlgebra.ιMulti (Poly4 K) m (polyBasis (K := K) ∘ pre) * koszulToExt (fun _ => 0) l r x) =
      ξ ^ (m + r) • (deRhamAlgMap g
          (ExteriorAlgebra.ιMulti (Poly4 K) m (polyBasis (K := K) ∘ pre) * koszulToExt (fun _ => 0) l r x) -
        (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
          deRhamAlgMap g (eulerContrS
            (ExteriorAlgebra.ιMulti (Poly4 K) m (polyBasis (K := K) ∘ pre) * koszulToExt (fun _ => 0) l r x))) := by
  induction l generalizing r m with
  | nil =>
    cases r with
    | zero =>
      let x' : Poly4 K := x
      have hx0 : x'.IsHomogeneous 0 := by
        have h1 : x' ∈ homogSubZ K 0 := hx
        unfold homogSubZ at h1
        have h2 : x' ∈ MvPolynomial.homogeneousSubmodule (Fin 4) K 0 := by simpa using h1
        exact h2
      have hxC : x' = MvPolynomial.C (x'.coeff 0) := by
        ext e
        rw [MvPolynomial.coeff_C]
        split_ifs with he
        · subst he; rfl
        · by_contra hne
          have hw := hx0 hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp only [zero_smul])] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          apply he; ext j
          exact (Finset.sum_eq_zero_iff.mp hw j (Finset.mem_univ j)).symm
      let c := x'.coeff 0
      have hkx : koszulToExt (K := K) (fun _ => 0) [] 0 x =
          algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := by
        change algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x' = _
        rw [hxC]
      have hsm : ∀ z : DeRhamAlg K (Poly4 K),
          z * algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) = c • z := fun z => by
        rw [← Algebra.commutes, ← Algebra.smul_def, show MvPolynomial.C c = algebraMap K (Poly4 K) c from rfl,
            algebraMap_smul]
      rw [hkx, hsm, map_smul, map_smul, LinearMap.map_smul_of_tower, map_smul, mul_smul_comm, ← smul_sub,
          smul_comm (ξ ^ (m + 0)) c, add_zero, deRhamAlgMap_scale_ιMulti f g ξ i hdx m pre]
    | succ _ =>
      have hk0 : koszulToExt (K := K) (fun _ => 0) [] (_ + 1) x = 0 := rfl
      rw [hk0, mul_zero, map_zero, map_zero, map_zero, map_zero, mul_zero, sub_zero, smul_zero]
  | cons a tl ih =>
    cases r with
    | zero => exact ih 0 x hx m pre
    | succ r' =>
      rcases x with ⟨x1, x2⟩
      have hkz : koszulToExt (K := K) (fun _ => 0) (a :: tl) (r' + 1) (x1, x2) =
          koszulToExt (fun _ => 0) tl (r' + 1) x1 +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) * koszulToExt (fun _ => 0) tl r' x2 := rfl
      rw [hkz, mul_add, map_add, map_add, map_add, map_add, mul_add, ih (r' + 1) x1 hx.1 m pre]
      have hsnoc : ExteriorAlgebra.ιMulti (Poly4 K) m (polyBasis (K := K) ∘ pre) *
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) =
          ExteriorAlgebra.ιMulti (Poly4 K) (m + 1) (polyBasis (K := K) ∘ Fin.snoc pre a) := by
        simp only [ExteriorAlgebra.ιMulti_apply]
        have hcomp : List.ofFn (fun j : Fin (m + 1) =>
              ExteriorAlgebra.ι (Poly4 K) ((polyBasis (K := K) ∘ Fin.snoc pre a) j)) =
            List.ofFn (fun j : Fin m => ExteriorAlgebra.ι (Poly4 K) ((polyBasis (K := K) ∘ pre) j)) ++
              [ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)] := by
          refine List.ext_getElem (by simp) fun n h1 h2 => ?_
          simp only [List.length_ofFn] at h1
          by_cases hn : n < m
          · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hn]), List.getElem_ofFn]
            simp [Function.comp_apply, Fin.snoc, hn]
          · have hnm : n = m := by omega
            subst hnm; rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
            simp [Function.comp_apply, Fin.snoc]
        rw [hcomp, List.prod_append, List.prod_singleton]
      rw [← mul_assoc, hsnoc, ih r' x2 hx.2 (m + 1) (Fin.snoc pre a),
          show m + 1 + r' = m + (r' + 1) by omega, ← smul_add]
      congr 1; abel

private lemma deRhamAlgMap_scale_polyForm {L : Type u} [CommRing L] [Algebra K L]
    (f g : Poly4 K →ₐ[K] L) (ξ : L) (i : Fin 4)
    (hdx : ∀ j : Fin 4,
      ExteriorAlgebra.ι L (kaehlerMap f (polyBasis (K := K) j)) =
        ξ • (ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) j)) -
          (g (MvPolynomial.X j) * ξ) • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))))
    (hhom : ∀ (d : ℕ) (P : Poly4 K), P.IsHomogeneous d → f P = ξ ^ d * g P)
    (p k : ℕ) (β : deRhamModule K (Poly4 K) p) (hβ_wt : β ∈ polyFormWeight K (6 * (k : ℤ) - 2) p) :
    deRhamAlgMap f β.1 =
      ξ ^ (6 * k - 2) • (deRhamAlgMap g β.1 -
        (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
          deRhamAlgMap g (eulerContrS β.1)) := by
  by_cases hk : 6 * (k : ℤ) - 2 < p
  · have h0 : β = 0 := by rw [polyFormWeight_eq_bot_of_lt hk] at hβ_wt; exact hβ_wt
    rw [h0]; simp
  · push Not at hk
    refine polyFormWeight_induction (6 * (k : ℤ) - 2) p
      (fun x => deRhamAlgMap f x =
        ξ ^ (6 * k - 2) • (deRhamAlgMap g x -
          (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
            deRhamAlgMap g (eulerContrS x)))
      (by simp)
      (fun u v hu hv => by rw [map_add, map_add, map_add, map_add, mul_add, hu, hv, ← smul_add]; congr 1; abel)
      (fun P z hP hz_c hz_d => ?_) hβ_wt
    have hP_deg : P.IsHomogeneous ((6 * (k : ℤ) - 2 - p).toNat) := by
      unfold homogSubZ at hP
      have hnn : 0 ≤ 6 * (k : ℤ) - 2 - p := by omega
      have hP' : P ∈ MvPolynomial.homogeneousSubmodule (Fin 4) K (6 * (k : ℤ) - 2 - p).toNat := by
        simpa only [hnn, ↓reduceIte] using hP
      exact hP'
    have hsum_deg : (6 * (k : ℤ) - 2 - p).toNat + p = 6 * k - 2 := by omega
    have hz_scale : deRhamAlgMap f z =
        ξ ^ p • (deRhamAlgMap g z -
          (ξ • ExteriorAlgebra.ι L (kaehlerMap g (polyBasis (K := K) i))) *
            deRhamAlgMap g (eulerContrS z)) := by
      have hz_eq := congrArg Subtype.val ((polyDeRhamEquivKoszul (K := K) (fun _ => 0) p).left_inv ⟨z, hz_d⟩)
      have hkz_c : koszulAllInHomog (K := K) 0 (allIdx4.map fun _ => (0 : Poly4 K)) p
          (extToKoszul (K := K) (fun _ => 0) allIdx4 p z) := by
        have h1mem : (1 : Poly4 K) ∈ homogSubZ K ((p : ℤ) - p) := by
          rw [sub_self]; simp only [homogSubZ, le_refl, ↓reduceIte]
          exact MvPolynomial.isHomogeneous_one (Fin 4) K
        have h1 : (⟨(1 : Poly4 K) • z, Submodule.smul_mem _ _ hz_d⟩ : deRhamModule K (Poly4 K) p) ∈ polyFormWeight K p p :=
          smul_const_mem_polyFormWeight (w := p) (q := p) h1mem hz_c hz_d
        have h2 : koszulAllInHomog (K := K) ((p : ℤ) - p) (allIdx4.map fun _ => (0 : Poly4 K)) p
            (extToKoszul (K := K) (fun _ => 0) allIdx4 p ((1 : Poly4 K) • z)) := h1
        simpa only [sub_self, one_smul] using h2
      have hres := deRhamAlgMap_scale_koszul f g ξ i hdx allIdx4 p
        (extToKoszul (fun _ => 0) allIdx4 p z) hkz_c 0 Fin.elim0
      have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 (polyBasis (K := K) ∘ Fin.elim0) = 1 := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [h1, one_mul, zero_add] at hres
      change koszulToExt (fun _ => 0) allIdx4 p (extToKoszul (fun _ => 0) allIdx4 p z) = z at hz_eq
      rwa [hz_eq] at hres
    have hcoeff : ξ ^ ((6 * (k : ℤ) - 2 - p).toNat) * g P * ξ ^ p = ξ ^ (6 * k - 2) * g P := by
      rw [mul_right_comm, ← pow_add, hsum_deg]
    have hEsmul : eulerContrS (P • z) = P • eulerContrS z := map_smul (eulerContrS (K := K)) P z
    rw [deRhamAlgMap_smul_alg, hhom _ P hP_deg, hz_scale, smul_smul, hcoeff, mul_smul, smul_sub,
        hEsmul, deRhamAlgMap_smul_alg, deRhamAlgMap_smul_alg, ← mul_smul_comm]

omit [CharZero K] in
private lemma deRhamAlgMap_rho_scale_step {L : Type u} [CommRing L] [Algebra K L]
    (σi lMap : PolyLoc H →ₐ[K] L) (toL : Poly4 K →ₐ[K] L)
    (hcomp_L : lMap.comp (toPolyLoc H) = toL)
    (xi_val x_val invH_L : L) (hinvH_L : lMap (invH H) = invH_L)
    (hσi_invH : σi (invH H) = x_val ^ 6 * invH_L)
    (hxi_mul : xi_val * x_val = 1)
    (p k : ℕ) (hk : 2 ≤ 6 * k) (β : deRhamModule K (Poly4 K) p)
    (α_val : DeRhamAlg K (PolyLoc H)) (hα : α_val = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1)
    (hscale : deRhamAlgMap (σi.comp (toPolyLoc H)) β.1 = xi_val ^ (6 * k - 2) • deRhamAlgMap toL β.1) :
    deRhamAlgMap σi α_val = x_val ^ 2 • deRhamAlgMap lMap α_val := by
  rw [hα, deRhamAlgMap_smul_alg, deRhamAlgMap_smul_alg, map_pow, map_pow, hσi_invH, hinvH_L,
      mul_pow, ← pow_mul, deRhamAlgMap_comp_apply_eq σi (toPolyLoc H) (σi.comp (toPolyLoc H)) rfl,
      hscale, smul_smul, smul_smul, deRhamAlgMap_comp_apply_eq lMap (toPolyLoc H) toL hcomp_L]
  refine congrArg (· • deRhamAlgMap toL β.1) ?_
  have hpow : x_val ^ (6 * k) * xi_val ^ (6 * k - 2) = x_val ^ 2 := by
    conv_lhs => arg 1; rw [show 6 * k = 2 + (6 * k - 2) by omega, pow_add]
    rw [mul_assoc, ← mul_pow, mul_comm x_val xi_val, hxi_mul, one_pow, mul_one]
  calc x_val ^ (6 * k) * invH_L ^ k * xi_val ^ (6 * k - 2)
      = (x_val ^ (6 * k) * xi_val ^ (6 * k - 2)) * invH_L ^ k := by ring
    _ = x_val ^ 2 * invH_L ^ k := by rw [hpow]

private lemma openTH_sigma_invH (hH : H.IsHomogeneous 6) (i : Fin 4) :
    ((projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)) (invH H) =
      (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i)) ^ 6 *
        openTH_locHToXiH H i (invH H) := by
  let Li := Localization.Away (MvPolynomial.X i * H)
  let toLi : Poly4 K →ₐ[K] Li := IsScalarTower.toAlgHom K (Poly4 K) Li
  let σi : PolyLoc H →ₐ[K] Li := (projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)
  change σi (invH H) = (toLi (MvPolynomial.X i)) ^ 6 * openTH_locHToXiH H i (invH H)
  have hxi_toLi : openTH_xi H i * toLi (MvPolynomial.X i) = 1 := openTH_xi_mul H i
  apply (openTH_isUnit_H_away H i).mul_right_cancel
  have h1 : σi (invH H) * toLi H = (toLi (MvPolynomial.X i)) ^ 6 := by
    have hH_eq : σi (toPolyLoc H H) = (openTH_xi H i) ^ 6 * toLi H := openTH_sigma_homog hH i hH
    have hxi6 : (toLi (MvPolynomial.X i)) ^ 6 * (openTH_xi H i) ^ 6 = 1 := by
      rw [← mul_pow, mul_comm (toLi (MvPolynomial.X i)), hxi_toLi, one_pow]
    calc σi (invH H) * toLi H
        = σi (invH H) * (((toLi (MvPolynomial.X i)) ^ 6 * (openTH_xi H i) ^ 6) * toLi H) := by
          rw [hxi6, one_mul]
      _ = (toLi (MvPolynomial.X i)) ^ 6 * (σi (invH H) * σi (toPolyLoc H H)) := by rw [hH_eq]; ring
      _ = (toLi (MvPolynomial.X i)) ^ 6 := by rw [← map_mul, invH_mul_toPolyLoc_H, map_one, mul_one]
  have h2 : ((toLi (MvPolynomial.X i)) ^ 6 * openTH_locHToXiH H i (invH H)) * toLi H = (toLi (MvPolynomial.X i)) ^ 6 := by
    have htoLi_H : toLi H = openTH_locHToXiH H i (toPolyLoc H H) := (openTH_locHToXiH_toPolyLoc H i H).symm
    rw [mul_assoc, htoLi_H, ← map_mul, invH_mul_toPolyLoc_H, map_one, mul_one]
  exact h1.trans h2.symm

private lemma smul_dx_alg {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ξ x : R) (v w : M) :
    ξ • v + x • (-(ξ ^ 2) • w) = ξ • (v - (x * ξ) • w) := by
  rw [neg_smul, smul_neg, smul_smul, smul_sub, smul_smul, sub_eq_add_neg,
    show x * ξ ^ 2 = ξ * (x * ξ) by ring]

private lemma openTH_sigma_dx (hH : H.IsHomogeneous 6) (i j : Fin 4) :
    let Li := Localization.Away (MvPolynomial.X i * H)
    let toLi : Poly4 K →ₐ[K] Li := IsScalarTower.toAlgHom K (Poly4 K) Li
    let σi : PolyLoc H →ₐ[K] Li := (projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)
    ExteriorAlgebra.ι Li (kaehlerMap (σi.comp (toPolyLoc H)) (polyBasis (K := K) j)) =
      openTH_xi H i • (ExteriorAlgebra.ι Li (kaehlerMap toLi (polyBasis (K := K) j)) -
        (toLi (MvPolynomial.X j) * openTH_xi H i) •
          ExteriorAlgebra.ι Li (kaehlerMap toLi (polyBasis (K := K) i))) := by
  intro Li toLi σi
  have hxi_toLi : openTH_xi H i * toLi (MvPolynomial.X i) = 1 := openTH_xi_mul H i
  have hD_ξ : KaehlerDifferential.D K Li (openTH_xi H i) =
      -((openTH_xi H i) ^ 2) • KaehlerDifferential.D K Li (toLi (MvPolynomial.X i)) := by
    have h0 := congrArg (KaehlerDifferential.D K Li) hxi_toLi
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    have h1 := congrArg (openTH_xi H i • ·) h0
    rw [smul_zero, smul_add, smul_smul, smul_smul, mul_comm (openTH_xi H i), hxi_toLi, one_smul, ← sq] at h1
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h1
  have hX : σi (toPolyLoc H (MvPolynomial.X j)) = openTH_xi H i * toLi (MvPolynomial.X j) :=
    openTH_sigma_X hH i j
  simp only [polyBasis_apply, kaehlerMap_D, AlgHom.comp_apply]
  rw [hX, Derivation.leibniz, hD_ξ, map_add, map_smul, map_smul, map_smul]
  exact smul_dx_alg (openTH_xi H i) (toLi (MvPolynomial.X j))
    (ExteriorAlgebra.ι Li (KaehlerDifferential.D K Li (toLi (MvPolynomial.X j))))
    (ExteriorAlgebra.ι Li (KaehlerDifferential.D K Li (toLi (MvPolynomial.X i))))

private lemma openTH_rho_scale_euler_zero (hH : H.IsHomogeneous 6) (p : ℕ) (i : Fin 4)
    (α : eulerSub H hH p) (k : ℕ) (β : deRhamModule K (Poly4 K) p)
    (hβ_eq : α.1.1.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1) :
    deRhamAlgMap (IsScalarTower.toAlgHom K (Poly4 K) (Localization.Away (MvPolynomial.X i * H)))
      (eulerContrS β.1) = 0 := by
  let Li := Localization.Away (MvPolynomial.X i * H)
  let toLi : Poly4 K →ₐ[K] Li := IsScalarTower.toAlgHom K (Poly4 K) Li
  have hcomp_L : (openTH_locHToXiH H i).comp (toPolyLoc H) = toLi := by
    apply AlgHom.ext; intro P; exact openTH_locHToXiH_toPolyLoc H i P
  have h1 : deRhamAlgMap (openTH_locHToXiH H i) (eulerContrH H α.1.1) = 0 := by rw [α.2, map_zero]
  rw [hβ_eq, eulerContrH, map_smul, ← eulerContrH, eulerContrH_deRhamAlgMap,
      deRhamAlgMap_smul_alg, map_pow,
      deRhamAlgMap_comp_apply_eq (openTH_locHToXiH H i) (toPolyLoc H) toLi hcomp_L] at h1
  have hmul1 : toLi H * openTH_locHToXiH H i (invH H) = 1 := by
    have htoLi_H : toLi H = openTH_locHToXiH H i (toPolyLoc H H) := (openTH_locHToXiH_toPolyLoc H i H).symm
    rw [htoLi_H, ← map_mul, toPolyLoc_H_mul_invH, map_one]
  exact smul_pow_cancel_zero hmul1 k h1

private lemma openTH_rho_scale_alg (hH : H.IsHomogeneous 6) (p : ℕ) (i : Fin 4)
    (α : eulerSub H hH p) (k : ℕ) (β : deRhamModule K (Poly4 K) p)
    (hβ_wt : β ∈ polyFormWeight K (6 * (k : ℤ) - 2) p)
    (hβ_eq : α.1.1.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1) :
    let Li := Localization.Away (MvPolynomial.X i * H)
    let toLi : Poly4 K →ₐ[K] Li := IsScalarTower.toAlgHom K (Poly4 K) Li
    let σi : PolyLoc H →ₐ[K] Li := (projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)
    deRhamAlgMap σi α.1.1.1 =
      (toLi (MvPolynomial.X i)) ^ 2 • deRhamAlgMap (openTH_locHToXiH H i) α.1.1.1 := by
  intro Li toLi σi
  have hcomp_L : (openTH_locHToXiH H i).comp (toPolyLoc H) = toLi := by
    apply AlgHom.ext; intro P; exact openTH_locHToXiH_toPolyLoc H i P
  by_cases hk0 : k = 0
  · subst hk0
    have hβ0 : β = 0 := by
      rw [polyFormWeight_eq_bot_of_lt (by simp; omega : 6 * ((0 : ℕ) : ℤ) - 2 < p)] at hβ_wt
      exact hβ_wt
    have hα0 : α.1.1.1 = 0 := by rw [hβ_eq, hβ0]; simp
    rw [hα0, map_zero, map_zero, smul_zero]
  · have hE0 : deRhamAlgMap toLi (eulerContrS β.1) = 0 :=
      openTH_rho_scale_euler_zero hH p i α k β hβ_eq
    have hscale0 := deRhamAlgMap_scale_polyForm (σi.comp (toPolyLoc H)) toLi (openTH_xi H i) i
      (openTH_sigma_dx hH i) (fun _ _ hP => openTH_sigma_homog hH i hP) p k β hβ_wt
    rw [hE0, mul_zero, sub_zero] at hscale0
    exact deRhamAlgMap_rho_scale_step σi (openTH_locHToXiH H i) toLi hcomp_L
      (openTH_xi H i) (toLi (MvPolynomial.X i)) (openTH_locHToXiH H i (invH H))
      rfl (openTH_sigma_invH hH i) (openTH_xi_mul H i) p k (by omega) β α.1.1.1 hβ_eq hscale0

lemma openTH_rho_scale (hH : H.IsHomogeneous 6) (p : ℕ) (i : Fin 4)
    (α : eulerSub H hH p) :
    deRhamMap (projSecToLocAway K (MvPolynomial.X i * H)) p (deRhamMap (openTH_rho hH i) p α.1.1) =
      (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i)) ^ 2 •
        deRhamMap (openTH_locHToXiH H i) p α.1.1 := by
  let Li := Localization.Away (MvPolynomial.X i * H)
  let σi : PolyLoc H →ₐ[K] Li := (projSecToLocAway K (MvPolynomial.X i * H)).comp (openTH_rho hH i)
  obtain ⟨k, β, hβ_wt, hβ_eq⟩ := α.1.2
  apply Subtype.ext
  change deRhamAlgMap (projSecToLocAway K (MvPolynomial.X i * H)) (deRhamAlgMap (openTH_rho hH i) α.1.1) =
    (IsScalarTower.toAlgHom K (Poly4 K) Li (MvPolynomial.X i)) ^ 2 • deRhamAlgMap (openTH_locHToXiH H i) α.1.1
  rw [deRhamAlgMap_comp_apply_eq (projSecToLocAway K (MvPolynomial.X i * H)) (openTH_rho hH i) σi rfl]
  exact openTH_rho_scale_alg hH p i α k β hβ_wt hβ_eq

private lemma tkAwayXiGEquivCubicExt_deckAut' (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ}
    (G : Poly4 K) (hG : G ∈ P3Grad K e) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    awayEquivOfEq (𝒜 := cyclicGrading K H) (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * G)).symm
      (tkAwayXiGEquivCubicExt K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x)) =
    projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
      (omegaGraded_zeroEquiv K H ζ hζ)
      (ofBaseGraded K H (MvPolynomial.X i * G))
      (tkAwayXiGEquivCubicExt K H hH i G hG x) :=
  tkAwayXiGEquivCubicExt_deckAut K H hH i G hG ζ hζ x

private lemma openTH_V_le_preimage_omega (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (i : Fin 4) :
    openTH_V hH i ≤ omegaTK K H hH ζ hζ ⁻¹ᵁ openTH_V hH i := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  change Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H)) ≤
    omegaTK K H hH ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))
  rw [omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

lemma openTH_omega_comm_eVi (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (i : Fin 4) :
    (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)).comp (omegaOpenTHAlg hS ζ hζ) =
      (openTH_eVi hS.isHomog i).toAlgHom.comp ((CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eVi hS.isHomog i).symm.toAlgHom.comp (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)))) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hS.isHomog
  apply AlgHom.ext; intro s
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * H)
  have hdeg := (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H) hdeg
    ((omegaGraded K H ζ hζ).map_mem hdeg) (by omega) hfix.symm
    (tkAwayXiGEquivCubicExt K H hS.isHomog i H hH6
      (CubicExt.deckAut ζ (zeta_cube hζ) ((openTH_eVi hS.isHomog i).symm (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s))))
  rw [tkAwayXiGEquivCubicExt_deckAut'] at hcast
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    (omegaGraded_zeroEquiv K H ζ hζ)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge
    (tkAwayXiGEquivCubicExt K H hS.isHomog i H hH6 ((openTH_eVi hS.isHomog i).symm (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s)))
  let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))) :=
    openTH_eVi hS.isHomog i ((openTH_eVi hS.isHomog i).symm (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s))
  let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))) :=
    openTH_eVi hS.isHomog i (CubicExt.deckAut ζ (zeta_cube hζ) ((openTH_eVi hS.isHomog i).symm (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s)))
  have hle_ω : Proj.basicOpen (cyclicGrading K H) (omegaGraded K H ζ hζ (ofBaseGraded K H (MvPolynomial.X i * H))) ≤
      omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H)) :=
    (Proj.map_preimage_basicOpen _ _ _).ge
  have h2 : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω y1 =
      secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y2 :=
    hmap.trans hcast
  have h3 := congrArg (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm))) h2
  have hres_id : (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm))).comp
      (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
      AlgHom.id K _ := by rw [secRes_comp, secRes_id]
  have hle_V := openTH_V_le_preimage_omega hS.isHomog ζ hζ i
  have hcomp_L : (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm))).comp
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω) =
      secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_V :=
    secRes_comp_secPullback _ _ _
  have hstep : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_V
        (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) s) = y2 := by
    have := ((congrArg (fun φ => φ y1) hcomp_L).symm.trans h3).trans (congrArg (fun φ => φ y2) hres_id)
    exact (congrArg (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) _) ((openTH_eVi hS.isHomog i).apply_symm_apply _)).symm.trans this
  have hcomm_res : (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)).comp (omegaOpenTHAlg hS ζ hζ) =
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_V).comp
      (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)) := by
    dsimp only [omegaOpenTHAlg]
    rw [secRes_comp_secPullback, secPullback_comp_secRes]
  exact (congrArg (fun φ => φ s) hcomm_res).trans hstep

lemma openTH_hdiag_apply (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i : Fin 4)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    let ω' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω.1
    deRhamMap (openTH_iotaCub hS.isHomog i) p
      (deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
        (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω')) =
    deRhamMap (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)) p
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω).1.1).1 := by
  intro ω'
  have hα : deRhamMap (openTHToCubicLoc hS.isHomog) p ω' =
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω).1.1).1 :=
    (congrArg Subtype.val ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ω))).symm
  exact (deRhamMap_three_square (openTH_iotaCub hS.isHomog i) (openTH_eVi hS.isHomog i).symm.toAlgHom
    (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))
    (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H))
    (openTHToCubicLoc hS.isHomog) (openTH_hdiag hS.isHomog i) p ω').trans
      (congrArg (deRhamMap (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)) p) hα)

lemma openTH_omega_comm_eVi_symm (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (i : Fin 4) :
    ((openTH_eVi hS.isHomog i).symm.toAlgHom.comp
        (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))).comp (omegaOpenTHAlg hS ζ hζ) =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eVi hS.isHomog i).symm.toAlgHom.comp (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))) := by
  apply AlgHom.ext; intro s
  change (openTH_eVi hS.isHomog i).symm
      (((secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)).comp (omegaOpenTHAlg hS ζ hζ)) s) = _
  rw [openTH_omega_comm_eVi hS ζ hζ i]
  exact (openTH_eVi hS.isHomog i).symm_apply_apply _

private lemma openTH_res_eq_of_euler_eq (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i : Fin 4)
    (ω₁ ω₂ : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p))
    (hω : openZetaToEulerFun hS ζ hζ p ω₁ = openZetaToEulerFun hS ζ hζ p ω₂) :
    let ω1' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω₁.1
    let ω2' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω₂.1
    deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω1' =
      deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω2' := by
  intro ω1' ω2'
  apply deRhamMap_algEquiv_injective (openTH_eVi hS.isHomog i).symm p
  have heig_i : ∀ ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p),
      let ω' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω.1
      deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
        (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω') ∈
        eigenSubmodule (deRhamComplex K (CubicExt (hInAway K H hS.isHomog i H (mem_P3Grad_of_isHomog K hS.isHomog))))
          (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) := fun ω =>
    deRhamMap_comp2_mem_eigenSubmodule (openTH_eVi hS.isHomog i).symm.toAlgHom
      (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))
      (omegaOpenTHAlg hS ζ hζ) (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
      (openTH_omega_comm_eVi_symm hS ζ hζ i) ζ p ω.1 ω.2
  obtain ⟨y₁, hy₁⟩ := (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p).surjective ⟨_, heig_i ω₁⟩
  obtain ⟨y₂, hy₂⟩ := (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p).surjective ⟨_, heig_i ω₂⟩
  have hy1' : deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
      (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω1') =
      (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y₁).1 := (congrArg Subtype.val hy₁).symm
  have hy2' : deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
      (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω2') =
      (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y₂).1 := (congrArg Subtype.val hy₂).symm
  have hdiag_eq : deRhamMap (openTH_iotaCub hS.isHomog i) p
        (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaCub hS.isHomog i) p
        (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y₂).1 := by
    have hval : (openZetaToEulerFun hS ζ hζ p ω₁).1.1 = (openZetaToEulerFun hS ζ hζ p ω₂).1.1 :=
      congrArg (fun x => x.1.1) hω
    have hmid := congrArg
      (fun a => deRhamMap (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)) p
        (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p a).1) hval
    have hd1 := (openTH_hdiag_apply hS ζ hζ p i ω₁).trans
      (hmid.trans (openTH_hdiag_apply hS ζ hζ p i ω₂).symm)
    exact (congrArg (deRhamMap (openTH_iotaCub hS.isHomog i) p) hy1').symm.trans
      (hd1.trans (congrArg (deRhamMap (openTH_iotaCub hS.isHomog i) p) hy2'))
  have hy12 : y₁ = y₂ := openTH_iotaCub_inj hS.isHomog ζ hζ p i y₁ y₂ hdiag_eq
  exact hy1'.trans ((congrArg (fun y => (etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p y).1) hy12).trans hy2'.symm)

lemma openZetaToEulerFun_injective (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    Function.Injective (openZetaToEulerFun hS ζ hζ p) := by
  intro ω₁ ω₂ hω
  let ω1' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω₁.1
  let ω2' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω₂.1
  apply Subtype.ext
  change ω1' = ω2'
  apply (cechAugExact_of_affine (sT K H hS.isHomog) (openTH_W_aff hS.isHomog)
    (openTH_V hS.isHomog) (openTH_V_aff hS.isHomog) (openTH_V_cov hS.isHomog) p).inj
  funext α0
  let i := α0 0
  have hα_eq : opensInter (openTH_V hS.isHomog) α0 = openTH_V hS.isHomog i := by
    apply le_antisymm (opensInter_le (openTH_V hS.isHomog) α0 0)
    exact le_iInf fun k => by rw [Fin.eq_zero k]
  have hres_eq := openTH_res_eq_of_euler_eq hS ζ hζ p i ω₁ ω₂ hω
  change deRhamSecRes (sT K H hS.isHomog) _ p ω1' = deRhamSecRes (sT K H hS.isHomog) _ p ω2'
  have hfac : ∀ η : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p,
      deRhamSecRes (sT K H hS.isHomog) (opensInter_le_of_le (fun j => by rw [← openTH_V_cov hS.isHomog]; exact le_iSup _ j) α0) p η =
      deRhamSecRes (sT K H hS.isHomog) (le_of_eq hα_eq) p (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p η) :=
    fun η => (deRhamSecRes_comp_apply (sT K H hS.isHomog) _ _ p η).symm
  rw [hfac ω1', hfac ω2', hres_eq]

end OpenInjProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsOpenInjProp.{u} where
  openTH_iotaCub_u_mul_xi_sq := fun {_K} _ _ => FptGriffithsSurj.openTH_iotaCub_u_mul_xi_sq.{u}
  openTH_rho_scale := @FptGriffithsSurj.openTH_rho_scale.{u}
  openTH_omega_comm_eVi := @FptGriffithsSurj.openTH_omega_comm_eVi.{u}
  openTH_hdiag_apply := @FptGriffithsSurj.openTH_hdiag_apply.{u}
  openZetaToEulerFun_injective := @FptGriffithsSurj.openZetaToEulerFun_injective.{u}
