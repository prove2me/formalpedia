-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:08:27.438193+00:00
-- url     : https://prove2.me/submissions/f62a0aba-6d43-44f7-8c56-61de8509b674

import Definitions.hex_41.hex_2d.Def_HodgeComputerFPT_GriffithsSurj_Poly
import Theorems.hex_09.hex_1d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_poly_a

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials

namespace FptGriffithsSurj

universe u

section PolyBProofs

variable {K : Type u} [Field K] [CharZero K]

private lemma eulerCoordS_D_homog {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous n) :
    eulerCoordS (K := K) (KaehlerDifferential.D K (Poly4 K) P) = (n : K) • P :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.eulerCoordS_D_homog hP

private lemma pderiv_isHomogeneous_poly {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous (n + 1)) (i : Fin 4) :
    (MvPolynomial.pderiv i P).IsHomogeneous n :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.pderiv_isHomogeneous_poly hP i

private lemma pderiv_mem_homogSubZ {m : ℤ} {P : Poly4 K} (hP : P ∈ homogSubZ K m) (i : Fin 4) :
    MvPolynomial.pderiv i P ∈ homogSubZ K (m - 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.pderiv_mem_homogSubZ hP i

private lemma deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) : deRhamTotalDiff K (Poly4 K) z = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg hz

private lemma projKer_mem_constDeRhamAlg (i : Fin 4) {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z ∈ constDeRhamAlg K :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.projKer_mem_constDeRhamAlg i hz

private lemma interiorContraction_mem_constDeRhamAlg (i : Fin 4) {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    interiorContraction ((polyBasis (K := K)).coord i) z ∈ constDeRhamAlg K :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.interiorContraction_mem_constDeRhamAlg i hz

private lemma deRhamAugS_mem_homogSubZ_zero {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) : deRhamAugS (K := K) z ∈ homogSubZ K 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.deRhamAugS_mem_homogSubZ_zero hz

private lemma koszulToExt_mem_exteriorPower (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    koszulToExt (K := K) f l q x ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.koszulToExt_mem_exteriorPower f l q x

private lemma extToKoszul_koszulToExt (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    extToKoszul (K := K) f l q (koszulToExt (K := K) f l q x) = x :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.extToKoszul_koszulToExt f l hl q x

private lemma koszulToExt_extToKoszul (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    {ω : DeRhamAlg K (Poly4 K)} (hω : ω ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)))
    (hsub : projSubset (polyBasis (K := K)) l.toFinset ω = ω) :
    koszulToExt (K := K) f l q (extToKoszul (K := K) f l q ω) = ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.koszulToExt_extToKoszul f l hl q hω hsub

private lemma wedge_mul_koszulToExt (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    (∑ j ∈ l.toFinset, f j • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j)) *
      koszulToExt (K := K) f l q x =
    koszulToExt (K := K) f l (q + 1) (koszulD (l.map f) (Poly4 K) q x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.wedge_mul_koszulToExt f l hl q x

private def polyDeRhamEquivKoszul (f : Fin 4 → Poly4 K) (q : ℕ) :
    deRhamModule K (Poly4 K) q ≃ₗ[Poly4 K] KoszulObj (allIdx4.map f) (Poly4 K) q where
  toFun ω := extToKoszul f allIdx4 q ω.1
  invFun x := ⟨koszulToExt f allIdx4 q x, koszulToExt_mem_exteriorPower f allIdx4 q x⟩
  left_inv ω := Subtype.ext (koszulToExt_extToKoszul f allIdx4 allIdx4_nodup q ω.2
    (by rw [allIdx4_toFinset]; exact projSubset_univ (polyBasis (K := K)) ω.1))
  right_inv x := extToKoszul_koszulToExt f allIdx4 allIdx4_nodup q x
  map_add' x y := map_add (extToKoszul f allIdx4 q) x.1 y.1
  map_smul' s x := map_smul (extToKoszul f allIdx4 q) s x.1

private lemma dH_wedge_eq_koszulD (H : Poly4 K) (q : ℕ) (ω : deRhamModule K (Poly4 K) q) :
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 =
      koszulToExt (fun i => MvPolynomial.pderiv i H) allIdx4 (q + 1)
        (koszulD (allIdx4.map (fun i => MvPolynomial.pderiv i H)) (Poly4 K) q
          (polyDeRhamEquivKoszul (fun i => MvPolynomial.pderiv i H) q ω)) := by
  rw [HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.ι_D_eq_sum_pderiv,
      ← wedge_mul_koszulToExt (fun i => MvPolynomial.pderiv i H) allIdx4 allIdx4_nodup q,
      show koszulToExt (fun i => MvPolynomial.pderiv i H) allIdx4 q
          (polyDeRhamEquivKoszul (fun i => MvPolynomial.pderiv i H) q ω) = ω.1 from
        congrArg Subtype.val ((polyDeRhamEquivKoszul (fun i => MvPolynomial.pderiv i H) q).left_inv ω)]

omit [CharZero K] in
/-- Helper: `koszulGradeSub` with uniform degree `d` equals `koszulAllInHomog` shifted by
`-d * (ds.length - q)`. -/
lemma mem_koszulGradeSub_uniform (ds : List (Poly4 K × ℕ)) (d : ℕ)
    (hd : ∀ p ∈ ds, p.2 = d) (m : ℤ) (q : ℕ)
    (x : KoszulObj (ds.map Prod.fst) (Poly4 K) q) :
    x ∈ koszulGradeSub (L := K) ds m q ↔
      koszulAllInHomog (K := K) (m - (d : ℤ) * ((ds.length : ℤ) - q)) (ds.map Prod.fst) q x := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero =>
      change x ∈ homogSubZ K m ↔ x ∈ homogSubZ K (m - (d : ℤ) * ((0 : ℤ) - 0))
      simp
    | succ n =>
      exact ⟨fun _ => trivial, fun _ => trivial⟩
  | cons gd tl ih =>
    rcases gd with ⟨g, d'⟩
    have hd' : d' = d := hd (g, d') (by simp)
    have htl : ∀ p ∈ tl, p.2 = d := fun p hp => hd p (by simp [hp])
    subst hd'
    cases q with
    | zero =>
      let x0 : KoszulObj (tl.map Prod.fst) (Poly4 K) 0 := x
      change x0 ∈ koszulGradeSub (L := K) tl (m - d') 0 ↔
        koszulAllInHomog (m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (0 : ℕ))) (tl.map Prod.fst) 0 x0
      rw [ih htl (m - d') 0 x0]
      have heq : (m - (d' : ℤ)) - (d' : ℤ) * ((tl.length : ℤ) - (0 : ℕ)) =
          m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (0 : ℕ)) := by
        push_cast; ring
      rw [heq]
    | succ q' =>
      change (x.1 ∈ koszulGradeSub (L := K) tl (m - d') (q' + 1) ∧
              x.2 ∈ koszulGradeSub (L := K) tl m q') ↔
        (koszulAllInHomog (m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (q' + 1 : ℕ)))
            (tl.map Prod.fst) (q' + 1) x.1 ∧
         koszulAllInHomog (m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (q' + 1 : ℕ)))
            (tl.map Prod.fst) q' x.2)
      rw [ih htl (m - d') (q' + 1) x.1, ih htl m q' x.2]
      have h1 : (m - (d' : ℤ)) - (d' : ℤ) * ((tl.length : ℤ) - (q' + 1 : ℕ)) =
          m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (q' + 1 : ℕ)) := by
        push_cast; ring
      have h2 : m - (d' : ℤ) * ((tl.length : ℤ) - (q' : ℕ)) =
          m - (d' : ℤ) * (((tl.length + 1 : ℕ) : ℤ) - (q' + 1 : ℕ)) := by
        push_cast; ring
      rw [h1, h2]

/-- On the concrete 4-element list `allIdx4`, `koszulAllInHomog` of `extToKoszul f allIdx4 q ω`
is independent of `f`! -/
lemma mem_polyFormWeight_iff_any (f : Fin 4 → Poly4 K) (w : ℤ) (q : ℕ)
    (ω : deRhamModule K (Poly4 K) q) :
    ω ∈ polyFormWeight K w q ↔
      koszulAllInHomog (K := K) (w - q) (allIdx4.map f) q (extToKoszul (K := K) f allIdx4 q ω.1) := by
  have hall : ∀ (l : List (Fin 4)) (r : ℕ) (z : DeRhamAlg K (Poly4 K)),
      koszulAllInHomog (K := K) (w - q) (l.map (fun _ => (0 : Poly4 K))) r
        (extToKoszul (K := K) (fun _ => 0) l r z) ↔
      koszulAllInHomog (K := K) (w - q) (l.map f) r (extToKoszul (K := K) f l r z) := by
    intro l
    induction l with
    | nil =>
      intro r z; cases r <;> rfl
    | cons i tl ih =>
      intro r z
      cases r with
      | zero => exact ih 0 _
      | succ r' =>
        change (koszulAllInHomog (w - q) (tl.map fun _ => 0) (r' + 1)
                  (extToKoszul (fun _ => 0) tl (r' + 1) (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z)) ∧
                koszulAllInHomog (w - q) (tl.map fun _ => 0) r'
                  (extToKoszul (fun _ => 0) tl r' (interiorContraction ((polyBasis (K := K)).coord i) z))) ↔
          (koszulAllInHomog (w - q) (tl.map f) (r' + 1)
              (extToKoszul f tl (r' + 1) (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z)) ∧
           koszulAllInHomog (w - q) (tl.map f) r'
              (extToKoszul f tl r' (interiorContraction ((polyBasis (K := K)).coord i) z)))
        rw [ih (r' + 1), ih r']
  exact hall allIdx4 q ω.1

/-- **Vanishing Below Exterior Degree:** if `w < q`, then `polyFormWeight K w q = ⊥`! -/
lemma polyFormWeight_eq_bot_of_lt {w : ℤ} {q : ℕ} (hw : w < q) :
    polyFormWeight K w q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ω hω
  apply (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).injective
  rw [map_zero]
  have hmem : ∀ (fs : List (Poly4 K)) (m : ℤ) (r : ℕ)
      (x : KoszulObj fs (Poly4 K) r),
      m < 0 → koszulAllInHomog (K := K) m fs r x → x = 0 := by
    intro fs; induction fs with
    | nil =>
      intro m r x hm hx
      cases r with
      | zero =>
        change x ∈ homogSubZ K m at hx
        unfold homogSubZ at hx
        simp only [not_le.mpr hm, ↓reduceIte] at hx
        exact hx
      | succ _ => exact Subsingleton.elim (α := PUnit) _ _
    | cons g tl ih =>
      intro m r x hm hx
      cases r with
      | zero => exact ih m 0 x hm hx
      | succ r' =>
        exact Prod.ext (ih m (r' + 1) x.1 hm hx.1) (ih m r' x.2 hm hx.2)
  exact hmem (allIdx4.map (fun _ => (0 : Poly4 K))) (w - q) q
    (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q ω) (by omega) hω

/-- **Homogeneous Koszul Exactness on Polynomial Forms (`dH ∧ -`):**
For any smooth degree-6 `H` (`X_j^D ∈ (∂_0 H, ∂_1 H, ∂_2 H, ∂_3 H)`):
1. `q = 0`: `ι(D H) * ω = 0 → ω = 0`.
2. `q ∈ {1, 2, 3}`: every `ω ∈ polyFormWeight K w q` with `ι(D H) * ω = 0` is `ι(D H) * η` for some
   `η ∈ polyFormWeight K (w - 6) (q - 1)`! -/
theorem dH_wedge_exact_homog (H : Poly4 K) (hH : H.IsHomogeneous 6)
    (D : ℕ) (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) :
    (∀ ω : deRhamModule K (Poly4 K) 0,
      ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 = 0 → ω = 0) ∧
    (∀ (q : ℕ) (_hq : q < 3) (w : ℤ) (ω : deRhamModule K (Poly4 K) (q + 1)),
      ω ∈ polyFormWeight K w (q + 1) →
      ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 = 0 →
      ∃ η : deRhamModule K (Poly4 K) q,
        η ∈ polyFormWeight K (w - 6) q ∧
        ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * η.1 = ω.1) := by
  let f : Fin 4 → Poly4 K := fun i => MvPolynomial.pderiv i H
  let ds : List (Poly4 K × ℕ) := allIdx4.map fun i => (f i, 5)
  have hds : ∀ gd ∈ ds, gd.1.IsHomogeneous gd.2 := by
    intro gd hgd
    simp only [ds, List.mem_map] at hgd
    obtain ⟨i, _, rfl⟩ := hgd
    exact pderiv_isHomogeneous_poly hH i
  have hds5 : ∀ gd ∈ ds, gd.2 = 5 := by
    intro gd hgd; simp only [ds, List.mem_map] at hgd; obtain ⟨_, _, rfl⟩ := hgd; rfl
  obtain ⟨hex0, hex1, hex2, hex3⟩ := koszul_exact_of_powers_mem f D hpow
  constructor
  · intro ω h0
    have hkd : koszulD (allIdx4.map f) (Poly4 K) 0 (polyDeRhamEquivKoszul f 0 ω) = 0 := by
      have h1 := dH_wedge_eq_koszulD H 0 ω
      rw [h0] at h1
      have h2 := congrArg (extToKoszul f allIdx4 1) h1.symm
      rw [map_zero, extToKoszul_koszulToExt f allIdx4 allIdx4_nodup 1] at h2
      exact h2
    have h0' : polyDeRhamEquivKoszul f 0 ω = 0 := hex0 _ hkd
    exact (polyDeRhamEquivKoszul f 0).injective (h0'.trans (map_zero _).symm)
  · intro q hq w ω hω_wt h0
    have hkd : koszulD (allIdx4.map f) (Poly4 K) (q + 1) (polyDeRhamEquivKoszul f (q + 1) ω) = 0 := by
      have h1 := dH_wedge_eq_koszulD H (q + 1) ω
      rw [h0] at h1
      have h2 := congrArg (extToKoszul f allIdx4 (q + 2)) h1.symm
      rw [map_zero, extToKoszul_koszulToExt f allIdx4 allIdx4_nodup (q + 2)] at h2
      exact h2
    have hex : ∃ y : KoszulObj (allIdx4.map f) (Poly4 K) q,
        koszulD (allIdx4.map f) (Poly4 K) q y = polyDeRhamEquivKoszul f (q + 1) ω := by
      interval_cases q
      · exact hex1 _ hkd
      · exact hex2 _ hkd
      · exact hex3 _ hkd
    obtain ⟨y, hy⟩ := hex
    let m : ℤ := (w - ((q + 1 : ℕ) : ℤ)) + 5 * ((4 : ℤ) - ((q + 1 : ℕ) : ℤ))
    have hω_mem : polyDeRhamEquivKoszul f (q + 1) ω ∈ koszulGradeSub (L := K) ds m (q + 1) := by
      have h1 := (mem_polyFormWeight_iff_any f w (q + 1) ω).mp hω_wt
      have h2 := (mem_koszulGradeSub_uniform ds 5 hds5 m (q + 1)
        (polyDeRhamEquivKoszul f (q + 1) ω)).mpr
      have hm_eq : m - ((5 : ℕ) : ℤ) * ((ds.length : ℤ) - ((q + 1 : ℕ) : ℤ)) = w - ((q + 1 : ℕ) : ℤ) := by
        have hlen : ds.length = 4 := rfl
        rw [hlen]; dsimp only [m]; push_cast; ring
      rw [hm_eq] at h2
      exact h2 h1
    let y' : KoszulObj (allIdx4.map f) (Poly4 K) q := koszulGradeProj (L := K) ds m q y
    have hy'_mem : y' ∈ koszulGradeSub (L := K) ds m q := koszulGradeProj_mem ds m q y
    have hy'_d : koszulD (allIdx4.map f) (Poly4 K) q y' = polyDeRhamEquivKoszul f (q + 1) ω := by
      change koszulD (ds.map Prod.fst) (Poly4 K) q (koszulGradeProj ds m q y) = _
      rw [← koszulGradeProj_comm ds hds m q y]
      change koszulGradeProj ds m (q + 1) (koszulD (allIdx4.map f) (Poly4 K) q y) = _
      rw [hy, koszulGradeProj_of_mem ds m (q + 1) hω_mem]
    let η : deRhamModule K (Poly4 K) q := (polyDeRhamEquivKoszul f q).symm y'
    refine ⟨η, ?_, ?_⟩
    · rw [mem_polyFormWeight_iff_any f (w - 6) q η]
      have hηy : extToKoszul f allIdx4 q η.1 = y' :=
        (polyDeRhamEquivKoszul f q).apply_symm_apply y'
      rw [hηy]
      have h2 := (mem_koszulGradeSub_uniform ds 5 hds5 m q y').mp hy'_mem
      have hm_eq : m - ((5 : ℕ) : ℤ) * ((ds.length : ℤ) - (q : ℤ)) = (w - 6) - (q : ℤ) := by
        have hlen : ds.length = 4 := rfl
        rw [hlen]; dsimp only [m]; push_cast; ring
      rwa [hm_eq] at h2
    · rw [dH_wedge_eq_koszulD H q η]
      have hηy : polyDeRhamEquivKoszul f q η = y' :=
        (polyDeRhamEquivKoszul f q).apply_symm_apply y'
      rw [hηy, hy'_d]
      exact congrArg Subtype.val ((polyDeRhamEquivKoszul f (q + 1)).left_inv ω)

/-! ### Weight-Preservation of `d`, `ι_E`, `H • ·`, `dH ∧ ·`, and `L_E = w • id` -/

lemma extToKoszul_const_mem_zero (l : List (Fin 4)) (q : ℕ) {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    koszulAllInHomog (K := K) 0 (l.map (fun _ => (0 : Poly4 K))) q
      (extToKoszul (K := K) (fun _ => 0) l q z) := by
  induction l generalizing q z with
  | nil =>
    cases q with
    | zero => exact deRhamAugS_mem_homogSubZ_zero hz
    | succ _ => trivial
  | cons i tl ih =>
    cases q with
    | zero => exact ih 0 (projKer_mem_constDeRhamAlg i hz)
    | succ q' =>
      exact ⟨ih (q' + 1) (projKer_mem_constDeRhamAlg i hz),
             ih q' (interiorContraction_mem_constDeRhamAlg i hz)⟩

/-- Any `p • z` with `p ∈ homogSubZ K (w - q)` and `z ∈ constDeRhamAlg K ∩ ⋀^q` lies in `polyFormWeight K w q`! -/
lemma smul_const_mem_polyFormWeight {w : ℤ} {q : ℕ} {p : Poly4 K}
    (hp : p ∈ homogSubZ K (w - q)) {z : DeRhamAlg K (Poly4 K)}
    (hz_const : z ∈ constDeRhamAlg K)
    (hz_deg : z ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K))) :
    (⟨p • z, Submodule.smul_mem _ p hz_deg⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q := by
  change koszulAllInHomog (w - q) (allIdx4.map fun _ => 0) q (extToKoszul (fun _ => 0) allIdx4 q (p • z))
  rw [map_smul]
  simpa [add_zero] using koszulAllInHomog_smul_poly hp (allIdx4.map fun _ => 0) q
    (extToKoszul_const_mem_zero allIdx4 q hz_const)

/-- Induction principle for elements of `polyFormWeight K w q`: they are finite sums of
`p • z` with `p ∈ homogSubZ K (w - q)` and `z ∈ constDeRhamAlg K ∩ ⋀^q`! -/
lemma polyFormWeight_induction (w : ℤ) (q : ℕ)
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

lemma deRhamDiff_mem_polyFormWeight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q}
    (hω : ω ∈ polyFormWeight K w q) :
    deRhamDiff K (Poly4 K) q ω ∈ polyFormWeight K w (q + 1) := by
  suffices h : ∃ hmem : deRhamTotalDiff K (Poly4 K) ω.1 ∈ ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
      (⟨deRhamTotalDiff K (Poly4 K) ω.1, hmem⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K w (q + 1) by
    exact h.2
  refine polyFormWeight_induction w q
    (fun x => ∃ hmem : deRhamTotalDiff K (Poly4 K) x ∈ ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
      (⟨deRhamTotalDiff K (Poly4 K) x, hmem⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K w (q + 1))
    ⟨by rw [map_zero]; exact Submodule.zero_mem _, by
      have hz0 : (⟨deRhamTotalDiff K (Poly4 K) 0, by rw [map_zero]; exact Submodule.zero_mem _⟩ :
          deRhamModule K (Poly4 K) (q + 1)) = 0 := Subtype.ext (map_zero _)
      rw [hz0]; exact Submodule.zero_mem _⟩
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
      have hxy1 : deRhamTotalDiff K (Poly4 K) (x + y) ∈ ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
        rw [map_add]; exact Submodule.add_mem _ hx1 hy1
      refine ⟨hxy1, ?_⟩
      have hadd : (⟨deRhamTotalDiff K (Poly4 K) (x + y), hxy1⟩ : deRhamModule K (Poly4 K) (q + 1)) =
          ⟨deRhamTotalDiff K (Poly4 K) x, hx1⟩ + ⟨deRhamTotalDiff K (Poly4 K) y, hy1⟩ :=
        Subtype.ext (map_add _ x y)
      rw [hadd]; exact Submodule.add_mem _ hx2 hy2)
    (fun p z hp hz_c hz_d => by
      have hdz : deRhamTotalDiff K (Poly4 K) (p • z) =
          ∑ i : Fin 4, MvPolynomial.pderiv i p • (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z) := by
        rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg hz_c,
            mul_zero, add_zero, deRhamTotalDiff_algebraMap, poly_D_eq_sum_pderiv, map_sum,
            Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_mul_assoc]
      have hterm : ∀ i : Fin 4,
          ∃ hmi : MvPolynomial.pderiv i p • (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z) ∈
              ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
          (⟨_, hmi⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K w (q + 1) := fun i => by
        have hiz_c : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z ∈ constDeRhamAlg K :=
          mul_mem (ι_polyBasis_mem_constDeRhamAlg i) hz_c
        have hiz_d : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z ∈
            ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
          have hm := (deRhamWedge K (Poly4 K) 1 q
            ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i), by simp⟩
            ⟨z, hz_d⟩).2
          rw [deRhamWedge_coe, Nat.add_comm 1 q] at hm; exact hm
        refine ⟨Submodule.smul_mem _ _ hiz_d, ?_⟩
        have hpi : MvPolynomial.pderiv i p ∈ homogSubZ K (w - ((q + 1 : ℕ) : ℤ)) := by
          have h1 := pderiv_mem_homogSubZ hp i
          rwa [show (w - (q : ℤ)) - 1 = w - ((q + 1 : ℕ) : ℤ) by push_cast; ring] at h1
        exact smul_const_mem_polyFormWeight hpi hiz_c hiz_d
      have hdz_mem : deRhamTotalDiff K (Poly4 K) (p • z) ∈ ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
        rw [hdz]; exact Submodule.sum_mem _ fun i _ => (hterm i).1
      refine ⟨hdz_mem, ?_⟩
      have hsum : (⟨deRhamTotalDiff K (Poly4 K) (p • z), hdz_mem⟩ : deRhamModule K (Poly4 K) (q + 1)) =
          ∑ i : Fin 4, ⟨_, (hterm i).1⟩ := by
        apply Subtype.ext; simp only [Submodule.coe_sum]; exact hdz
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => (hterm i).2) hω

lemma homog_smul_mem_polyFormWeight {d : ℕ} {g : Poly4 K} (hg : g.IsHomogeneous d)
    {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q} (hω : ω ∈ polyFormWeight K w q) :
    g • ω ∈ polyFormWeight K (w + d) q := by
  change koszulAllInHomog ((w + d) - q) (allIdx4.map fun _ => 0) q
    (extToKoszul (fun _ => 0) allIdx4 q (g • ω.1))
  rw [map_smul]
  have hgd : g ∈ homogSubZ K (d : ℤ) := by
    unfold homogSubZ; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]; exact hg
  have h1 := koszulAllInHomog_smul_poly hgd (allIdx4.map fun _ => 0) q hω
  rwa [show (d : ℤ) + (w - q) = (w + d) - q by ring] at h1

lemma dH_wedge_mem_polyFormWeight {d : ℕ} {g : Poly4 K} (hg : g.IsHomogeneous (d + 1))
    {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q} (hω : ω ∈ polyFormWeight K w q) :
    (⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * ω.1, by
      have hm := (deRhamWedge K (Poly4 K) 1 q
        ⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g), by simp⟩
        ω).2
      rw [deRhamWedge_coe, Nat.add_comm 1 q] at hm; exact hm⟩ :
      deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K (w + (d + 1)) (q + 1) := by
  suffices h : ∃ hmem : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * ω.1 ∈
      ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
      (⟨_, hmem⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K (w + (d + 1)) (q + 1) by
    exact h.2
  refine polyFormWeight_induction w q
    (fun x => ∃ hmem : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * x ∈
      ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
      (⟨_, hmem⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K (w + (d + 1)) (q + 1))
    ⟨by rw [mul_zero]; exact Submodule.zero_mem _, by
      have hz0 : (⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * 0,
          by rw [mul_zero]; exact Submodule.zero_mem _⟩ : deRhamModule K (Poly4 K) (q + 1)) = 0 :=
        Subtype.ext (mul_zero _)
      rw [hz0]; exact Submodule.zero_mem _⟩
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
      have hxy1 : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * (x + y) ∈
          ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
        rw [mul_add]; exact Submodule.add_mem _ hx1 hy1
      refine ⟨hxy1, ?_⟩
      have hadd : (⟨_, hxy1⟩ : deRhamModule K (Poly4 K) (q + 1)) = ⟨_, hx1⟩ + ⟨_, hy1⟩ :=
        Subtype.ext (mul_add _ x y)
      rw [hadd]; exact Submodule.add_mem _ hx2 hy2)
    (fun p z hp hz_c hz_d => by
      have hmul_eq : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * (p • z) =
          ∑ i : Fin 4, (MvPolynomial.pderiv i g * p) • (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z) := by
        rw [poly_D_eq_sum_pderiv, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      have hterm : ∀ i : Fin 4,
          ∃ hmi : (MvPolynomial.pderiv i g * p) • (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z) ∈
              ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)),
          (⟨_, hmi⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈ polyFormWeight K (w + (d + 1)) (q + 1) := fun i => by
        have hiz_c : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z ∈ constDeRhamAlg K :=
          mul_mem (ι_polyBasis_mem_constDeRhamAlg i) hz_c
        have hiz_d : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * z ∈
            ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
          have hm := (deRhamWedge K (Poly4 K) 1 q
            ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i), by simp⟩
            ⟨z, hz_d⟩).2
          rw [deRhamWedge_coe, Nat.add_comm 1 q] at hm; exact hm
        have hdg : MvPolynomial.pderiv i g ∈ homogSubZ K (d : ℤ) := by
          unfold homogSubZ; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
          exact pderiv_isHomogeneous_poly hg i
        have hprod : MvPolynomial.pderiv i g * p ∈ homogSubZ K ((w + (d + 1)) - ((q + 1 : ℕ) : ℤ)) := by
          have h1 := mul_mem_homogSubZ hdg hp
          rwa [show (d : ℤ) + (w - (q : ℤ)) = (w + (d + 1)) - ((q + 1 : ℕ) : ℤ) by push_cast; ring] at h1
        exact ⟨Submodule.smul_mem _ _ hiz_d, smul_const_mem_polyFormWeight hprod hiz_c hiz_d⟩
      have hmul_mem : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * (p • z) ∈
          ⋀[Poly4 K]^(q + 1) (KaehlerDifferential K (Poly4 K)) := by
        rw [hmul_eq]; exact Submodule.sum_mem _ fun i _ => (hterm i).1
      refine ⟨hmul_mem, ?_⟩
      have hsum : (⟨_, hmul_mem⟩ : deRhamModule K (Poly4 K) (q + 1)) = ∑ i : Fin 4, ⟨_, (hterm i).1⟩ := by
        apply Subtype.ext; simp only [Submodule.coe_sum]; exact hmul_eq
      rw [hsum]; exact Submodule.sum_mem _ fun i _ => (hterm i).2) hω

lemma eulerContrS_mem_polyFormWeight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) (q + 1)}
    (hω : ω ∈ polyFormWeight K w (q + 1)) :
    (⟨eulerContrS ω.1, interiorContraction_mem_exteriorPower (eulerCoordS (K := K)) ω.2⟩ :
      deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q := by
  -- Express `eulerContrS` as `∑ i : Fin 4, X i • interiorContraction (polyBasis.coord i)`!
  have heuler_decomp : ∀ x : DeRhamAlg K (Poly4 K),
      eulerContrS (K := K) x = ∑ i : Fin 4, (MvPolynomial.X i : Poly4 K) • interiorContraction ((polyBasis (K := K)).coord i) x := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      simp only [eulerContrS, interiorContraction_algebraMap, smul_zero, Finset.sum_const_zero]
    | ι v =>
      rw [eulerContrS, interiorContraction_ι]
      simp_rw [interiorContraction_ι]
      conv_lhs => rw [← (polyBasis (K := K)).sum_repr v]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, eulerCoordS_polyBasis, smul_eq_mul, mul_comm, map_mul, ← Algebra.smul_def,
          Module.Basis.coord_apply]
    | add u v hu hv =>
      simp only [map_add, smul_add, Finset.sum_add_distrib, hu, hv]
    | mul u v hu hv =>
      simp only [eulerContrS, interiorContraction_mul] at hu hv ⊢
      rw [hu, hv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
  suffices h : ∃ hmem : eulerContrS ω.1 ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
      (⟨_, hmem⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q by
    exact h.2
  refine polyFormWeight_induction w (q + 1)
    (fun x => ∃ hmem : eulerContrS x ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
      (⟨_, hmem⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q)
    ⟨by rw [map_zero]; exact Submodule.zero_mem _, by
      have hz0 : (⟨eulerContrS (0 : DeRhamAlg K (Poly4 K)), by rw [map_zero]; exact Submodule.zero_mem _⟩ :
          deRhamModule K (Poly4 K) q) = 0 := Subtype.ext (map_zero _)
      rw [hz0]; exact Submodule.zero_mem _⟩
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
      have hxy1 : eulerContrS (x + y) ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) := by
        rw [map_add]; exact Submodule.add_mem _ hx1 hy1
      refine ⟨hxy1, ?_⟩
      have hadd : (⟨eulerContrS (x + y), hxy1⟩ : deRhamModule K (Poly4 K) q) = ⟨_, hx1⟩ + ⟨_, hy1⟩ :=
        Subtype.ext (map_add _ x y)
      rw [hadd]; exact Submodule.add_mem _ hx2 hy2)
    (fun p z hp hz_c hz_d => by
      have hterm : ∀ i : Fin 4,
          ∃ hmi : (MvPolynomial.X i * p) • interiorContraction ((polyBasis (K := K)).coord i) z ∈
              ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
          (⟨_, hmi⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q := fun i => by
        have hiz_c := interiorContraction_mem_constDeRhamAlg i hz_c
        have hiz_d := interiorContraction_mem_exteriorPower ((polyBasis (K := K)).coord i) hz_d
        have hXi : (MvPolynomial.X i : Poly4 K) ∈ homogSubZ K 1 := by
          unfold homogSubZ; simp only [zero_le_one, ↓reduceIte, Int.toNat_one]
          exact MvPolynomial.isHomogeneous_X K i
        have hXp : MvPolynomial.X i * p ∈ homogSubZ K (w - q) := by
          have h1 := mul_mem_homogSubZ hXi hp
          rwa [show (1 : ℤ) + (w - ((q + 1 : ℕ) : ℤ)) = w - (q : ℤ) by push_cast; ring] at h1
        exact ⟨Submodule.smul_mem _ _ hiz_d, smul_const_mem_polyFormWeight hXp hiz_c hiz_d⟩
      have heq : eulerContrS (p • z) =
          ∑ i : Fin 4, (MvPolynomial.X i * p) • interiorContraction ((polyBasis (K := K)).coord i) z := by
        rw [heuler_decomp, Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_smul]]
      have heq_mem : eulerContrS (p • z) ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) := by
        rw [heq]; exact Submodule.sum_mem _ fun i _ => (hterm i).1
      refine ⟨heq_mem, ?_⟩
      have hsum : (⟨eulerContrS (p • z), heq_mem⟩ : deRhamModule K (Poly4 K) q) =
          ∑ i : Fin 4, ⟨_, (hterm i).1⟩ := by
        apply Subtype.ext; simp only [Submodule.coe_sum]; exact heq
      rw [hsum]; exact Submodule.sum_mem _ fun i _ => (hterm i).2) hω

lemma eulerLieS_of_mem_polyFormWeight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q}
    (hω : ω ∈ polyFormWeight K w q) :
    eulerLieS (K := K) ω.1 = (w : K) • ω.1 := by
  refine polyFormWeight_induction w q (fun x => eulerLieS (K := K) x = (w : K) • x)
    (by rw [map_zero, smul_zero])
    (fun x y hx hy => by rw [map_add, hx, hy, smul_add])
    (fun p z hp hz_c hz_d => ?_) hω
  by_cases hw : (q : ℤ) ≤ w
  · have hdeg : p.IsHomogeneous (w - q).toNat := by
      unfold homogSubZ at hp
      have h0 : 0 ≤ w - q := by omega
      simp only [h0, ↓reduceIte] at hp; exact hp
    have hLz : eulerLieS (K := K) z = (q : K) • z := by
      -- For `z ∈ constDeRhamAlg K ∩ ⋀^q`, `L_E(z) = q • z` (check via `polyBasis` ιMulti)!
      -- Actually prove `∀ (r : ℕ) (t ∈ constDeRhamAlg K), t ∈ ⋀^r → eulerLieS t = (r : K) • t`:
      have hL_ιMulti : ∀ (r : ℕ) (idx : Fin r → Fin 4),
          eulerLieS (K := K) (ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx)) =
            (r : K) • ExteriorAlgebra.ιMulti (Poly4 K) r (polyBasis (K := K) ∘ idx) := by
        intro r; induction r with
        | zero =>
          intro idx
          have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 (polyBasis (K := K) ∘ idx) =
              algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) 1 := by
            simp [ExteriorAlgebra.ιMulti_apply]
          rw [h1, eulerLieS, lieDeriv_algebraMap, Derivation.map_one_eq_zero, map_zero, map_zero,
              Nat.cast_zero, zero_smul]
        | succ r' ihr =>
          intro idx
          have h1 : ExteriorAlgebra.ιMulti (Poly4 K) (r' + 1) (polyBasis (K := K) ∘ idx) =
              ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0)) *
                ExteriorAlgebra.ιMulti (Poly4 K) r' (polyBasis (K := K) ∘ Fin.tail idx) := by
            simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
          rw [h1, eulerLieS, lieDeriv_mul]
          have h0 : lieDeriv (eulerCoordS (K := K)) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0))) =
              ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) (idx 0)) := by
            rw [polyBasis_apply, lieDeriv_ι_D, ← polyBasis_apply, eulerCoordS_polyBasis, ← polyBasis_apply]
          rw [h0, show lieDeriv (eulerCoordS (K := K)) _ = _ from ihr (Fin.tail idx),
              mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]
      -- Expand `z = koszulToExt (fun _ => 0) allIdx4 q (extToKoszul ... z)` where coeffs are constants!
      have hz0 : koszulAllInHomog (K := K) 0 (allIdx4.map (fun _ => (0 : Poly4 K))) q
          (extToKoszul (fun _ => 0) allIdx4 q z) :=
        extToKoszul_const_mem_zero allIdx4 q hz_c
      have hz_eq : z = koszulToExt (fun _ => 0) allIdx4 q (extToKoszul (fun _ => 0) allIdx4 q z) :=
        (koszulToExt_extToKoszul (fun _ => 0) allIdx4 allIdx4_nodup q hz_d
          (by rw [allIdx4_toFinset]; exact projSubset_univ (polyBasis (K := K)) z)).symm
      -- Any `koszulToExt` of degree-0 coeffs is a sum of `c • ιMulti (polyBasis ∘ idx)`:
      have hrev : ∀ (l : List (Fin 4)) (r : ℕ) (x : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r),
          koszulAllInHomog (K := K) 0 (l.map fun _ => (0 : Poly4 K)) r x →
          ∀ (k : ℕ) (pre : Fin k → Fin 4),
            eulerLieS (K := K) (ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
              koszulToExt (fun _ => 0) l r x) =
            ((k + r : ℕ) : K) • (ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
              koszulToExt (fun _ => 0) l r x) := by
        intro l; induction l with
        | nil =>
          intro r x hx k pre
          cases r with
          | zero =>
            let x0 : Poly4 K := x
            change x0 ∈ homogSubZ K 0 at hx
            have hx0 : x0.IsHomogeneous 0 := by
              unfold homogSubZ at hx; simp only [le_refl, ↓reduceIte, Int.toNat_zero] at hx; exact hx
            change eulerLieS (ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
              algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x0) =
              ((k + 0 : ℕ) : K) • (ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
                algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x0)
            rw [eulerLieS, lieDeriv_mul, lieDeriv_algebraMap, eulerCoordS_D_homog hx0,
                Nat.cast_zero, zero_smul, map_zero, mul_zero, add_zero,
                show lieDeriv (eulerCoordS (K := K)) _ = _ from hL_ιMulti k pre,
                smul_mul_assoc, Nat.add_zero]
          | succ r' =>
            have hkz : koszulToExt (K := K) (fun _ => 0) [] (r' + 1) x = 0 := rfl
            rw [hkz, mul_zero, map_zero, smul_zero]
        | cons i tl ih =>
          intro r x hx k pre
          cases r with
          | zero => exact ih 0 x hx k pre
          | succ r' =>
            let x1 : KoszulObj (tl.map fun _ => (0 : Poly4 K)) (Poly4 K) (r' + 1) := x.1
            let x2 : KoszulObj (tl.map fun _ => (0 : Poly4 K)) (Poly4 K) r' := x.2
            have hkz : koszulToExt (K := K) (fun _ => 0) (i :: tl) (r' + 1) x =
                koszulToExt (fun _ => 0) tl (r' + 1) x1 +
                  ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' x2 := rfl
            rw [hkz, mul_add, map_add, smul_add, ih (r' + 1) x1 hx.1 k pre]
            congr 1
            have hsnoc : ExteriorAlgebra.ιMulti (Poly4 K) k (polyBasis (K := K) ∘ pre) *
                ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) =
                ExteriorAlgebra.ιMulti (Poly4 K) (k + 1) (polyBasis (K := K) ∘ Fin.snoc pre i) := by
              simp only [ExteriorAlgebra.ιMulti_apply]
              have hcomp : List.ofFn (fun j : Fin (k + 1) =>
                    ExteriorAlgebra.ι (Poly4 K) ((polyBasis (K := K) ∘ Fin.snoc pre i) j)) =
                  List.ofFn (fun j : Fin k => ExteriorAlgebra.ι (Poly4 K) ((polyBasis (K := K) ∘ pre) j)) ++
                    [ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)] := by
                refine List.ext_getElem (by simp) fun n h1 h2 => ?_
                simp only [List.length_ofFn] at h1
                by_cases hn : n < k
                · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hn]), List.getElem_ofFn]
                  simp [Function.comp_apply, Fin.snoc, hn]
                · have hnk : n = k := by omega
                  subst hnk
                  rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
                  simp [Function.comp_apply, Fin.snoc]
              rw [hcomp, List.prod_append, List.prod_singleton]
            rw [← mul_assoc, hsnoc, ih r' x2 hx.2 (k + 1) (Fin.snoc pre i),
                show k + 1 + r' = k + (r' + 1) by omega]
      have hres := hrev allIdx4 q (extToKoszul (fun _ => 0) allIdx4 q z) hz0 0 Fin.elim0
      have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 (polyBasis (K := K) ∘ Fin.elim0) = 1 := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [h1, one_mul, zero_add, ← hz_eq] at hres
      exact hres
    rw [Algebra.smul_def, eulerLieS, lieDeriv_mul, lieDeriv_algebraMap, eulerCoordS_D_homog hdeg,
        show lieDeriv (eulerCoordS (K := K)) z = (q : K) • z from hLz,
        Algebra.smul_def ((w - q).toNat : K) p, map_mul, ← Algebra.smul_def,
        algebraMap_smul, smul_mul_assoc, mul_smul_comm, ← add_smul, ← Algebra.smul_def]
    congr 1
    have hcast : ((w - q).toNat : K) + (q : K) = (w : K) := by
      have hz : ((w - q).toNat : ℤ) + (q : ℤ) = w := by omega
      exact_mod_cast hz
    exact hcast
  · have hp0 : p = 0 := by
      unfold homogSubZ at hp
      have hneg : ¬ (0 ≤ w - q) := by omega
      simp only [hneg, ↓reduceIte, Submodule.mem_bot] at hp; exact hp
    rw [hp0, zero_smul, map_zero, smul_zero]

lemma omega4S_mem_weight : omega4S (K := K) ∈ polyFormWeight K 4 4 := by
  have h1 : (1 : Poly4 K) ∈ homogSubZ K (4 - ((4 : ℕ) : ℤ)) := by
    have h0 : (4 : ℤ) - ((4 : ℕ) : ℤ) = 0 := by norm_num
    rw [h0]; unfold homogSubZ; simp only [le_refl, ↓reduceIte, Int.toNat_zero]
    exact MvPolynomial.isHomogeneous_one (Fin 4) K
  have hsm := smul_const_mem_polyFormWeight h1 (omega4S_mem_const (K := K)) (omega4S (K := K)).2
  simpa using hsm

lemma omegaP3S_mem_weight : omegaP3S (K := K) ∈ polyFormWeight K 4 3 :=
  eulerContrS_mem_polyFormWeight (omega4S_mem_weight (K := K))

omit [CharZero K] in
/-- `dx_i ∧ ((-1)^i dx_{\hat j}) = δ_{ij} ω₄`! -/
lemma ι_polyBasis_mul_dxHatS (i j : Fin 4) :
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * ((-1 : ℤ) ^ j.1 • (dxHatS (K := K) j).1) =
      if i = j then (omega4S (K := K)).1 else 0 := by
  have hanti : ∀ a b : Fin 4,
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) *
        ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) b) =
      -(ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) b) *
        ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)) := fun a b => by
    have h1 := deRhamParity_mul_ι_comm K (Poly4 K)
      (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)) (polyBasis (K := K) b)
    rw [deRhamParity_ι, neg_mul] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have hsq : ∀ a : Fin 4,
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) *
        ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a) = 0 := fun a => ExteriorAlgebra.ι_sq_zero _
  have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  fin_cases i <;> fin_cases j <;>
    dsimp only [dxHatS, omega4S] <;>
    simp only [h0, h1, h2, h3, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num, mul_neg, ↓reduceIte] <;>
    (try rw [if_neg (by decide)])
  · simp [mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, hsq 0, zero_mul, zero_mul, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hsq 0, zero_mul, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, hsq 0, zero_mul, zero_mul, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hsq 1, zero_mul, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, hanti 1 0, neg_mul, neg_mul, neg_neg, mul_assoc, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, hanti 1 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hsq 1, mul_zero, neg_zero, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, hanti 1 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hsq 1, mul_zero, neg_zero, zero_mul, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 2 1, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 1)),
        hsq 2, mul_zero, neg_zero, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, hanti 2 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hsq 2, mul_zero, neg_zero, zero_mul, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 2 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 2 1, mul_neg, neg_neg, ← mul_assoc, mul_assoc, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, hanti 2 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 2 1, mul_neg, neg_neg, mul_assoc, mul_assoc, hsq 2, mul_zero, mul_zero, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 3 1, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 1)),
        hanti 3 2, mul_neg, neg_neg, mul_assoc, mul_assoc, hsq 3, mul_zero, mul_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 3 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 3 2, mul_neg, neg_neg, mul_assoc, mul_assoc, hsq 3, mul_zero, mul_zero, neg_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 3 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 3 1, mul_neg, neg_neg, mul_assoc, mul_assoc, hsq 3, mul_zero, mul_zero]
  · rw [← mul_assoc, ← mul_assoc, hanti 3 0, neg_mul, mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        hanti 3 1, mul_neg, neg_neg, ← mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0)),
        mul_assoc (ExteriorAlgebra.ι _ (polyBasis 0) * ExteriorAlgebra.ι _ (polyBasis 1)),
        hanti 3 2, mul_neg, neg_neg, ← mul_assoc]

omit [CharZero K] in
lemma sigmaPoly_monomial (a : Tuple) (c : K) :
    sigmaPoly K (MvPolynomial.monomial (toExp a) c) =
      ((-1 : K) ^ (a 2 + a 3)) • MvPolynomial.monomial (toExp a) c := by
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Finsupp.prod_fintype _ _ (fun _ => by simp), map_prod]
  simp only [Fin.prod_univ_four, toExp_apply, map_pow, sigmaPoly_X,
    show (0 : Fin 4).1 < 2 by decide, show (1 : Fin 4).1 < 2 by decide,
    show ¬ ((2 : Fin 4).1 < 2) by decide, show ¬ ((3 : Fin 4).1 < 2) by decide,
    ↓reduceIte, MvPolynomial.smul_eq_C_mul, MvPolynomial.algebraMap_eq,
    map_pow, pow_add]
  rw [neg_pow, neg_pow]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

omit [CharZero K] in
lemma sigmaPoly_mon_of_yParity (a : Tuple) :
    sigmaPoly K (mon K a) = if yParity a = 0 then mon K a else -mon K a := by
  unfold mon yParity
  rw [sigmaPoly_monomial]
  rcases Nat.mod_two_eq_zero_or_one (a 2 + a 3) with hev | hodd
  · rw [hev, if_pos rfl, Even.neg_one_pow (Nat.even_iff.mpr hev), one_smul]
  · rw [hodd, if_neg (by omega), Odd.neg_one_pow (Nat.odd_iff.mpr hodd), neg_one_smul]

omit [CharZero K] in
lemma sigmaPoly_coeff (P : Poly4 K) (d : Fin 4 →₀ ℕ) :
    (sigmaPoly K P).coeff d = ((-1 : K) ^ (d 2 + d 3)) * P.coeff d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single d]
  · have hd_eq : d = toExp (fun i => d i) := by ext i; rfl
    conv_lhs => rw [hd_eq, sigmaPoly_monomial, MvPolynomial.coeff_smul, smul_eq_mul,
      ← hd_eq, MvPolynomial.coeff_monomial, if_pos rfl]
  · intro e _ hed
    have he_eq : e = toExp (fun i => e i) := by ext i; rfl
    rw [he_eq, sigmaPoly_monomial, MvPolynomial.coeff_smul, smul_eq_mul,
        ← he_eq, MvPolynomial.coeff_monomial, if_neg hed, mul_zero]
  · intro hd_not
    rw [MvPolynomial.notMem_support_iff.mp hd_not, map_zero (MvPolynomial.monomial d), map_zero,
        MvPolynomial.coeff_zero]

omit [CharZero K] in
lemma sigmaPoly_isHomogeneous {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous n) :
    (sigmaPoly K P).IsHomogeneous n := by
  intro d hd
  rw [sigmaPoly_coeff] at hd
  exact hP (right_ne_zero_of_mul hd)

omit [CharZero K] in
lemma sigmaPoly_homogProjZ (m : ℤ) (P : Poly4 K) :
    sigmaPoly K (homogProjZ K m P) = homogProjZ K m (sigmaPoly K P) := by
  unfold homogProjZ
  by_cases hm : 0 ≤ m
  · simp only [hm, ↓reduceIte]
    ext d
    rw [sigmaPoly_coeff, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
        sigmaPoly_coeff]
    split_ifs <;> simp
  · simp only [hm, ↓reduceIte, LinearMap.zero_apply, map_zero]

omit [CharZero K] in
lemma sigmaPoly_eq_of_isHomogeneous_zero {P : Poly4 K} (hP : P.IsHomogeneous 0) :
    sigmaPoly K P = P := by
  have hC : P = MvPolynomial.C (P.coeff 0) := by
    ext e
    by_cases he : e = 0
    · subst he; simp
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
      by_contra hne
      have hd := hP hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hd
      exact he (Finsupp.ext fun i => hd i (Finset.mem_univ i))
  rw [hC, ← MvPolynomial.algebraMap_eq]; exact (sigmaPoly K).commutes _

omit [CharZero K] in
/-- Induced `σ`-action on `DeRhamAlg K (Poly4 K)` fixing `omega4S` (`(-1)*(-1) = +1`)! -/
lemma deRhamAlgMap_sigmaPoly_omega4S :
    deRhamAlgMap (sigmaPoly K).toAlgHom (omega4S (K := K)).1 = (omega4S (K := K)).1 := by
  dsimp only [omega4S]
  simp only [map_mul, deRhamAlgMap_ι, polyBasis_apply, kaehlerMap_D, AlgEquiv.coe_toAlgHom,
    sigmaPoly_X, show (0 : Fin 4).1 < 2 by decide, show (1 : Fin 4).1 < 2 by decide,
    show ¬ ((2 : Fin 4).1 < 2) by decide, show ¬ ((3 : Fin 4).1 < 2) by decide,
    ↓reduceIte, map_neg, neg_mul, mul_neg, neg_neg]

omit [CharZero K] in
lemma deRhamAlgMap_sigmaPoly_comm_eulerContrS (x : DeRhamAlg K (Poly4 K)) :
    eulerContrS (deRhamAlgMap (sigmaPoly K).toAlgHom x) =
      deRhamAlgMap (sigmaPoly K).toAlgHom (eulerContrS x) := by
  have hcoord : ∀ ω : KaehlerDifferential K (Poly4 K),
      eulerCoordS (kaehlerMap (sigmaPoly K).toAlgHom ω) = sigmaPoly K (eulerCoordS ω) := fun ω => by
    conv_lhs => rw [← (polyBasis (K := K)).sum_repr ω]
    conv_rhs => rw [← (polyBasis (K := K)).sum_repr ω]
    simp only [map_sum, kaehlerMap_smul, map_smul, smul_eq_mul, map_mul,
      AlgEquiv.coe_toAlgHom, polyBasis_apply, kaehlerMap_D]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    fin_cases i <;> simp [← polyBasis_apply, eulerCoordS_polyBasis]
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, eulerContrS, interiorContraction_algebraMap,
        interiorContraction_algebraMap, map_zero]
  | ι ω =>
    rw [deRhamAlgMap_ι, eulerContrS, interiorContraction_ι, interiorContraction_ι,
        deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom, hcoord ω]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, eulerContrS, interiorContraction_mul, interiorContraction_mul, map_add,
        map_mul, map_mul, ← eulerContrS, hx, hy, deRhamAlgMap_parity]

lemma deRhamAlgMap_sigmaPoly_mem_weight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q}
    (hω : ω ∈ polyFormWeight K w q) :
    deRhamMap (sigmaPoly K).toAlgHom q ω ∈ polyFormWeight K w q := by
  suffices h : ∃ hm : deRhamAlgMap (sigmaPoly K).toAlgHom ω.1 ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
      (⟨_, hm⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q by exact h.2
  have hconst : ∀ z ∈ constDeRhamAlg K, deRhamAlgMap (sigmaPoly K).toAlgHom z ∈ constDeRhamAlg K := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      rw [deRhamAlgMap_ι, polyBasis_apply, kaehlerMap_D, AlgEquiv.coe_toAlgHom, sigmaPoly_X]
      split_ifs
      · rw [← polyBasis_apply]; exact ι_polyBasis_mem_constDeRhamAlg (K := K) i
      · rw [map_neg, map_neg, ← polyBasis_apply]; exact neg_mem (ι_polyBasis_mem_constDeRhamAlg (K := K) i)
    · intro c
      have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
          algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
      rw [hc, deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ c
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
  refine polyFormWeight_induction w q
    (fun x => ∃ hm : deRhamAlgMap (sigmaPoly K).toAlgHom x ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)),
      (⟨_, hm⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q)
    ⟨by rw [map_zero]; exact Submodule.zero_mem _, by
      convert Submodule.zero_mem (polyFormWeight K w q) using 1
      exact Subtype.ext (map_zero _)⟩
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ =>
      ⟨by rw [map_add]; exact Submodule.add_mem _ hx1 hy1, by
        convert Submodule.add_mem _ hx2 hy2 using 1
        exact Subtype.ext (map_add _ x y)⟩)
    (fun p z hp hz_c hz_d => by
      have hsp : sigmaPoly K p ∈ homogSubZ K (w - q) := by
        unfold homogSubZ at hp ⊢
        split_ifs at hp ⊢
        · exact sigmaPoly_isHomogeneous hp
        · rw [Submodule.mem_bot] at hp ⊢; rw [hp, map_zero]
      have hsz_c := hconst z hz_c
      have hsz_d := deRhamAlgMap_mem_exteriorPower (sigmaPoly K).toAlgHom hz_d
      have hsm : deRhamAlgMap (sigmaPoly K).toAlgHom (p • z) =
          sigmaPoly K p • deRhamAlgMap (sigmaPoly K).toAlgHom z := by
        rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom, ← Algebra.smul_def]
      refine ⟨by rw [hsm]; exact Submodule.smul_mem _ _ hsz_d, ?_⟩
      convert smul_const_mem_polyFormWeight hsp hsz_c hsz_d using 1
      exact Subtype.ext hsm) hω

end PolyBProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsPolyBProp.{u} where
  mem_polyFormWeight_iff_any := @FptGriffithsSurj.mem_polyFormWeight_iff_any.{u}
  polyFormWeight_eq_bot_of_lt := @FptGriffithsSurj.polyFormWeight_eq_bot_of_lt.{u}
  dH_wedge_exact_homog := @FptGriffithsSurj.dH_wedge_exact_homog.{u}
  smul_const_mem_polyFormWeight := @FptGriffithsSurj.smul_const_mem_polyFormWeight.{u}
  polyFormWeight_induction := @FptGriffithsSurj.polyFormWeight_induction.{u}
  deRhamDiff_mem_polyFormWeight := @FptGriffithsSurj.deRhamDiff_mem_polyFormWeight.{u}
  homog_smul_mem_polyFormWeight := @FptGriffithsSurj.homog_smul_mem_polyFormWeight.{u}
  dH_wedge_mem_polyFormWeight := @FptGriffithsSurj.dH_wedge_mem_polyFormWeight.{u}
  eulerContrS_mem_polyFormWeight := @FptGriffithsSurj.eulerContrS_mem_polyFormWeight.{u}
  eulerLieS_of_mem_polyFormWeight := @FptGriffithsSurj.eulerLieS_of_mem_polyFormWeight.{u}
  omega4S_mem_weight := @FptGriffithsSurj.omega4S_mem_weight.{u}
  omegaP3S_mem_weight := @FptGriffithsSurj.omegaP3S_mem_weight.{u}
  ι_polyBasis_mul_dxHatS := fun {_K} _ _ => @FptGriffithsSurj.ι_polyBasis_mul_dxHatS.{u} _ _
  sigmaPoly_monomial := fun {_K} _ _ => @FptGriffithsSurj.sigmaPoly_monomial.{u} _ _
  sigmaPoly_mon_of_yParity := fun {_K} _ _ => @FptGriffithsSurj.sigmaPoly_mon_of_yParity.{u} _ _
  sigmaPoly_coeff := fun {_K} _ _ => @FptGriffithsSurj.sigmaPoly_coeff.{u} _ _
  sigmaPoly_isHomogeneous := fun {_K} _ _ => @FptGriffithsSurj.sigmaPoly_isHomogeneous.{u} _ _
  sigmaPoly_homogProjZ := fun {_K} _ _ => @FptGriffithsSurj.sigmaPoly_homogProjZ.{u} _ _
  sigmaPoly_eq_of_isHomogeneous_zero := fun {_K} _ _ => @FptGriffithsSurj.sigmaPoly_eq_of_isHomogeneous_zero.{u} _ _
  deRhamAlgMap_sigmaPoly_omega4S := fun {_K} _ _ => @FptGriffithsSurj.deRhamAlgMap_sigmaPoly_omega4S.{u} _ _
  deRhamAlgMap_sigmaPoly_comm_eulerContrS := fun {_K} _ _ => @FptGriffithsSurj.deRhamAlgMap_sigmaPoly_comm_eulerContrS.{u} _ _
  deRhamAlgMap_sigmaPoly_mem_weight := @FptGriffithsSurj.deRhamAlgMap_sigmaPoly_mem_weight.{u}
