-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:12:30.266768+00:00
-- url     : https://prove2.me/submissions/f3257c94-c1bb-44e9-a07c-e8bada87eade

import Definitions.hex_42.hex_74.Def_HodgeComputerFPT_GriffithsSurj_Euler

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials

namespace FptGriffithsSurj

universe u

section EulerCoreProofs

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

private lemma eulerContr_add_combine {M : Type u} [AddCommGroup M] [Module K M]
    (a b c d ω : M) (h1 : a + c = (-2 : K) • ω) (h2 : b + d = (6 : K) • ω) :
    a + (3 : K)⁻¹ • b + (c + (3 : K)⁻¹ • d) = 0 := by
  calc a + (3 : K)⁻¹ • b + (c + (3 : K)⁻¹ • d)
      = (a + c) + (3 : K)⁻¹ • (b + d) := by rw [smul_add]; abel
    _ = (-2 : K) • ω + (3 : K)⁻¹ • ((6 : K) • ω) := by rw [h1, h2]
    _ = 0 := by rw [smul_smul, ← add_smul]; norm_num

omit [CharZero K] in
lemma locBasis_apply (i : Fin 4) :
    locBasis H i = KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H (MvPolynomial.X i)) := by
  unfold locBasis
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, polyBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  change KaehlerDifferential.map K K (Poly4 K) (PolyLoc H) (KaehlerDifferential.D K (Poly4 K) (MvPolynomial.X i)) = _
  rw [KaehlerDifferential.map_D]
  rfl

omit [CharZero K] in
lemma kaehlerMap_toPolyLoc_polyBasis (i : Fin 4) :
    kaehlerMap (toPolyLoc H) (polyBasis (K := K) i) = locBasis H i := by
  rw [polyBasis_apply, kaehlerMap_D, locBasis_apply]

omit [CharZero K] in
/-- Injectivity of `deRhamAlgMap (toPolyLoc H)` whenever `H ≠ 0` (since `Poly4 K` is a domain)! -/
lemma deRhamAlgMap_toPolyLoc_injective (hH_ne : H ≠ 0) :
    Function.Injective (deRhamAlgMap (toPolyLoc H)) := by
  have hM : Submonoid.powers H ≤ nonZeroDivisors (Poly4 K) := by
    rintro x ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n hH_ne
  exact deRhamAlgMap_injective_of_basis (polyBasis (K := K)) (locBasis H) (toPolyLoc H)
    (IsLocalization.injective (PolyLoc H) hM) (kaehlerMap_toPolyLoc_polyBasis H)

omit [CharZero K] in
lemma eulerCoordH_kaehlerMap (ω : KaehlerDifferential K (Poly4 K)) :
    eulerCoordH H (kaehlerMap (toPolyLoc H) ω) = toPolyLoc H (eulerCoordS ω) := by
  conv_lhs => rw [← (polyBasis (K := K)).sum_repr ω]
  conv_rhs => rw [← (polyBasis (K := K)).sum_repr ω]
  simp only [map_sum, kaehlerMap_smul, map_smul, kaehlerMap_toPolyLoc_polyBasis,
    eulerCoordH_locBasis, eulerCoordS_polyBasis, smul_eq_mul, map_mul]

omit [CharZero K] in
lemma eulerContrH_deRhamAlgMap (x : DeRhamAlg K (Poly4 K)) :
    eulerContrH H (deRhamAlgMap (toPolyLoc H) x) = deRhamAlgMap (toPolyLoc H) (eulerContrS x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, eulerContrH, eulerContrS, interiorContraction_algebraMap,
        interiorContraction_algebraMap, map_zero]
  | ι ω =>
    rw [deRhamAlgMap_ι, eulerContrH, eulerContrS, interiorContraction_ι, interiorContraction_ι,
        deRhamAlgMap_algebraMap, eulerCoordH_kaehlerMap]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, eulerContrH, eulerContrS, interiorContraction_mul, interiorContraction_mul,
        map_add, map_mul, map_mul, ← eulerContrH, ← eulerContrS, hx, hy, deRhamAlgMap_parity]

omit [CharZero K] in
lemma eulerLieH_deRhamAlgMap (x : DeRhamAlg K (Poly4 K)) :
    eulerLieH H (deRhamAlgMap (toPolyLoc H) x) = deRhamAlgMap (toPolyLoc H) (eulerLieS x) := by
  rw [eulerLieH, eulerLieS, lieDeriv_apply, lieDeriv_apply, map_add, ← deRhamAlgMap_totalDiff,
      show interiorContraction (eulerCoordH H) _ = eulerContrH H _ from rfl,
      show interiorContraction (eulerCoordH H) _ = eulerContrH H _ from rfl,
      eulerContrH_deRhamAlgMap, eulerContrH_deRhamAlgMap, deRhamAlgMap_totalDiff]
  rfl

include hH in
/-- `ι_E(dH) = 6 H` in `DeRhamAlg K (PolyLoc H)`. -/
lemma eulerContrH_D_H :
    eulerContrH H (ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) =
      algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) ((6 : K) • toPolyLoc H H) := by
  rw [eulerContrH, interiorContraction_ι, ← kaehlerMap_D (toPolyLoc H), eulerCoordH_kaehlerMap,
      eulerCoordS_D_homog hH, map_smul]
  norm_cast

omit [CharZero K] in
/-- Differential of `invH ^ k` in `DeRhamAlg K (PolyLoc H)`:
`d(H^{-k}) = -k H^{-(k+1)} dH`! -/
lemma deRhamTotalDiff_invH :
    deRhamTotalDiff K (PolyLoc H) (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H)) =
      -(invH H ^ 2) • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) := by
  have h1 := congrArg (deRhamTotalDiff K (PolyLoc H))
    (show algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (toPolyLoc H H) *
        algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H) = 1 by
      rw [← map_mul, toPolyLoc_H_mul_invH, map_one])
  rw [deRhamTotalDiff_mul, show deRhamTotalDiff K (PolyLoc H) 1 = 0 by
        rw [← map_one (algebraMap (PolyLoc H) _), deRhamTotalDiff_algebraMap,
            Derivation.map_one_eq_zero, map_zero],
      AlgHom.commutes] at h1
  have h2 := congrArg (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H) * ·) h1
  rw [mul_zero, mul_add, ← mul_assoc (algebraMap _ _ (invH H)) (algebraMap _ _ (toPolyLoc H H)),
      ← map_mul, invH_mul_toPolyLoc_H, map_one, one_mul] at h2
  have h3 := eq_neg_of_add_eq_zero_right h2
  rw [h3, deRhamTotalDiff_algebraMap, ← Algebra.commutes (invH H), ← mul_assoc, ← map_mul,
      ← sq, ← neg_mul, ← map_neg, ← Algebra.smul_def]

omit [CharZero K] in
lemma deRhamTotalDiff_invH_pow (k : ℕ) :
    deRhamTotalDiff K (PolyLoc H) (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k)) =
      -((k : K) • (invH H ^ (k + 1))) •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) := by
  induction k with
  | zero =>
    rw [pow_zero, deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero,
        Nat.cast_zero, zero_smul, neg_zero, zero_smul]
  | succ m ih =>
    rw [pow_succ, map_mul, deRhamTotalDiff_mul, AlgHom.commutes, ih, deRhamTotalDiff_invH]
    rw [Algebra.smul_def, Algebra.smul_def, mul_assoc, ← Algebra.commutes (invH H),
        ← mul_assoc _ (algebraMap _ _ (invH H)), ← map_mul,
        Algebra.smul_def (-(invH H ^ 2)), ← mul_assoc (algebraMap _ _ (invH H ^ m)),
        ← map_mul, ← add_mul, ← map_add, ← Algebra.smul_def]
    congr 1
    rw [Algebra.smul_def, Nat.cast_succ, map_add, map_one]
    ring

include hH in
/-- Euler Lie derivative on `H^{-k}`: `L_E(H^{-k}) = (-6k) • H^{-k}`! -/
lemma eulerLieH_invH_pow (k : ℕ) :
    eulerLieH H (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k)) =
      (-6 * (k : K)) • algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k) := by
  rw [eulerLieH, lieDeriv_apply, interiorContraction_algebraMap, map_zero, add_zero,
      deRhamTotalDiff_invH_pow, map_smul, show interiorContraction (eulerCoordH H) _ = _ from eulerContrH_D_H H hH,
      Algebra.smul_def, ← map_mul, ← algebraMap_smul (PolyLoc H) (-6 * (k : K)),
      Algebra.smul_def (algebraMap K (PolyLoc H) (-6 * (k : K))), ← map_mul]
  congr 1
  rw [Algebra.smul_def (k : K), Algebra.smul_def (6 : K), map_mul, map_neg, map_ofNat]
  calc
    -(algebraMap K (PolyLoc H) k * invH H ^ (k + 1)) * ((6 : PolyLoc H) * toPolyLoc H H)
      = -((6 : PolyLoc H) * algebraMap K (PolyLoc H) k) *
          (invH H ^ k * (invH H * toPolyLoc H H)) := by rw [pow_succ]; ring
    _ = -((6 : PolyLoc H) * algebraMap K (PolyLoc H) k) * invH H ^ k := by
        rw [invH_mul_toPolyLoc_H, mul_one]
    _ = -(6 : PolyLoc H) * algebraMap K (PolyLoc H) k * invH H ^ k := by ring

omit [CharZero K] in
lemma kappaH_mem_exteriorPower {p : ℕ} {α : DeRhamAlg K (PolyLoc H)}
    (hα : α ∈ ⋀[PolyLoc H]^p (KaehlerDifferential K (PolyLoc H))) :
    kappaH H α ∈ ⋀[PolyLoc H]^(p + 1) (KaehlerDifferential K (PolyLoc H)) := by
  change ((6 : K)⁻¹ • invH H •
      ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * α ∈ _
  have h1 : (6 : K)⁻¹ • invH H •
      ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) ∈
      ⋀[PolyLoc H]^1 (KaehlerDifferential K (PolyLoc H)) := by
    rw [← algebraMap_smul (PolyLoc H) (6 : K)⁻¹]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (by simp))
  have hm := (deRhamWedge K (PolyLoc H) 1 p ⟨_, h1⟩ ⟨α, hα⟩).2
  rw [deRhamWedge_coe, Nat.add_comm 1 p] at hm
  exact hm

include hH in
/-- **Key Splitting Identity 1:** `ι_E(κ(α)) + κ(ι_E(α)) = α` identically on `DeRhamAlg K S_H`! -/
lemma eulerContrH_kappaH_add (α : DeRhamAlg K (PolyLoc H)) :
    eulerContrH H (kappaH H α) + kappaH H (eulerContrH H α) = α := by
  dsimp only [kappaH, LinearMap.coe_mk, AddHom.coe_mk]
  rw [eulerContrH, interiorContraction_mul]
  have hι1 : interiorContraction (eulerCoordH H)
      ((6 : K)⁻¹ • invH H •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) = 1 := by
    rw [← algebraMap_smul (PolyLoc H) (6 : K)⁻¹, map_smul, map_smul,
        show interiorContraction (eulerCoordH H) _ = _ from eulerContrH_D_H H hH,
        Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul]
    have h1 : algebraMap K (PolyLoc H) (6 : K)⁻¹ * (invH H * (6 : K) • toPolyLoc H H) = 1 := by
      have h6ne : (6 : K) ≠ 0 := by norm_num
      rw [Algebra.smul_def]
      calc algebraMap K (PolyLoc H) (6 : K)⁻¹ * (invH H * (algebraMap K (PolyLoc H) 6 * toPolyLoc H H))
          = (algebraMap K (PolyLoc H) (6 : K)⁻¹ * algebraMap K (PolyLoc H) 6) *
              (invH H * toPolyLoc H H) := by ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h6ne, map_one, invH_mul_toPolyLoc_H, mul_one]
    rw [h1, map_one]
  have hp1 : deRhamParity K (PolyLoc H)
      ((6 : K)⁻¹ • invH H •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) =
      -((6 : K)⁻¹ • invH H •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) := by
    rw [← algebraMap_smul (PolyLoc H) (6 : K)⁻¹, map_smul, map_smul, deRhamParity_ι,
        smul_neg, smul_neg, algebraMap_smul]
  rw [hι1, one_mul, hp1, neg_mul]
  abel

omit [CharZero K] in
/-- **Key Splitting Identity 2:** `κ` anticommutes with `∇_{1/3}` on ALL forms! -/
lemma twistedDiff_kappaH_total (α : DeRhamAlg K (PolyLoc H)) :
    (deRhamTotalDiff K (PolyLoc H) (kappaH H α) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * kappaH H α)) =
    -(kappaH H (deRhamTotalDiff K (PolyLoc H) α +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * α))) := by
  let dH := ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))
  have hdH_sq : dH * dH = 0 := ExteriorAlgebra.ι_sq_zero _
  have hd_invHdH : deRhamTotalDiff K (PolyLoc H) (invH H • dH) = 0 := by
    rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_invH,
        show deRhamTotalDiff K (PolyLoc H) dH = 0 from deRhamTotalDiff_ι_D K (PolyLoc H) (toPolyLoc H H),
        mul_zero, add_zero, smul_mul_assoc, hdH_sq, smul_zero]
  have hp_invHdH : deRhamParity K (PolyLoc H) (invH H • dH) = -(invH H • dH) := by
    rw [map_smul, deRhamParity_ι, smul_neg]
  change deRhamTotalDiff K (PolyLoc H) ((6 : K)⁻¹ • (invH H • dH) * α) +
      (3 : K)⁻¹ • ((invH H • dH) * ((6 : K)⁻¹ • (invH H • dH) * α)) =
    -((6 : K)⁻¹ • (invH H • dH) * (deRhamTotalDiff K (PolyLoc H) α + (3 : K)⁻¹ • ((invH H • dH) * α)))
  have hsq1 : (invH H • dH) * ((invH H • dH) * α) = 0 := by
    rw [← mul_assoc, smul_mul_assoc, mul_smul_comm, hdH_sq, smul_zero, smul_zero, zero_mul]
  rw [smul_mul_assoc, map_smul, deRhamTotalDiff_mul, hd_invHdH, zero_mul, zero_add,
      hp_invHdH, neg_mul, smul_neg,
      smul_mul_assoc, mul_smul_comm, hsq1, smul_zero, smul_zero, add_zero,
      mul_add, mul_smul_comm, smul_mul_assoc (6 : K)⁻¹, smul_mul_assoc (6 : K)⁻¹, hsq1,
      smul_zero, smul_zero, add_zero, smul_mul_assoc (invH H)]

lemma eulerLieH_of_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}
    (hω : ω ∈ wtNegTwoSub H hH p) :
    eulerLieH H ω.1 = (-2 : K) • ω.1 := by
  obtain ⟨k, β, hβ, h1⟩ := hω
  rw [h1, Algebra.smul_def, eulerLieH, lieDeriv_mul,
      show lieDeriv (eulerCoordH H) (algebraMap _ _ ((invH H) ^ k)) = _ from eulerLieH_invH_pow H hH k,
      show lieDeriv (eulerCoordH H) (deRhamAlgMap (toPolyLoc H) β.1) = _ from eulerLieH_deRhamAlgMap H β.1,
      eulerLieS_of_mem_polyFormWeight hβ, map_smul, smul_mul_assoc, mul_smul_comm, ← add_smul]
  congr 1
  push_cast; ring

omit [CharZero K] in
private lemma twistedDiff_wtNegTwo_rem {L : Type u} [CommRing L] [Algebra K L]
    (t : L) (k : ℕ) (dh x : DeRhamAlg K L) :
    (((-((k : K) • t ^ (k + 1))) • dh) * x) +
        (3 : K)⁻¹ • ((t • dh) * (algebraMap L (DeRhamAlg K L) (t ^ k) * x)) =
      t ^ (k + 1) • (((3 : K)⁻¹ - (k : K)) • (dh * x)) := by
  rw [← Algebra.smul_def, neg_smul, sub_smul, smul_sub, neg_mul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← pow_succ', smul_comm (3 : K)⁻¹ (t ^ (k + 1)),
      smul_assoc (k : K), smul_comm (k : K) (t ^ (k + 1))]
  abel

lemma twistedDiff_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}
    (hω : ω ∈ wtNegTwoSub H hH p) :
    twistedDiff (isUnit_toPolyLoc_H H) p ω ∈ wtNegTwoSub H hH (p + 1) := by
  obtain ⟨k, β, hβ, h1⟩ := hω
  let dβ : deRhamModule K (Poly4 K) (p + 1) := deRhamDiff K (Poly4 K) p β
  let dHβ : deRhamModule K (Poly4 K) (p + 1) :=
    ⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1, by
      have h1' : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) ∈
          ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have hm := (deRhamWedge K (Poly4 K) 1 p ⟨_, h1'⟩ β).2
      rw [deRhamWedge_coe, Nat.add_comm 1 p] at hm; exact hm⟩
  refine ⟨k + 1, H • dβ + ((3 : K)⁻¹ - (k : K)) • dHβ, ?_, ?_⟩
  · refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · have := homog_smul_mem_polyFormWeight hH (deRhamDiff_mem_polyFormWeight hβ)
      rwa [show (6 * (k : ℤ) - 2) + ((6 : ℕ) : ℤ) = 6 * ((k + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
    · have := dH_wedge_mem_polyFormWeight (d := 5) hH hβ
      rwa [show (6 * (k : ℤ) - 2) + (((5 : ℕ) : ℤ) + 1) = 6 * ((k + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
  · change deRhamTotalDiff K (PolyLoc H) ω.1 +
        (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1) =
      (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H)
        (H • deRhamTotalDiff K (Poly4 K) β.1 + ((3 : K)⁻¹ - (k : K)) •
          (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1))
    rw [h1, Algebra.smul_def, deRhamTotalDiff_mul, AlgHom.commutes, deRhamTotalDiff_invH_pow,
        ← deRhamAlgMap_totalDiff, map_add, smul_add]
    have hterm1 : (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (H • deRhamTotalDiff K (Poly4 K) β.1) =
        algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k) *
          deRhamAlgMap (toPolyLoc H) (deRhamTotalDiff K (Poly4 K) β.1) := by
      rw [Algebra.smul_def, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap, ← mul_assoc,
          ← map_mul, pow_succ, mul_assoc, invH_mul_toPolyLoc_H, mul_one]
    rw [hterm1, add_comm _ (algebraMap _ _ _ * deRhamAlgMap _ (deRhamTotalDiff _ _ _)), add_assoc]
    congr 1
    have hrhs : (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H)
          (((3 : K)⁻¹ - (k : K)) • (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1)) =
        (invH H) ^ (k + 1) • (((3 : K)⁻¹ - (k : K)) •
          (ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) * deRhamAlgMap (toPolyLoc H) β.1)) := by
      congr 1
      rw [map_smul (deRhamAlgMap (toPolyLoc H)), map_mul (deRhamAlgMap (toPolyLoc H)), deRhamAlgMap_ι, kaehlerMap_D]
    exact (twistedDiff_wtNegTwo_rem (K := K) (invH H) k
      (ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)))
      (deRhamAlgMap (toPolyLoc H) β.1)).trans hrhs.symm

lemma eulerContrH_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) (p + 1)}
    (hω : ω ∈ wtNegTwoSub H hH (p + 1)) :
    (⟨eulerContrH H ω.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.2⟩ :
      deRhamModule K (PolyLoc H) p) ∈ wtNegTwoSub H hH p := by
  obtain ⟨k, β, hβ, h1⟩ := hω
  refine ⟨k, ⟨eulerContrS β.1, interiorContraction_mem_exteriorPower (eulerCoordS (K := K)) β.2⟩,
    eulerContrS_mem_polyFormWeight hβ, ?_⟩
  change eulerContrH H ω.1 = _
  rw [h1, map_smul, eulerContrH_deRhamAlgMap]

lemma kappaH_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}
    (hω : ω ∈ wtNegTwoSub H hH p) :
    (⟨kappaH H ω.1, kappaH_mem_exteriorPower H ω.2⟩ : deRhamModule K (PolyLoc H) (p + 1)) ∈
      wtNegTwoSub H hH (p + 1) := by
  obtain ⟨k, β, hβ, h1⟩ := hω
  let dHβ : deRhamModule K (Poly4 K) (p + 1) :=
    ⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1, by
      have h1' : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) ∈
          ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have hm := (deRhamWedge K (Poly4 K) 1 p ⟨_, h1'⟩ β).2
      rw [deRhamWedge_coe, Nat.add_comm 1 p] at hm; exact hm⟩
  refine ⟨k + 1, (6 : K)⁻¹ • dHβ, Submodule.smul_mem _ _ ?_, ?_⟩
  · have := dH_wedge_mem_polyFormWeight (d := 5) hH hβ
    rwa [show (6 * (k : ℤ) - 2) + (((5 : ℕ) : ℤ) + 1) = 6 * ((k + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
  · change ((6 : K)⁻¹ • invH H •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1 =
      (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H)
        ((6 : K)⁻¹ • (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1))
    rw [h1, map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, smul_smul, ← pow_succ', smul_comm ((invH H) ^ (k + 1)) (6 : K)⁻¹]

/-- **Key Splitting Identity 3 (`∇_{1/3} ∘ ι_E = - ι_E ∘ ∇_{1/3}` on weight `-2`):**
On any `ω ∈ wtNegTwoSub H hH (p + 1)`, `ι_E(∇_{1/3} ω) + ∇_{1/3}(ι_E ω) = 0`! -/
lemma eulerContrH_twistedDiff_add {p : ℕ} {ω : deRhamModule K (PolyLoc H) (p + 1)}
    (hω : ω ∈ wtNegTwoSub H hH (p + 1)) :
    eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) (p + 1) ω).1 +
      (twistedDiff (isUnit_toPolyLoc_H H) p
        ⟨eulerContrH H ω.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.2⟩).1 = 0 := by
  change eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1 +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1)) +
    (deRhamTotalDiff K (PolyLoc H) (eulerContrH H ω.1) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * eulerContrH H ω.1)) = 0
  have h1 : eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1) +
      deRhamTotalDiff K (PolyLoc H) (eulerContrH H ω.1) = (-2 : K) • ω.1 :=
    eulerLieH_of_mem_wtNegTwoSub H hH hω
  have h2 : eulerContrH H ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1) +
      (invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * eulerContrH H ω.1 =
      (6 : K) • ω.1 := by
    rw [eulerContrH, interiorContraction_mul, map_smul,
        show interiorContraction (eulerCoordH H) _ = _ from eulerContrH_D_H H hH,
        Algebra.smul_def, ← map_mul, Algebra.smul_def (6 : K), ← mul_assoc, mul_comm (invH H),
        mul_assoc, invH_mul_toPolyLoc_H, mul_one, ← Algebra.smul_def, algebraMap_smul,
        map_smul, deRhamParity_ι, smul_neg, neg_mul]
    abel
  rw [map_add, ← algebraMap_smul (PolyLoc H) (3 : K)⁻¹, map_smul, algebraMap_smul]
  exact eulerContr_add_combine _ _ _ _ ω.1 h1 h2

/-- Also at `p = 0`: for `ω ∈ wtNegTwoSub H hH 0`, `ι_E(∇_{1/3} ω) = 0`! -/
lemma eulerContrH_twistedDiff_zero {ω : deRhamModule K (PolyLoc H) 0}
    (hω : ω ∈ wtNegTwoSub H hH 0) :
    eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) 0 ω).1 = 0 := by
  change eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1 +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1)) = 0
  have h1 : eulerContrH H (deRhamTotalDiff K (PolyLoc H) ω.1) = (-2 : K) • ω.1 := by
    have hL := eulerLieH_of_mem_wtNegTwoSub H hH hω
    rw [eulerLieH, lieDeriv_apply, interiorContraction_mem_exteriorPower_zero _ ω.2, map_zero, add_zero] at hL
    exact hL
  have h2 : eulerContrH H ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1) =
      (6 : K) • ω.1 := by
    rw [eulerContrH, interiorContraction_mul, map_smul,
        show interiorContraction (eulerCoordH H) _ = _ from eulerContrH_D_H H hH,
        interiorContraction_mem_exteriorPower_zero _ ω.2, mul_zero, add_zero,
        Algebra.smul_def, ← map_mul, Algebra.smul_def (6 : K), ← mul_assoc, mul_comm (invH H),
        mul_assoc, invH_mul_toPolyLoc_H, mul_one, ← Algebra.smul_def, algebraMap_smul]
  rw [map_add, ← algebraMap_smul (PolyLoc H) (3 : K)⁻¹, map_smul, algebraMap_smul, h1, h2,
      smul_smul, ← add_smul]
  norm_num

omit [CharZero K] in
/-- `deRhamModule K (PolyLoc H) p` vanishes for all `p ≥ 5`! -/
lemma exteriorPower_loc_eq_zero_of_gt_four {p : ℕ} (hp : 4 < p)
    (ω : deRhamModule K (PolyLoc H) p) : ω = 0 := by
  apply Subtype.ext
  refine exteriorPower_basis_add_induction (locBasis H) p (fun t => t = 0) rfl
    (fun x y hx hy => by rw [hx, hy, add_zero]) (fun c idx => ?_) ω.2
  have hlt : Fintype.card (Fin 4) < Fintype.card (Fin p) := by simp; omega
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hlt
  have h0 : ExteriorAlgebra.ιMulti (PolyLoc H) p (locBasis H ∘ idx) = 0 :=
    (ExteriorAlgebra.ιMulti (PolyLoc H) p).map_eq_zero_of_eq (locBasis H ∘ idx)
      (by simp [heq]) hne
  rw [h0, smul_zero]

/-- `eulerSub H hH p` is trivial for ALL `p ≥ 4` (at `p = 4` because `κ(ω) ∈ ⋀^5 = 0` gives `ω = ι_E(κ ω) = 0`)! -/
lemma eulerSub_subsingleton_of_ge_four {p : ℕ} (hp : 4 ≤ p) :
    Subsingleton (eulerSub H hH p) := by
  refine ⟨fun x y => Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
  suffices h0 : ∀ z : eulerSub H hH p, z.1.1.1 = 0 by rw [h0 x, h0 y]
  intro z
  have hk0 : kappaH H z.1.1.1 = 0 :=
    congrArg Subtype.val (exteriorPower_loc_eq_zero_of_gt_four H (by omega)
      ⟨kappaH H z.1.1.1, kappaH_mem_exteriorPower H z.1.1.2⟩)
  have hsplit := eulerContrH_kappaH_add H hH z.1.1.1
  rw [hk0, z.2, map_zero, map_zero, add_zero] at hsplit
  exact hsplit.symm

omit [CharZero K] in
lemma eulerContrH_comm_sigmaPolyLoc (hHeven : sigmaPoly K H = H) (x : DeRhamAlg K (PolyLoc H)) :
    eulerContrH H (deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom x) =
      deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom (eulerContrH H x) := by
  have hcoord : ∀ ω : KaehlerDifferential K (PolyLoc H),
      eulerCoordH H (kaehlerMap (sigmaPolyLoc H hHeven).toAlgHom ω) =
        sigmaPolyLoc H hHeven (eulerCoordH H ω) := fun ω => by
    conv_lhs => rw [← (locBasis H).sum_repr ω]
    conv_rhs => rw [← (locBasis H).sum_repr ω]
    simp only [map_sum, kaehlerMap_smul, map_smul, smul_eq_mul, map_mul,
      AlgEquiv.coe_toAlgHom, locBasis_apply, kaehlerMap_D, sigmaPolyLoc_toPolyLoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    fin_cases i <;> simp [← locBasis_apply, eulerCoordH_locBasis]
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, eulerContrH, interiorContraction_algebraMap,
        interiorContraction_algebraMap, map_zero]
  | ι ω =>
    rw [deRhamAlgMap_ι, eulerContrH, interiorContraction_ι, interiorContraction_ι,
        deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom, hcoord ω]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul, eulerContrH, interiorContraction_mul, interiorContraction_mul,
        map_add, map_mul, map_mul, ← eulerContrH, hu, hv, deRhamAlgMap_parity]

end EulerCoreProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsEulerCoreProp.{u} where
  locBasis_apply := fun {_K} _ _ => FptGriffithsSurj.locBasis_apply.{u}
  kaehlerMap_toPolyLoc_polyBasis := fun {_K} _ _ => FptGriffithsSurj.kaehlerMap_toPolyLoc_polyBasis.{u}
  deRhamAlgMap_toPolyLoc_injective := fun {_K} _ _ => FptGriffithsSurj.deRhamAlgMap_toPolyLoc_injective.{u}
  eulerContrH_deRhamAlgMap := fun {_K} _ _ => FptGriffithsSurj.eulerContrH_deRhamAlgMap.{u}
  eulerLieH_deRhamAlgMap := fun {_K} _ _ => FptGriffithsSurj.eulerLieH_deRhamAlgMap.{u}
  deRhamTotalDiff_invH_pow := fun {_K} _ _ => FptGriffithsSurj.deRhamTotalDiff_invH_pow.{u}
  eulerLieH_invH_pow := @FptGriffithsSurj.eulerLieH_invH_pow.{u}
  kappaH_mem_exteriorPower := fun {_K} _ _ => FptGriffithsSurj.kappaH_mem_exteriorPower.{u}
  eulerContrH_kappaH_add := @FptGriffithsSurj.eulerContrH_kappaH_add.{u}
  twistedDiff_kappaH_total := fun {_K} _ _ => FptGriffithsSurj.twistedDiff_kappaH_total.{u}
  twistedDiff_mem_wtNegTwoSub := @FptGriffithsSurj.twistedDiff_mem_wtNegTwoSub.{u}
  eulerContrH_mem_wtNegTwoSub := @FptGriffithsSurj.eulerContrH_mem_wtNegTwoSub.{u}
  kappaH_mem_wtNegTwoSub := @FptGriffithsSurj.kappaH_mem_wtNegTwoSub.{u}
  eulerContrH_twistedDiff_add := @FptGriffithsSurj.eulerContrH_twistedDiff_add.{u}
  eulerContrH_twistedDiff_zero := @FptGriffithsSurj.eulerContrH_twistedDiff_zero.{u}
  exteriorPower_loc_eq_zero_of_gt_four := fun {_K} _ _ => FptGriffithsSurj.exteriorPower_loc_eq_zero_of_gt_four.{u}
  eulerSub_subsingleton_of_ge_four := @FptGriffithsSurj.eulerSub_subsingleton_of_ge_four.{u}
  eulerContrH_comm_sigmaPolyLoc := fun {_K} _ _ => FptGriffithsSurj.eulerContrH_comm_sigmaPolyLoc.{u}
