-- Prove2me | solution 1 for UpperTheory.V.CA.d_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:55:55.984447+00:00
-- url     : https://prove2.me/submissions/36abb0d8-bc69-44e5-965e-1ff776b1850b

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_2d.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsOpenNormalSubgroupKillsOfGroupDetLawIsCont
import Definitions.hex_48.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DKillsPoly
import Definitions.hex_dd.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DkerOfKills
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DClosed
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ec.hex_83.Thm_UpperTheory_V_CA_d_ker
import Theorems.hex_3c.hex_5e.Thm_UpperTheory_V_CA_d_kills_poly
import Theorems.hex_14.hex_d0.Thm_UpperTheory_V_CA_d_toDet
import Theorems.hex_a4.hex_74.Thm_UpperTheory_V_CA_exists_openNormalSubgroup_kills_of_groupDetLaw_isCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
private theorem map_nat {n : ℕ} {A A' G B B' : Type} [CommRing A] [CommRing A'] [Group G] (D : GDet n A G)
    [CommRing B] [CommRing B'] [Algebra A B] [Algebra A' B'] (f : A →+* A') (φ : B →+* B')
    (hφ : ∀ a, φ (algebraMap A B a) = algebraMap A' B' (f a)) (x : MonoidAlgebra B G) :
    (D.map f).D B' (MonoidAlgebra.mapRingHom G φ x) = φ (D.D B x) := by
  letI : Algebra A B' := ((algebraMap A' B').comp f).toAlgebra
  exact D.nat B B' { φ with commutes' := hφ } x
private theorem mapR_comp {A B C G : Type} [CommRing A] [CommRing B] [CommRing C] [Group G]
    (f : A →+* B) (g : B →+* C) (x : MonoidAlgebra A G) :
    MonoidAlgebra.mapRingHom G g (MonoidAlgebra.mapRingHom G f x) = MonoidAlgebra.mapRingHom G (g.comp f) x := by
  ext a; simp
private theorem kills_map {n : ℕ} {A A' G : Type} [CommRing A] [CommRing A'] [Group G] (D : GDet n A G)
    (f : A →+* A') (z : MonoidAlgebra A G) (hz : D.Kills z) :
    (D.map f).Kills (MonoidAlgebra.mapRingHom G f z) := by
  intro B _ _ h
  letI : Algebra A B := ((algebraMap A' B).comp f).toAlgebra
  rw [mapR_comp]
  exact hz B h
end

set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
namespace UpperTheory.V.CA
theorem _root_.solution :
    ∀ {n : ℕ} {A G : Type} [CommRing A] [Group G] (D : GDet n A G) [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (I : Ideal A) [IsHausdorff I A], D.IsCont I → ∀ Z : Set (MonoidAlgebra A G), (∀ z ∈ Z, D.Kills z) → ∀ y ∈ closureIdeal I Z, D.Kills y := by
  intro n A G _ _ D _ _ _ _ I _ hD Z hZ y hy
  have key : ∀ N : ℕ, (D.map (Ideal.Quotient.mk (I ^ N))).Kills
      (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk (I ^ N)) y) := by
    intro N
    obtain ⟨H, hH⟩ := exists_openNormalSubgroup_kills_of_groupDetLaw_isCont D I hD N
    have hiff : ∀ x, x ∈ (D.map (Ideal.Quotient.mk (I ^ N))).toDet.ker ↔
        (D.map (Ideal.Quotient.mk (I ^ N))).Kills x := fun x =>
      (d_ker _ x).1.trans (d_toDet _ x).2.2.2
    have hy' := (TwoSidedIdeal.mem_iInf _).1 ((TwoSidedIdeal.mem_iInf _).1 hy N) H
    have hle : TwoSidedIdeal.span
        (Z ∪ {z | ∃ a ∈ I ^ N, z = MonoidAlgebra.single 1 a} ∪ {z | ∃ h ∈ H, z = MonoidAlgebra.single h 1 - 1}) ≤
        TwoSidedIdeal.comap (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk (I ^ N)))
          (D.map (Ideal.Quotient.mk (I ^ N))).toDet.ker := by
      rw [TwoSidedIdeal.span_le]
      rintro z ((hz | ⟨a, ha, rfl⟩) | ⟨h, hh, rfl⟩)
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, hiff]
        exact kills_map D _ z (hZ z hz)
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, MonoidAlgebra.mapRingHom_single,
          Ideal.Quotient.eq_zero_iff_mem.2 ha, MonoidAlgebra.single_zero]
        exact TwoSidedIdeal.zero_mem _
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, hiff, map_sub, map_one, MonoidAlgebra.mapRingHom_single,
          map_one]
        exact hH h hh
    exact (hiff _).1 ((TwoSidedIdeal.mem_comap _).1 (hle hy'))
  have key2 : ∀ (k : ℕ) (h : MonoidAlgebra (MvPolynomial (Fin k) A) G),
      D.D (MvPolynomial (Fin k) A)
        (1 + h * MonoidAlgebra.mapRingHom G (algebraMap A (MvPolynomial (Fin k) A)) y) = 1 := by
    intro k h
    rw [← sub_eq_zero]
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [MvPolynomial.coeff_zero]
    refine IsHausdorff.haus (inferInstance : IsHausdorff I A) _ fun N => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, ← MvPolynomial.coeff_map,
      map_sub, map_one]
    have h1 := map_nat D (Ideal.Quotient.mk (I ^ N))
      (MvPolynomial.map (σ := Fin k) (Ideal.Quotient.mk (I ^ N))) (fun a => by simp)
      (1 + h * MonoidAlgebra.mapRingHom G (algebraMap A (MvPolynomial (Fin k) A)) y)
    have h2 := key N (MvPolynomial (Fin k) (A ⧸ I ^ N))
      (MonoidAlgebra.mapRingHom G (MvPolynomial.map (σ := Fin k) (Ideal.Quotient.mk (I ^ N))) h)
    have h3 : (MvPolynomial.map (σ := Fin k) (Ideal.Quotient.mk (I ^ N))).comp
        (algebraMap A (MvPolynomial (Fin k) A)) =
        (algebraMap (A ⧸ I ^ N) (MvPolynomial (Fin k) (A ⧸ I ^ N))).comp (Ideal.Quotient.mk (I ^ N)) :=
      RingHom.ext fun a => by simp
    rw [map_add, map_one, map_mul, mapR_comp, h3, ← mapR_comp, h2] at h1
    rw [← h1, sub_self, MvPolynomial.coeff_zero]
  refine (d_toDet D y).2.2.2.1 (d_kills_poly D.toDet y Set.univ Submodule.span_univ fun k h _ => ?_)
  change D.D _ (ofT A G _ _) = 1
  rw [map_add, map_one, map_mul, ofT_tmul, one_smul]
  exact key2 k _
end UpperTheory.V.CA
