-- Prove2me | solution 1 for GlobalTheory.PlaceIdem.exists_isPlIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:40:44.539151+00:00
-- url     : https://prove2.me/submissions/61fb163a-41bd-4a9b-8b06-4a926008da1f

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Theorems.hex_a5.hex_ef.Thm_GlobalTheory_PlaceIdem_single_same
import Theorems.hex_a1.hex_47.Thm_GlobalTheory_PlaceIdem_single_ne
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_PlaceIdem_adele_ext
import Theorems.hex_75.hex_32.Thm_GlobalTheory_PlaceIdem_mul_ap
import Theorems.hex_f4.hex_f7.Thm_GlobalTheory_PlaceIdem_single_mul_inv
import Theorems.hex_e3.hex_41.Thm_GlobalTheory_PlaceIdem_eq_zero_of_val
import Theorems.hex_a7.hex_60.Thm_GlobalTheory_PlaceIdem_single_dichotomy
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_PlaceIdem_parts_inj
import Theorems.hex_bf.hex_b3.Thm_GlobalTheory_PlaceIdem_parts_surj
import Theorems.hex_ec.hex_c2.Thm_GlobalTheory_PlaceIdem_finPart_cA
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_05.hex_b4.Thm_GlobalTheory_PlaceIdem_sig_sig
import Theorems.hex_91.hex_4a.Thm_GlobalTheory_PlaceIdem_sig_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceIdem
set_option maxHeartbeats 1600000
namespace GlobalTheory.PlaceIdem
theorem _root_.solution : ∀ (D : D7) (ι : (Af D.host.F ⊗[D.host.F] D.host.E) ≃+* FiniteAdeleRing (𝓞 D.host.E) D.host.E), (∀ x : D.host.E, ι ((1 : Af D.host.F) ⊗ₜ[D.host.F] x) = algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) x) → (∀ y, y ∈ intAE D ↔ ∀ P : HeightOneSpectrum (𝓞 D.host.E), Valued.v (ι y P) ≤ 1) → (∀ (a : Af D.host.F) (k : D.host.F) (P : HeightOneSpectrum (𝓞 D.host.E)) (n : ℕ), Valued.v (a (P.under (𝓞 D.host.F)) - algebraMap D.host.F _ k) ≤ WithZero.exp (-(n : ℤ)) → Valued.v (ι (a ⊗ₜ[D.host.F] (1 : D.host.E)) P - algebraMap D.host.E _ (algebraMap D.host.F D.host.E k)) ≤ WithZero.exp (-(n : ℤ))) → (∀ P : HeightOneSpectrum (𝓞 D.host.E), ∃ e : AE D, IsPlIdem D e P ∧ infPart D e = 0 ∧ ι (finPart D e) P = 1 ∧ ∀ P' : HeightOneSpectrum (𝓞 D.host.E), P' ≠ P → ι (finPart D e) P' = 0) := by
  intro D ι hι hint happ P
  let σ : D.host.E ≃ₐ[D.host.F] D.host.E := AlgEquiv.ofBijective D.sp.cm.sig (AlgHom.bijective _)
  have hσ : σ ≠ 1 := by
    intro h
    have h1 : Module.finrank D.host.F D.host.E = 1 := by
      refine (Algebra.finrank_eq_one_iff_bijective_algebraMap).2 ⟨(algebraMap D.host.F D.host.E).injective, fun a => ?_⟩
      exact (D.sp.cm.fixed a).1 (congrArg (fun f : D.host.E ≃ₐ[D.host.F] D.host.E => f a) h)
    have h2 := D.sp.cm.deg2
    omega
  let s := sigR (Af D.host.F) D.sp.cm.sig
  let c : Af D.host.E →+* Af D.host.E := (ι.toRingHom.comp s).comp ι.symm.toRingHom
  have hc : ∀ z, c (ι z) = ι (s z) := fun z => by
    change ι (s (ι.symm (ι z))) = _
    rw [ι.symm_apply_apply]
  let v := P.under (𝓞 D.host.F)
  let α : Af D.host.F := singleV D.host.F v 1
  have hd := single_dichotomy σ D.sp.cm.deg2 hσ (fun x => star_star x) c
    (fun a => by
      obtain ⟨z, rfl⟩ := ι.surjective a
      rw [hc, hc, sig_sig])
    (fun x => by
      rw [← hι, ← hι, hc]
      rfl)
    (fun a ha => by
      obtain ⟨z, rfl⟩ := ι.surjective a
      rw [hc]
      exact (hint _).1 (sig_mem D ((hint z).2 ha)))
    P (ι (α ⊗ₜ[D.host.F] (1 : D.host.E)))
    (by
      rw [hc]
      congr 1
      change α ⊗ₜ[D.host.F] D.sp.cm.sig 1 = _
      rw [map_one])
    (fun Q hQ => by
      refine sub_eq_zero.1 (eq_zero_of_val Q _ fun n => ?_)
      have := happ α 1 Q n (by
        rw [map_one, hQ, single_same, sub_self, map_zero]
        exact zero_le)
      rwa [map_one, map_one] at this)
    (fun Q hQ => by
      refine eq_zero_of_val Q _ fun n => ?_
      have := happ α 0 Q n (by
        rw [map_zero, single_ne hQ, sub_self, map_zero]
        exact zero_le)
      rwa [map_zero, map_zero, sub_zero] at this)
  obtain ⟨e, he1, he2⟩ := parts_surj D 0 (ι.symm (singleV D.host.E P 1))
  have he3 : ι (finPart D e) = singleV D.host.E P 1 := by rw [he2, ι.apply_symm_apply]
  have hε1 : infPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 α)) = 0 :=
    TensorProduct.zero_tmul _ _
  have hε2 : finPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 α)) = α ⊗ₜ[D.host.F] (1 : D.host.E) := rfl
  refine ⟨e, ⟨?_, ⟨v, pairA D.host.F 0 α, ⟨α, rfl, single_same v, fun v' h => single_ne h⟩, ?_⟩, fun x hx => ?_⟩, he1,
    by rw [he3, single_same], fun P' h => by rw [he3, single_ne h]⟩
  · refine parts_inj D _ _ (by rw [RingHom.map_mul, he1, mul_zero]) (ι.injective ?_)
    rw [RingHom.map_mul, map_mul, he3]
    refine adele_ext fun R => ?_
    by_cases hR : R = P
    · rw [hR, mul_ap, single_same, one_mul]
    · rw [mul_ap, single_ne hR, zero_mul]
  · rcases hd with ⟨h1, h2⟩ | h
    · refine Or.inl ⟨parts_inj D _ _ ?_ (ι.injective ?_), parts_inj D _ _ ?_ (ι.injective ?_)⟩
      · rw [RingHom.map_mul, he1, zero_mul, RingHom.map_zero]
      · rw [RingHom.map_mul, map_mul, finPart_cA, ← hc, he3, h1, RingHom.map_zero, map_zero]
      · rw [RingHom.map_add, infPart_cA, he1, RingHom.map_zero, add_zero, hε1]
      · rw [RingHom.map_add, map_add, finPart_cA, ← hc, he3, h2, hε2]
    · exact Or.inr (parts_inj D _ _ (by rw [he1, hε1]) (ι.injective (by rw [he3, hε2, h])))
  · have h1 : finPart D (incA D ((x : D.host.E)⁻¹)) = (1 : Af D.host.F) ⊗ₜ[D.host.F] ((x : D.host.E)⁻¹) := rfl
    rw [hint, RingHom.map_mul, map_mul, he3, h1, hι, single_mul_inv P hx, not_not]
end GlobalTheory.PlaceIdem
