-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.genericPushforwardLcc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:25.834596+00:00
-- url     : https://prove2.me/submissions/cae80829-320c-41d6-aeaf-61c4b560432e

import Mathlib
import Definitions.hex_2d.hex_31.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy2
import Definitions.hex_d2.hex_c2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy1
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_95.hex_1f.Thm_WeilConjectures_Etale_exists_splitCover_nbhd
import Theorems.hex_3d.hex_4e.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_of_etale_local
import Theorems.hex_f5.hex_c9.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_pushforward_split
import Theorems.hex_af.hex_d4.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_isFiniteLocallyConstant

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.genericPushforwardLcc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 800000 in

/-- Generic local constancy of finite pushforwards -/
theorem _root_.solution (hrad : RadicialPushforwardHyp.{u})
    (hsep : GenericSepFactorHyp.{u}) : GenericPushforwardLcc.{u} := by
  intro R _ _ p hp Y π _ G hG
  have : p.IsPrime := hp.1.1

  obtain ⟨B0, e, φ, hφ, rfl⟩ := exists_eq_comp_SpecMap π
  let _ : Algebra R B0 := φ.hom.toAlgebra
  have : Module.Finite R B0 := hφ
  let G1 := (smallEtalePullback e.inv).obj G
  have hG1 : IsConstructibleTorsion G1 := isConstructibleTorsion_pullback _ hG

  let B := B0 ⧸ nilradical B0
  have : IsReduced B := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical ⊥)
  let r : Spec (.of B) ⟶ Spec B0 := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))
  have hr : r ≫ Spec.map φ = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← Spec.map_comp]
    rfl
  let G2 := (smallEtalePullback r).obj G1
  have hG2 : IsConstructibleTorsion G2 := isConstructibleTorsion_pullback _ hG1

  let ePush : (smallEtalePushforward (e.hom ≫ Spec.map φ)).obj G ≅
      (smallEtalePushforward (Spec.map (CommRingCat.ofHom (algebraMap R B)))).obj G2 :=
    pushforwardCompIsoIso e (Spec.map φ) G ≪≫
      (smallEtalePushforward (Spec.map φ)).mapIso (unitIsoOfSurjective r
        (surjective_SpecQuotNil B0) G1) ≪≫
      (smallEtalePushforwardComp r (Spec.map φ)).app G2 ≪≫
      eqToIso (by rw [hr])

  obtain ⟨s1, hs1, hG3⟩ := exists_away_isFiniteLocallyConstant R B p hp hG2
  let R1 := Localization.Away s1
  let ψ1 := Spec.map (CommRingCat.ofHom (algebraMap R R1))
  have : IsReduced R1 := by
    have := isReduced_of_isOpenImmersion ψ1
    exact (affine_isReduced_iff _).mp this

  have : IsReduced (R1 ⊗[R] B) := by
    have hpb := isPullback_SpecTensor R R1 B
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (S := R1 ⊗[R] B)
        (Algebra.TensorProduct.includeRight.toRingHom))) :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
    have := isReduced_of_isOpenImmersion (Spec.map (CommRingCat.ofHom (S := R1 ⊗[R] B)
        (Algebra.TensorProduct.includeRight.toRingHom)))
    exact (affine_isReduced_iff _).mp this

  obtain ⟨w, hw⟩ := mem_range_SpecAway (R := R) hs1
  have hwc : w.asIdeal.comap (algebraMap R R1) = p := congrArg PrimeSpectrum.asIdeal hw
  have hwmin := mem_minimalPrimes_of_comap hp w hwc
  have : w.asIdeal.IsPrime := w.2

  obtain ⟨s2, hs2, hlcc⟩ := exists_open_lcc_of_lcc hrad hsep R1 (R1 ⊗[R] B) w.asIdeal hwmin hG3
  let ψ2 := Spec.map (CommRingCat.ofHom (algebraMap R1 (Localization.Away s2)))
  refine ⟨_, ψ2 ≫ ψ1, inferInstance, ?_, ?_⟩
  · obtain ⟨w', hw'⟩ := mem_range_SpecAway (R := R1) (p := w.asIdeal) hs2
    refine ⟨w', ?_⟩
    rw [Scheme.Hom.comp_apply, hw']
    exact hw
  · have h1 := (isFiniteLocallyConstant_iso ((smallEtalePullback ψ2).mapIso
      (pullbackPushforwardSpecTensor R R1 B G2))).mpr hlcc
    have h2 := (isFiniteLocallyConstant_iso ((smallEtalePullbackComp ψ2 ψ1).app _)).mpr h1
    exact (isFiniteLocallyConstant_iso ((smallEtalePullback (ψ2 ≫ ψ1)).mapIso ePush)).mpr h2

end WeilConjectures.TraceFormula.Finiteness
end

end
