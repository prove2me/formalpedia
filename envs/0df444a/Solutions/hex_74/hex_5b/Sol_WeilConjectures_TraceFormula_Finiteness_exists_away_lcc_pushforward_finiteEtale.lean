-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_pushforward_finiteEtale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:19:07.410156+00:00
-- url     : https://prove2.me/submissions/409799d5-ddad-48b7-bdc8-9dbf37417375

import Mathlib
import Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
import Definitions.hex_e0.hex_90.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy2
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_af.hex_d4.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_isFiniteLocallyConstant
import Theorems.hex_3d.hex_df.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_isIntegrallyClosed
import Theorems.hex_e4.hex_7f.Thm_WeilConjectures_TraceFormula_Finiteness_lcc_of_away_away

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_pushforward_finiteEtale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 800000 in

/-- Generic local constancy of a finite étale pushforward -/
theorem _root_.solution (K : Type) [Field K] [PerfectField K]
    {B : Type} [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    {Z : Scheme.{0}} (g : Z ⟶ Spec (.of B)) [IsFinite g] [AlgebraicGeometry.Etale g]
    {H : SmallEtaleAbelianSheaf Z} (hH : IsConstructibleTorsion H) :
    ∃ b : B, b ≠ 0 ∧ IsFiniteLocallyConstant ((smallEtalePullback (ιAway b)).obj
      ((smallEtalePushforward g).obj H)) := by
  obtain ⟨b0, hb0, -, hic⟩ := exists_away_isIntegrallyClosed K B
  let R := Localization.Away b0
  have : IsDomain R :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hb0)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers b0) R inferInstance
  obtain ⟨C, e, φ, hφ, hg⟩ := exists_eq_comp_SpecMap g
  letI : Algebra B C := φ.hom.toAlgebra
  have : Module.Finite B C := hφ
  have hEt : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap B C))) := by
    have h : Spec.map φ = e.inv ≫ g := by rw [hg]; simp
    change AlgebraicGeometry.Etale (Spec.map φ)
    rw [h]; infer_instance
  let C' := R ⊗[B] C
  have hpb := isPullback_SpecTensor B R C
  have hEt' : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap R C'))) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) hpb hEt
  have : IsReduced C' := by
    have := WeilConjectures.HigherDirectImage.Curve.isReduced_of_smooth
      (Spec.map (CommRingCat.ofHom (algebraMap R C')))
    exact (affine_isReduced_iff _).mp this
  let H1 := (smallEtalePullback e.inv).obj H
  let H' := (smallEtalePullback (Spec.map (CommRingCat.ofHom (S := C')
    Algebra.TensorProduct.includeRight.toRingHom))).obj H1
  have hH' : IsConstructibleTorsion H' :=
    isConstructibleTorsion_pullback _ (isConstructibleTorsion_pullback _ hH)
  have hbot : (⊥ : Ideal R) ∈ minimalPrimes R := by rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
  obtain ⟨s, hs, hlcc⟩ := exists_away_isFiniteLocallyConstant R C' ⊥ hbot hH'
  have hs0 : s ≠ 0 := fun h ↦ hs (h ▸ Submodule.zero_mem _)
  have hpb' := isPullback_SpecTensor R (Localization.Away s) C'
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R C'))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsFinite (Spec.map (CommRingCat.ofHom (S := Localization.Away s ⊗[R] C')
      Algebra.TensorProduct.includeLeftRingHom)) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hpb' inferInstance
  have : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (S := Localization.Away s ⊗[R] C')
      Algebra.TensorProduct.includeLeftRingHom)) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) hpb' hEt'
  have hP := isFiniteLocallyConstant_pushforward_finiteEtale (Spec.map (CommRingCat.ofHom
    (S := Localization.Away s ⊗[R] C') Algebra.TensorProduct.includeLeftRingHom)) hlcc
  obtain ⟨c, hc, hcF⟩ := lcc_of_away_away hb0 s hs0
  refine ⟨c, hc, hcF _ ?_⟩
  let ePush : (smallEtalePushforward g).obj H ≅
      (smallEtalePushforward (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj H1 :=
    eqToIso (by rw [hg]) ≪≫ pushforwardCompIsoIso e (Spec.map φ) H
  exact (isFiniteLocallyConstant_iso ((smallEtalePullback (ιAway s)).mapIso
    ((smallEtalePullback (ιAway b0)).mapIso ePush ≪≫ pullbackPushforwardSpecTensor B R C H1) ≪≫
      pullbackPushforwardSpecTensor R (Localization.Away s) C' H')).mpr hP

end WeilConjectures.TraceFormula.Finiteness
end

end
