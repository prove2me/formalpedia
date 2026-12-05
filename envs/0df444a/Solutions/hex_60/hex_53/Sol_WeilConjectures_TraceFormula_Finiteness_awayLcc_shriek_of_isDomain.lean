-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek_of_isDomain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:34:59.195755+00:00
-- url     : https://prove2.me/submissions/c3ffc728-0ea2-4c81-be70-417c9d6de6ca

import Mathlib
import Definitions.hex_4a.hex_dc.Def_WeilConjectures_Etale_BaseChangeEtaleHeavy
import Definitions.hex_15.hex_16.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy2
import Theorems.hex_4a.hex_11.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_shriek
import Theorems.hex_3d.hex_df.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_isIntegrallyClosed
import Theorems.hex_e4.hex_7f.Thm_WeilConjectures_TraceFormula_Finiteness_lcc_of_away_away

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek_of_isDomain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1600000 in

/-- Generic constancy for an extension by zero over a domain -/
theorem _root_.solution (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A)
    [IsClosedImmersion i0] [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)]
    (n : ℕ) (hn : IsUnit (n : A)) (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme)
    (hL : IsFiniteLocallyConstant L) (hnL : n • 𝟙 L = 0) :
    AwayLcc ((shriek (jCompl i0)).obj L) := by
  obtain ⟨a0, ha0, -, hic⟩ := exists_away_isIntegrallyClosed K A
  let B := Localization.Away a0
  have : IsDomain B :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  have : Algebra.FiniteType K B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A B)
  let bc := P1.bcMap A B
  let i0' := pullback.snd i0 bc
  have hP : IsPullback (pullback.fst i0 bc) (i0' ≫ P1.π B) (i0 ≫ P1.π A)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    (IsPullback.of_hasPullback i0 bc).paste_vert (P1.isPullback_bcMap A B)
  have : IsFinite (i0' ≫ P1.π B) := MorphismProperty.of_isPullback (P := @IsFinite) hP inferInstance
  have : AlgebraicGeometry.Etale (i0' ≫ P1.π B) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) hP inferInstance

  have hr : Set.range (jCompl i0') = Set.range (pullback.snd (jCompl i0) bc) := by
    ext x
    have hx : x ∈ Set.range (jCompl i0') ↔ x ∉ Set.range i0' := by
      rw [Scheme.Opens.range_ι]; rfl
    rw [hx]
    constructor
    · intro h
      exact (cover_bc i0 bc x).resolve_right h
    · rintro h ⟨z, rfl⟩
      obtain ⟨u, hu⟩ := h
      obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd (jCompl i0) bc)
        (g := pullback.snd i0 bc) (x := u) (y := z) hu
      exact IsEmpty.false p
  let e := IsOpenImmersion.isoOfRangeEq (jCompl i0') (pullback.snd (jCompl i0) bc) hr
  have he : e.hom ≫ pullback.snd (jCompl i0) bc = jCompl i0' :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let N := (smallEtalePullback (pullback.fst (jCompl i0) bc)).obj L
  let L' := (smallEtalePullback e.hom).obj N
  have hL' : IsFiniteLocallyConstant L' :=
    isFiniteLocallyConstant_pullback _ (isFiniteLocallyConstant_pullback _ hL)
  have hnL' : n • 𝟙 L' = 0 := P1Vanish.nsmul_id_pullback _ (P1Vanish.nsmul_id_pullback _ hnL)
  have hn' : IsUnit (n : B) := by simpa using hn.map (algebraMap A B)
  obtain ⟨b, hb, hB⟩ := awayLcc_shriek i0' n hNF hRS K hn' L' hL' hnL'

  have eL : (shriek e.hom).obj L' ≅ N :=
    (shriekIsoPullbackInv e).app L' ≪≫ ((smallEtalePullbackComp e.inv e.hom).app N).symm ≪≫
      (pullbackEqIso e.inv_hom_id).app N ≪≫ (smallEtalePullbackId _).app N
  have eS : (shriek (jCompl i0')).obj L' ≅ (smallEtalePullback bc).obj ((shriek (jCompl i0)).obj L) :=
    (shriekEqIso he.symm).app L' ≪≫ (shriekCompIso e.hom _).app L' ≪≫
      (shriek (pullback.snd (jCompl i0) bc)).mapIso eL ≪≫
        ((shriekBaseChangeIso (jCompl i0) bc).app L).symm
  obtain ⟨c, hc, hcF⟩ := lcc_of_away_away ha0 b hb
  refine ⟨c, hc, fun q ↦ hcF _ ?_⟩
  refine (isFiniteLocallyConstant_iso ((smallEtalePullback (ιAway b)).mapIso
    ((higherDirectImage (P1.π B) q).mapIso eS ≪≫
      (asIso (higherDirectImageBaseChange (P1.isPullback_bcMap A B) q _)).symm))).mp (hB q)

end WeilConjectures.TraceFormula.Finiteness
end

end
