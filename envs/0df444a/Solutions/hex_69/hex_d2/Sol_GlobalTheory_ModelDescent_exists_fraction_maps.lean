-- Prove2me | solution 1 for GlobalTheory.ModelDescent.exists_fraction_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:52.844036+00:00
-- url     : https://prove2.me/submissions/ed5a6aba-a802-47d2-8ceb-f28c8c7e83e6

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_a5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmConnModelDescends
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.ModelDescent
namespace GlobalTheory.ModelDescent
theorem _root_.solution {V K W L R K' : Type} [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    [IsFractionRing V K] [CommRing W] [IsDomain W] [Field L] [Algebra W L] [IsFractionRing W L] [CommRing R]
    [Field K'] [Algebra R K'] [IsFractionRing R K'] (v : V →+* W) (w : W →+* R) (hw : Function.Injective w)
    (a : K →+* K') (hc : (algebraMap R K').comp (w.comp v) = a.comp (algebraMap V K)) :
    ∃ (b : K →+* L) (i : L →+* K'), (algebraMap W L).comp v = b.comp (algebraMap V K) ∧
      i.comp (algebraMap W L) = (algebraMap R K').comp w ∧ i.comp b = a := by
  have iW : Function.Injective ((algebraMap R K').comp w) := (IsFractionRing.injective R K').comp hw
  let i : L →+* K' := IsFractionRing.lift iW
  have hi : i.comp (algebraMap W L) = (algebraMap R K').comp w :=
    RingHom.ext fun x => IsFractionRing.lift_algebraMap iW x
  have hiV : i.comp ((algebraMap W L).comp v) = a.comp (algebraMap V K) := by
    rw [← RingHom.comp_assoc, hi, ← hc]
    rfl
  have iV : Function.Injective ((algebraMap W L).comp v) := by
    refine Function.Injective.of_comp (f := i) ?_
    rw [← RingHom.coe_comp, hiV]
    exact a.injective.comp (IsFractionRing.injective V K)
  let b : K →+* L := IsFractionRing.lift iV
  have hb : b.comp (algebraMap V K) = (algebraMap W L).comp v :=
    RingHom.ext fun x => IsFractionRing.lift_algebraMap iV x
  refine ⟨b, i, hb.symm, hi, ?_⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors V)
  rw [RingHom.comp_assoc, hb, hiV]
end GlobalTheory.ModelDescent
