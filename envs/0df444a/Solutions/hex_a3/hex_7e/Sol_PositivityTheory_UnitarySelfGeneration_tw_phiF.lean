-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.tw_phiF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:44:55.979126+00:00
-- url     : https://prove2.me/submissions/de251259-1da1-47de-9a66-887fad98bbad

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_c9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwoModelsCommonCoverCompare
import Definitions.hex_4d.hex_89.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwPhiF
import Theorems.hex_18.hex_df.Thm_PositivityTheory_UnitarySelfGeneration_pf_iso
import Theorems.hex_49.hex_64.Thm_PositivityTheory_UnitarySelfGeneration_tm_cancel
import Theorems.hex_67.hex_12.Thm_PositivityTheory_UnitarySelfGeneration_tm_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (oF : Obj D l (baseKA l) (pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s)) (m0 : ObjMap oF Xo.univ (pullback.fst _ _)) (g : HostAut H) (Φ : Xo.X ≅ Xo.X) (n : SABMap (twistSAB Xo.univ.t g) Xo.univ.t Φ.hom), Φ.hom ≫ Xo.s = Xo.s → ∃ (ΦF : Xo.XF c ≅ Xo.XF c) (ν : SABMap (twistSAB oF.t g) oF.t ΦF.hom), ΦF.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ.hom ∧ ΦF.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧ ν.φ ≫ m0.toSABMap.φ = (twistMap m0.toSABMap g).φ ≫ n.φ := by
  intro E _ _ _ H D l Xo c oF m0 g Φ n hΦ
  obtain ⟨ΦF, e1, e2⟩ := pf_iso Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) Φ hΦ
  obtain ⟨n1, k1⟩ := tm_comp (twistMap m0.toSABMap g) n
  obtain ⟨ν, k2⟩ := tm_cancel m0.toSABMap n1 ΦF.hom e1
  exact ⟨ΦF, ν, e1, e2, k2.trans k1⟩
end PositivityTheory.UnitarySelfGeneration
