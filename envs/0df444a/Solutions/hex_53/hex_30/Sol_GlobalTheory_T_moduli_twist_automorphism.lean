-- Prove2me | solution 1 for GlobalTheory.T.moduli_twist_automorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:12:30.32713+00:00
-- url     : https://prove2.me/submissions/9d327817-d389-4c43-ace4-9955878ba7bd

import Mathlib
import Definitions.hex_25.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliTwistAutomorphism
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_55.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliTwistAutomorphismStatement
import Theorems.hex_c6.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_moduli_twist_phi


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (g : HostAut H) (a : TwIso D g) (h : TwOK Xo.univ g a), ∃ Φ : Xo.X ⟶ Xo.X, Φ ≫ Xo.s = Xo.s ∧ Nonempty (ObjMap (twistObj Xo.univ g a h) Xo.univ Φ) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.moduli_twist_phi | exact GlobalTheory.CompanionTheory.Ar.moduli_twist_phi | (intros; apply GlobalTheory.CompanionTheory.Ar.moduli_twist_phi <;> assumption)
end _root_.GlobalTheory.T
