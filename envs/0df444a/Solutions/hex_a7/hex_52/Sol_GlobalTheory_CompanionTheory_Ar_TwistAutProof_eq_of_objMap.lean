-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwistAutProof.eq_of_objMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:13:13.052831+00:00
-- url     : https://prove2.me/submissions/766014c3-ad54-4003-95e7-6f77a735697b

import Mathlib
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d5.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistInverseIsoStatement
import Definitions.hex_e1.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistIsoNonemptyStatement
import Definitions.hex_cb.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ObjMapCompStatement
import Definitions.hex_b2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistObjMapFunctorialStatement
import Definitions.hex_06.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistOkAllStatement
import Definitions.hex_55.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliTwistAutomorphismStatement
import Definitions.hex_7d.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliIsReducedStatement
import Definitions.hex_2b.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistAutHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwistAutProof
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.TwistAutProof
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    (Xo : Moduli D l) {S : Scheme.{0}} (s' : S ⟶ Sp (KA l)) (hS : IsReduced S) (o : Obj D l (baseKA l) s')
    (f₁ f₂ : S ⟶ Xo.X) (h₁ : f₁ ≫ Xo.s = s') (h₂ : f₂ ≫ Xo.s = s') (m₁ : ObjMap o Xo.univ f₁)
    (m₂ : ObjMap o Xo.univ f₂) : f₁ = f₂ :=
  (Xo.rep S s' hS o).unique ⟨h₁, ⟨m₁⟩⟩ ⟨h₂, ⟨m₂⟩⟩
end GlobalTheory.CompanionTheory.Ar.TwistAutProof
