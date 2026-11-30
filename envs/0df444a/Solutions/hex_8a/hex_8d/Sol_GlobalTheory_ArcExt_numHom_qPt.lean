-- Prove2me | solution 1 for GlobalTheory.ArcExt.numHom_qPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:39:42.526475+00:00
-- url     : https://prove2.me/submissions/38dc91b7-1066-4750-bcd5-a8db3bf5e695

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionOverZero
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Theorems.hex_22.hex_15.Thm_GlobalTheory_ArcExt_eX_numHom
import Theorems.hex_fa.hex_d7.Thm_GlobalTheory_ArcExt_numHom_rel
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ArcExt
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F F' : Type} [Field F] [Algebra (FractionRing R) F]
  [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
variable (hB : D.TauBimult) {k : ℕ}
variable {N : NumD F} {N' : NumD F'} (ν : NumOf D F N) (ν' : NumOf D F' N')
  (hJ : ∀ ψ, ν'.J (spMap f ≫ ψ) = ν.J ψ) (hth : ν'.th = ν.th)
namespace GlobalTheory.ArcExt
theorem _root_.solution {p : QkPt D F k} {q : N.QT k} {q' : N'.QT k} (h : ν.QPt p q) (h' : ν'.QPt (qkExt hB f hf p) q') :
    q'.1.1.toAdd = (numHom f hf ν ν' hJ hth).e q.1.1.toAdd ∧ (numHom f hf ν ν' hJ hth).Rel q.1.2 q'.1.2 :=
  ⟨ν'.eX.injective (h'.1.trans (h.1.symm.trans (eX_numHom f hf ν ν' hJ hth _).symm)),
    numHom_rel f hf ν ν' hJ hth h.2 h'.2⟩
end GlobalTheory.ArcExt
