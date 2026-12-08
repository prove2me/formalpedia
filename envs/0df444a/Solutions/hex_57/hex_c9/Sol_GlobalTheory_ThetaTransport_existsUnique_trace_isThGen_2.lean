-- Prove2me | solution 2 for GlobalTheory.ThetaTransport.existsUnique_trace_isThGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:02:43.921269+00:00
-- url     : https://prove2.me/submissions/9cf757c5-1e62-4e90-a5ab-a346e71f0102

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Theorems.hex_86.hex_c5.Thm_GlobalTheory_ThetaTransport_existsUnique_trace
import Theorems.hex_11.hex_5a.Thm_GlobalTheory_ThetaTransport_isThGen_iff
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
open GlobalTheory.CechPic GlobalTheory.HeckePoint GlobalTheory.HeckeCompare GlobalTheory.HeckePointLaw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l}
variable {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] {x x' : Sp Ω ⟶ Xo.X}
  {C : Subgroup (Over.mk x ⟶ Xo.univ.t.G)} {Ψ : Gx x ⟶ Gx x'}
namespace GlobalTheory.ThetaTransport
theorem _root_.solution [Algebra c.F Ω] (h : IsSplitOff l P p) (hx : x ≫ Xo.s = sOf c Ω)
    (hC : Xo.univ.t.HeckeKer (Over.mk x) Dw P p i C) (hΨ : IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori.IsHeckeIsog p C Ψ) {s : LB.Sec (PPx x)}
    (hs : IsThGen x s) : (∃! s', IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ p s s') ∧
      ∀ s', IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ p s s' → IsThGen x' s' :=
  ⟨(existsUnique_trace h hC hΨ s).1, fun s' hs' => (isThGen_iff (hΨ.1.trans hx) s').2 fun h0 =>
    (isThGen_iff hx s).1 hs ((existsUnique_trace h hC hΨ s).2 s' hs' h0)⟩
end GlobalTheory.ThetaTransport
