-- Prove2me | solution 1 for GlobalTheory.RealGeo.PreChar.of_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:22:29.678813+00:00
-- url     : https://prove2.me/submissions/1bbed0a3-edd2-4f27-bbe5-52675ae5aa01

import Mathlib
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RealGeo
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.RealGeo
namespace PreChar
theorem _root_.solution {F : Face D A} (h : R.Char F) : PreChar R :=
  ⟨h.lev, h.grp.red_R, h.grp.red_L, h.grp.record, h.fam, h.models, h.chain, h.thP⟩
end PreChar
end GlobalTheory.RealGeo
