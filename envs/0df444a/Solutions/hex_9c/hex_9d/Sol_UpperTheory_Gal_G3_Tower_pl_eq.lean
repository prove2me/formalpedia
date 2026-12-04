-- Prove2me | solution 1 for UpperTheory.Gal.G3.Tower.pl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:58:47.901576+00:00
-- url     : https://prove2.me/submissions/3e33503f-2268-4ca8-b712-e8d5be02e677

import Definitions.hex_77.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_BcMapFst
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsWtZero
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_f5.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_IsAdmissibleIntegralBasisChangeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh TensorProduct
universe u v
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3
open UpperTheory.Gal.G3.Tower
variable {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) {R : Type} [Field R] (T : Th.{u} B R)
namespace UpperTheory.Gal.G3.Tower
theorem _root_.solution {i j : X.ι} {h : G} (a : X.admitted i j h) : X.pl T i j h = T.pull (X.tr i j h a.1 a.2) (X.tr_q ..) := dif_pos a
end UpperTheory.Gal.G3.Tower
