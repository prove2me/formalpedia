-- Prove2me | solution 1 for LateralTheory.E.L_sec_gluePf.typeSheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:00.666593+00:00
-- url     : https://prove2.me/submissions/e43fe278-9ee8-4202-a43f-b98b952fb649

import Definitions.hex_ed.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPf
import Definitions.hex_46.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LSecGluePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_sec_gluePf
namespace LateralTheory.E.L_sec_gluePf
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) :
    Presieve.IsSheaf Scheme.etaleTopology (F.obj ⋙ forget (ModuleCat.{1} (ULift.{1} R))) :=
  (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose Scheme.etaleTopology (forget (ModuleCat.{1} (ULift.{1} R)))).obj F).cond
end LateralTheory.E.L_sec_gluePf
