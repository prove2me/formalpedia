-- Prove2me | solution 1 for LateralTheory.E.LeafSHSysPf.LeafSHSys_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:33:47.853494+00:00
-- url     : https://prove2.me/submissions/01f20b74-8256-4d71-8c95-f14d4ed867c2

import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSysPf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBStalkPf
attribute [instance] NSys.cat NSys.filt
namespace LateralTheory.E.LeafSHSysPf
theorem _root_.solution (hN : LeafNSys) (hA : LeafSHofCof) : LeafSHSys := by
  intro B U x
  obtain ⟨S⟩ := hN U x
  exact ⟨{
    J := S.J
    D := S.D
    V := S.V
    a := S.a
    e := S.e
    tr := fun g => S.tr g
    tr_a := fun g => S.tr_a g
    tr_spec := fun g => S.tr_spec g
    hx := S.hx
    c := S.c
    hc := S.hc
    sh := hA S.D S.c S.hc S.cof
    t := S.t
    ht := S.ht }⟩
end LateralTheory.E.LeafSHSysPf
