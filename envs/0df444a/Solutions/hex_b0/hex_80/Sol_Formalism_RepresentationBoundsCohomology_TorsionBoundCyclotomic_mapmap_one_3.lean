-- Prove2me | solution 3 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mapmap_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:55:07.840456+00:00
-- url     : https://prove2.me/submissions/4e1f8212-6449-4326-871c-422d7508cf96

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
theorem solution {As AA WC : Type} [CommRing As] [CommRing AA] [CommRing WC] (jA : As →+* AA)
    (ι : AA →+* WC) {r : ℕ} : (((1 : Matrix (Fin r) (Fin r) As)).map jA).map ι = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
