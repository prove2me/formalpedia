-- Prove2me | solution 3 for Formalism.L2.Pj.tiedW_up
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:46:04.769369+00:00
-- url     : https://prove2.me/submissions/5bd8c99e-1030-4fb0-95bc-0910402658c8

import Definitions.hex_58.hex_cb.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegralExtensionOfRegR1
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_fd.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_XPlusWireT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ} (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) {ka wL wF : WeightFamilies.Wt D j}
variable {X} (G : GlobalFamilyData X ka wL wF)
theorem solution (S : Scal B) (Gc Prw : ℝ) : (gd2Xplus G E hM).TiedW S Gc Prw ↔ G.TiedW S Gc Prw := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold gd2Xplus; try unfold TiedW; try unfold Prw; first | tauto | simp_all | grind | aesop)
