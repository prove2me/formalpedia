-- Prove2me | solution 3 for Formalism.MainNotions.Gaps.EtaleWeightGaps.heights_reQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:57:45.337985+00:00
-- url     : https://prove2.me/submissions/5b9cce60-1d77-4e1f-b034-9cba13dc0f44

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_98.hex_c1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyQuotientBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G0 : GlobalFamilyData X ka wL wF) (rq : ℕ) (th : Fin rq → B.Mlat j ka)
variable {G0} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G0 la)
theorem solution (Qf : ∀ la, LocalPointData G0 la) (Gc PH Prw Pet : ℝ) :
    Heights (fun la => (Qf la).reQ rq th) Gc PH Prw Pet ↔ Heights Qf Gc PH Prw Pet := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Heights; try unfold reQ; try unfold Prw; first | tauto | simp_all | grind | aesop)
