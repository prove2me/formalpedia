-- Prove2me | solution 1 for Formalism.MainNotions.N.K.gam_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:49:09.246545+00:00
-- url     : https://prove2.me/submissions/d6b31ffe-b327-43e4-ab5d-5a0d504ba3e2

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Theorems.hex_ba.hex_7f.Thm_Formalism_MainNotions_N_K_latQ_act
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n] {T' G : Type} [CommRing T'] [Algebra T' A] [Group G]
namespace Formalism.MainNotions.N.K
theorem _root_.solution (ρ : A →ₐ[O] Matrix n n O) (e₁ : A) (w : n → O) (b : FirstSummandSubmodule O e₁) (m : LatQ O n ρ.toRingHom) :
    gamM ρ (piM ρ e₁ w b) m = lamM ρ w ((FirstSummandSubmodule O e₁).subtype b • m) := by
  show ∑ a, (Matrix.vecMul w (ρ (b : A))) a • (m a : KO O) = ∑ i, w i • (((b : A) • m) i : KO O)
  simp only [latQ_act, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
end Formalism.MainNotions.N.K
