-- Prove2me | solution 1 for Formalism.MainNotions.N.K.act_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:40:08.332251+00:00
-- url     : https://prove2.me/submissions/84eb8c42-c966-4fcf-ba92-1005c75419d2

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
  {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.N.K
theorem _root_.solution (ρ : A →ₐ[O] Matrix n n O) (h1 : Fintype.card n = 1) (x : A) (m : LatQ O n ρ.toRingHom) :
    x • m = (ρ x).trace • m := by
  obtain ⟨i0, hi0⟩ := Fintype.card_eq_one_iff.1 h1
  funext i
  rw [latQ_act]
  change _ = (ρ x).trace • (m i : KO O)
  have hu : ∀ j : n, j = i := fun j => (hi0 j).trans (hi0 i).symm
  rw [Finset.sum_eq_single i (fun b _ hb => absurd (hu b) hb) (by simp), Matrix.trace,
    Finset.sum_eq_single i (fun b _ hb => absurd (hu b) hb) (by simp)]
  rfl
end Formalism.MainNotions.N.K
