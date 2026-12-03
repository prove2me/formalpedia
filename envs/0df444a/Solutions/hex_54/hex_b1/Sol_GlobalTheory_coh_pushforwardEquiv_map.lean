-- Prove2me | solution 1 for GlobalTheory.coh.pushforwardEquiv_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:06:43.153831+00:00
-- url     : https://prove2.me/submissions/fa9ad3da-9945-4467-a25b-3e97b2f2e521

import Mathlib
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfAcyclic
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Theorems.hex_8f.hex_e1.Thm_GlobalTheory_cohOn_pushforwardEquiv_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X Y : Scheme.{u}} {g : Y ⟶ X}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [Algebra R Γ(Y, ⊤)]
  (hg : ∀ r, g.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) r)
variable [IsAffineHom g] (G : Y.Modules) [G.IsQuasicoherent]
variable {G}
namespace GlobalTheory
namespace coh
theorem _root_.solution {G' : Y.Modules} [G'.IsQuasicoherent] (s : G ⟶ G')
    (n : ℕ) (x : coh ((Scheme.Modules.pushforward g).obj G) n) :
    coh.pushforwardEquiv R hg G' n (cohOn.map R ((Scheme.Modules.pushforward g).map s) ⊤ n x) =
      cohOn.map R s ⊤ n (coh.pushforwardEquiv R hg G n x) :=
  cohOn.pushforwardEquiv_map R hg s ⊤ n x
end coh
end GlobalTheory
