-- Prove2me | solution 1 for GlobalTheory.coh.sigmaEquiv_lof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:56.070692+00:00
-- url     : https://prove2.me/submissions/0022c28c-5723-4f0d-a173-1f50ab27ad8a

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen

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
open DirectSum
variable {X : Scheme.{u}} {κ : Type w} [DecidableEq κ] {F : κ → X.Modules} {c : Cofan F}
  (hc : IsColimit c)
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] (V : X.Opens) (n : ℕ)
variable {V} [Small.{u} κ] [∀ k, (F k).IsQuasicoherent]
variable (F) [HasCoproduct F]
namespace GlobalTheory
namespace coh
theorem _root_.solution {ι : Type} [Finite ι] {U : ι → X.Opens} (hcov : ⨆ i, U i = ⊤)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i)) (k : κ) (x : coh (F k) n) :
    coh.sigmaEquiv F R n hcov hU (DirectSum.lof R κ (fun k => coh (F k) n) k x) =
      cohOn.map R (Sigma.ι F k) ⊤ n x :=
  cohOn.directSumMap_lof (Cofan.mk (∐ F) (Sigma.ι F)) R ⊤ n k x
end coh
end GlobalTheory
