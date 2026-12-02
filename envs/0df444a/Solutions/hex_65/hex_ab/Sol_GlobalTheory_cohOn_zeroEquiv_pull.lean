-- Prove2me | solution 1 for GlobalTheory.cohOn.zeroEquiv_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:57.439141+00:00
-- url     : https://prove2.me/submissions/15670f20-480e-4061-b221-b319cedd681f

import Mathlib
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfAcyclic
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Theorems.hex_c4.hex_35.Thm_GlobalTheory_SheafPull_equivZero_pull
import Theorems.hex_a0.hex_ff.Thm_P2M_GlobalTheory_cohOn_toH__pull_eaeb17a43a22
import Theorems.hex_d9.hex_f2.Thm_P2M_GlobalTheory_cohOn_to__zeroEquiv_e3a9394c2519
import Theorems.hex_e1.hex_6b.Thm_P2M_GlobalTheory_sectionsOn_to__mapOver_3feea3d5df06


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
variable {F F' : X.Modules} {G G' : Y.Modules}
variable {R : Type v} [CommRing R] [Algebra R Γ(X, ⊤)] {S : Type t} [CommRing S]
  [Algebra S Γ(Y, ⊤)] {σ : R →+* S}
  (hσ : ∀ r, g.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap S Γ(Y, ⊤) (σ r))
variable (φ : F ⟶ (Scheme.Modules.pushforward g).obj G) {V V' : X.Opens} {W W' : Y.Opens} {n : ℕ}
namespace GlobalTheory
namespace cohOn
theorem _root_.solution (h : W ≤ g ⁻¹ᵁ V) (x : cohOn F V 0) :
    cohOn.zeroEquiv S G W (cohOn.pull hσ φ h 0 x) =
      sectionsOn.res S G h (sectionsOn.mapOver hσ φ V (cohOn.zeroEquiv R F V x)) := by
  apply (sectionsOn.toΓ G W).injective
  rw [cohOn.toΓ_zeroEquiv, cohOn.toH'_pull, sectionsOn.toΓ_res, sectionsOn.toΓ_mapOver,
    cohOn.toΓ_zeroEquiv]
  exact SheafPull.equivZero_pull g.base (toAbSheafPush φ) (homOfLE h) _
end cohOn
end GlobalTheory
