-- Prove2me | solution 1 for P2M_GlobalTheory_cohOn_pull___e7001f6300cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:23:28.335434+00:00
-- url     : https://prove2.me/submissions/f3d86c55-7ef9-4ec9-b7b2-7adf50ac16d6

import Mathlib
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfAcyclic
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Theorems.hex_a2.hex_f3.Thm_P2M_GlobalTheory_SheafPull_pull___faf0931667c4
import Theorems.hex_a0.hex_ff.Thm_P2M_GlobalTheory_cohOn_toH__pull_eaeb17a43a22
import Theorems.hex_ef.hex_d4.Thm_P2M_GlobalTheory_cohOn_toH____d75aa9ddc42b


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
theorem _root_.solution {A : ShortComplex X.Modules} {B : ShortComplex Y.Modules}
    (hA : A.ShortExact) (hB : B.ShortExact) (ψ : A ⟶ B.map (Scheme.Modules.pushforward g))
    (h : W ≤ g ⁻¹ᵁ V) (x : cohOn A.X₃ V n) :
    cohOn.pull hσ (G := B.X₁) ψ.τ₁ h (n + 1) (cohOn.δ R hA V n x) =
      cohOn.δ S hB W n (cohOn.pull hσ (G := B.X₃) ψ.τ₃ h n x) := by
  apply (cohOn.toH' B.X₁ W (n + 1)).injective
  refine (cohOn.toH'_pull hσ (G := B.X₁) ψ.τ₁ h _).trans (Eq.trans ?_ (cohOn.toH'_δ S hB W n _).symm)
  exact SheafPull.pull_δ g.base n (shortExact_toAbSheaf hA) (shortExact_toAbSheaf hB)
    ((toAbSheaf X).mapShortComplex.map ψ) (homOfLE h) (cohOn.toH' A.X₃ V n x)
end cohOn
end GlobalTheory
