-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.isEigFrame_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:36.376257+00:00
-- url     : https://prove2.me/submissions/751d5d13-2e39-4499-9238-c42654d275d2

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
import Theorems.hex_c3.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_isComb_iff
import Theorems.hex_0a.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_isEigVec_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} {R : Type} [CommRing R]
variable {O : Type} [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
theorem _root_.solution (h : IsGrpPullback G' G f φ) (act' : OAct O G') (act : OAct O G)
    (hact : ∀ a, (act'.act a).left ≫ φ = φ ≫ (act.act a).left) (y : Sp R ⟶ S') (τ : O →+* R) {n : ℕ}
    (v : Fin n → (epsAt y ⟶ G')) :
    IsEigFrame act (y ≫ f) τ (fun i => tanMap h y (v i)) ↔ IsEigFrame act' y τ v := by
  unfold IsEigFrame
  refine and_congr (forall_congr' fun i => isEigVec_iff h act' act hact y τ (v i)) ?_
  constructor
  · intro H w hw
    obtain ⟨c, hc, hu⟩ := H (tanMap h y w) ((isEigVec_iff h act' act hact y τ w).2 hw)
    exact ⟨c, (isComb_iff h y c v w).1 hc, fun c' hc' => hu c' ((isComb_iff h y c' v w).2 hc')⟩
  · intro H w hw
    obtain ⟨w', rfl⟩ := tanMap_surjective h y w
    obtain ⟨c, hc, hu⟩ := H w' ((isEigVec_iff h act' act hact y τ w').1 hw)
    exact ⟨c, (isComb_iff h y c v w').2 hc, fun c' hc' => hu c' ((isComb_iff h y c' v w').1 hc')⟩
end GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
