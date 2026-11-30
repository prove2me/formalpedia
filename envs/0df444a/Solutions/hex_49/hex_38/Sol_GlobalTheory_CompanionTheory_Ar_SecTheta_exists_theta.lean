-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:30.654324+00:00
-- url     : https://prove2.me/submissions/9606d363-6d6f-4f42-a88b-961deee8ab8e

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_chart
import Theorems.hex_85.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_quot_eq
import Theorems.hex_bf.hex_d7.Thm_GlobalTheory_SectionTheta_quot_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
variable (u : HolUnif A L g)
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution (hL : L.IsLB) {N : ℕ} (s : LB.Sec (Out.powOver A L ⊤ N)) :
    ∃ Θ : (Fin g → ℂ) → ℂ, ∀ z j, ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j →
      Θ z = valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (s.f j) / ∏ k, u.fr (j k) z := by
  choose c hc using fun z => exists_chart (L := L) hL N (u.ex z)
  exact ⟨fun z => valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U (c z)) (s.f (c z)) /
    ∏ k, u.fr (c z k) z, fun z j hj => quot_eq u s z _ _ (hc z) hj⟩
end GlobalTheory.CompanionTheory.Ar.SecTheta
