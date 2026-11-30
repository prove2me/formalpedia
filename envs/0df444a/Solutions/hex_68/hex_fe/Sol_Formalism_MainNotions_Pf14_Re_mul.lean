-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.Re_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:46:22.918999+00:00
-- url     : https://prove2.me/submissions/ffd424a1-e35b-4514-b57d-02c3934d9320

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_2b.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeMulOfWeightSum
import Theorems.hex_bb.hex_d6.Thm_Formalism_MainNotions_Pf14_Ar_add
import Theorems.hex_62.hex_bd.Thm_Formalism_MainNotions_Pf14_scale_scale
import Theorems.hex_39.hex_f8.Thm_Formalism_MainNotions_Pf14_toV_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' m : ℕ}
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hM : tableLineDegreeFive.LevelPrimesProviso D) (p : ℕ) (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O)
    (hw : algebraMap O Kf w ≠ 0) (r : ℕ)
    {lam mu nu : Fin n' → Fin (m + 1) → ℤ} (hnu : nu = lam + mu)
    (h1 : IsDominant lam) (h2 : IsDominant mu) (e : Edge W Qq (m + 1)) (a b : ℤ)
    {x : Vsp Kf lam} {y : Vsp Kf mu} {z : Vsp Kf nu}
    (hz : (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = x * y)
    (hx : x ∈ scale (algebraMap O Kf w ^ a) (Re p ι σ w r lam e))
    (hy : y ∈ scale (algebraMap O Kf w ^ b) (Re p ι σ w r mu e)) :
    z ∈ scale (algebraMap O Kf w ^ (a + b)) (Re p ι σ w r nu e) := by
  subst hnu
  unfold Re HLe at hx hy ⊢
  rw [scale_scale] at hx hy ⊢
  have hz' := toV_mul D hM rfl h1 h2 _ _ _ hz hx hy
  convert hz' using 2
  rw [Ar_add, ← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw]
  congr 1
  ring
end Formalism.MainNotions.Pf14
