-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nC_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:59:58.597562+00:00
-- url     : https://prove2.me/submissions/a1a6225f-2273-4122-bac1-76c22b4bf023

import Definitions.hex_24.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CoupledSumOfEntries
import Definitions.hex_33.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkEsymmSmul
import Theorems.hex_fd.hex_0b.Thm_Formalism_InvariantFactorPaths_G7_gauss_elementary_symmetric
import Theorems.hex_c6.hex_3e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_beFam_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hp : (p : X.G.Kf) ≠ 0) (v : X.Pl) (i l : ℕ) :
    (nC X v i l : X.G.Kf) = (p : X.G.Kf) ^ (2 * hv X v * (((i - l : ℕ) : ℤ) * ((X.t + 1 - l : ℕ) : ℤ))) *
      ((p : X.G.Kf) ^ (hv X v * ((l : ℤ) * ((X.t + 1 - l : ℕ) : ℤ))) * eBe X v l) := by
  obtain ⟨k, hk⟩ := (X.std v).even
  have h1 : X.G.P.n' v / 2 = k := by omega
  have h2 : p ^ X.G.P.n' v = (p ^ k) ^ 2 := by rw [← pow_mul]; congr 1; omega
  have hQ : (((p ^ k : ℕ) : ℕ) : X.G.Kf) ≠ 0 := by push_cast; exact pow_ne_zero _ hp
  have hG := Formalism.InvariantFactorPaths.G7.gauss_elementary_symmetric X.G.Kf (p ^ k) (X.t + 1) l hQ
  have hf : Formalism.InvariantFactorPaths.G7.beFam ((p : X.G.Kf) ^ k) (X.t + 1) = fun x => X.qh v x.val := funext fun x => by
    have := beFam_eq X v x
    rwa [h1] at this
  have hb : Formalism.InvariantFactorPaths.G7.eF (Formalism.InvariantFactorPaths.G7.beFam ((p : X.G.Kf) ^ k) (X.t + 1)) l = eBe X v l := by
    unfold Formalism.InvariantFactorPaths.G7.eF eBe
    rw [hf]
  unfold nC
  rw [h2]
  push_cast at hG ⊢
  rw [hG, hb]
  unfold hv
  rw [h1]
  congr 1
  · rw [← pow_mul, ← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    ring
  · congr 1
    rw [← pow_mul, ← zpow_natCast]
    congr 1
end Formalism.MainNotions.FormalGroupSystem.Pf
