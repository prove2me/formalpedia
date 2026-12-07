-- Prove2me | solution 2 for GroundTheory.PAdicHodge.WABridge.exists_bCrisPlus_approx_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:32.332306+00:00
-- url     : https://prove2.me/submissions/ed9dfacd-9594-4d23-a378-14de1132438d

import Mathlib
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Definitions.hex_a3.hex_9b.Def_GroundTheory_PAdicHodge_WAFracBridge
import Theorems.hex_b5.hex_48.Thm_GroundTheory_PAdicHodge_WABridge_exists_bCrisPlus_approx
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
set_option maxHeartbeats 1000000
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (k : ℕ) (y : (𝓣).RobbaTilde)
    (hy : (frob ℂ_[p] p).tildeFrob y = (p : (𝓣).RobbaTilde) ^ (k + 1) * y) :
    (∀ ρ : Set.Ioo (0 : ℝ) 1, ∃ z : (𝓣).RobbaExt ρ, (𝓣).ofRad ρ z = y) ∧
    ∃ (b : BCrisPlus ℂ_[p] p) (j₀ : ℕ) (s : ℕ → 𝔸) (c : ACris ℂ_[p] p) (t : ℕ → ACrisZero ℂ_[p] p),
      (∀ (ρ : Set.Ioo (0 : ℝ) 1) (hρ : (p : ℝ)⁻¹ < ρ) (z : (𝓣).RobbaExt ρ),
        (𝓣).ofRad ρ z = y → iotaPlus ℂ_[p] p b = iota p hρ z) ∧
      phiPlus ℂ_[p] p b = (p : BCrisPlus ℂ_[p] p) ^ (k + 1) * b ∧
      (∀ N, ((t N : ACrisZero ℂ_[p] p) : 𝔸) = (p : 𝔸) ^ j₀ * s N) ∧
      (∀ N, ∃ d : ACris ℂ_[p] p,
        c - algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) (t N) = (p : ACris ℂ_[p] p) ^ N * d) ∧
      b = algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) c * pInv p ^ j₀ ∧
      (∀ N (ρ' : Set.Ioo (0 : ℝ) 1) (hρ' : ((radTwo p : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ')
        (z : (𝓣).RobbaExt ρ'), (𝓣).ofRad ρ' z = y →
        ∀ r : Set.Ioc (0 : ℝ) (radTwo p), radA p ≤ r →
          (𝓣).extNorm (radTwo p) r ((𝓣).res hρ' z - awayToExt p (radTwo p) (s N)) ≤ radA p ^ N) := by
  have hy' : ∀ i : Fin 1, (frob ℂ_[p] p).tildeFrob ((fun _ => y) i) =
      ∑ j, (p : (𝓣).RobbaTilde) * ainfTilde p ((fun _ _ => (p : AInf ℂ_[p] p) ^ k :
        Matrix (Fin 1) (Fin 1) (AInf ℂ_[p] p)) i j) * (fun _ => y) j := by
    intro i
    rw [Fin.sum_univ_one, map_pow, map_natCast, hy]
    ring
  obtain ⟨hext, b, j₀, s, c, t, hι, hφ, ht, hc, hb, happ⟩ := exists_bCrisPlus_approx _ _ hy'
  refine ⟨hext 0, b 0, j₀ 0, s 0, c 0, t 0, hι 0, ?_, ht 0, hc 0, hb 0, happ 0⟩
  rw [hφ 0, Fin.sum_univ_one, map_pow, map_natCast]
  ring
end GroundTheory.PAdicHodge.WABridge
