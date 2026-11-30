-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.CovH.pairing_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:16:59.941229+00:00
-- url     : https://prove2.me/submissions/befe820e-ae62-4095-9bf9-5bbea6529dab

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
import Theorems.hex_8c.hex_f1.Thm_GlobalTheory_SnMass_VolN_CovH_mid_expand
import Theorems.hex_5b.hex_2a.Thm_P2M_GlobalTheory_SnMass_VolN_CovH_herm_smul_left__a86ca3ea92e0
import Theorems.hex_e3.hex_06.Thm_P2M_GlobalTheory_SnMass_VolN_CovH_herm_sum_left__27cd6746f7ad
import Theorems.hex_90.hex_11.Thm_GlobalTheory_SnMass_VolN_CovH_herm_map_mv
import Theorems.hex_2e.hex_f2.Thm_GlobalTheory_SnMass_VolN_CovH_orth_coords
import Theorems.hex_94.hex_1c.Thm_GlobalTheory_SnMass_VolN_herm_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable {E : Type} [Field E] {n : ℕ}
variable {k r : ℕ} (σ : E →+* E) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (φ : E →+* ℂ)
  (B : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
namespace GlobalTheory.SnMass.VolN.CovH
theorem _root_.solution (hφ : ∀ x, φ (σ x) = star (φ x)) (hB : Bᴴ * Hpk k r * B = J.map φ)
    {e g : Fin r → Fin (2 * r + k + 1) → E} {s : Fin r → ℝ} (hs : ∀ a, 0 < s a)
    (he : ∀ a, B *ᵥ mv φ (e a) = (s a : ℂ) • bvec (eI k r a))
    (hg : ∀ a, B *ᵥ mv φ (g a) = ((s a)⁻¹ : ℂ) • bvec (esI k r a)) {m : ℕ}
    {Y : Matrix (Fin (2 * r + k + 1)) (Fin m) E}
    (hW : ∀ j b, form σ J (fun i => Y i j) (e b) = 0 ∧ form σ J (fun i => Y i j) (g b) = 0)
    (t : Fin (2 * r + k + 1) → E) (j : Fin m) :
    φ (form σ J (fun i => Y i j) t) =
      ∑ l, herm (Hpk k r) (bvec (wI k r l)) (B *ᵥ mv φ t) * Cm φ B Y l j := by
  rw [← herm_map_mv σ J φ hφ, ← herm_model hB]
  have hx := mid_expand (B *ᵥ mv φ fun i => Y i j) (fun a => (orth_coords σ J φ B hφ hB hs he hg (hW j) a).1)
    (fun a => (orth_coords σ J φ B hφ hB hs he hg (hW j) a).2)
  conv_lhs => rw [hx]
  rw [herm_sum_left']
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [herm_smul_left', mul_comm]
  rfl
end GlobalTheory.SnMass.VolN.CovH
