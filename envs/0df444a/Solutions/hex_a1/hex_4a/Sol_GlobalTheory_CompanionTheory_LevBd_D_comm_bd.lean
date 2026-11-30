-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevBd.D_comm_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:12.883502+00:00
-- url     : https://prove2.me/submissions/f911d2c4-89b2-4be7-ad38-82c06a756d6f

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
import Theorems.hex_95.hex_b3.Thm_GlobalTheory_CompanionTheory_LevBd_ad_C
import Theorems.hex_f9.hex_2d.Thm_GlobalTheory_CompanionTheory_LevBd_ad_A
import Theorems.hex_ca.hex_3a.Thm_GlobalTheory_CompanionTheory_LevBd_comm_bd
import Theorems.hex_d1.hex_51.Thm_GlobalTheory_CompanionTheory_LevBd_sx_iff
import Theorems.hex_3e.hex_03.Thm_GlobalTheory_CompanionTheory_LevBd_aE_aE
import Theorems.hex_3a.hex_01.Thm_GlobalTheory_CompanionTheory_LevBd_cE_cE
import Theorems.hex_33.hex_9d.Thm_GlobalTheory_CompanionTheory_LevBd_aE_cE
import Theorems.hex_20.hex_03.Thm_GlobalTheory_CompanionTheory_LevBd_lE_aE
import Theorems.hex_df.hex_01.Thm_GlobalTheory_CompanionTheory_LevBd_lE_cE
import Theorems.hex_a6.hex_0b.Thm_GlobalTheory_CompanionTheory_LevBd_lE_comm
import Theorems.hex_68.hex_49.Thm_GlobalTheory_CompanionTheory_LevBd_bdL_eq
import Theorems.hex_a7.hex_a9.Thm_GlobalTheory_CompanionTheory_LevBd_adLL_eq
import Theorems.hex_c2.hex_1a.Thm_Formalism_HN_DualPolygon_cE_cE
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.LevBd
theorem _root_.solution {lev : Fin n → ℕ} (hlev : Monotone lev) {E1 E2 : Fin n → Fin n → Module.End ℂ V}
    (hE : IsPairA E1 E2) {p q : Fin n} (hpq : lev p = lev q) (r : Bool) :
    (lE E1 E2 r p q + adLL lev r p q) * bdL (inUU lev) E1 E2 =
      bdL (inUU lev) E1 E2 * (lE E1 E2 r p q + adLL lev r p q) := by
  have hp : ∀ c, Sx lev p c ↔ Sx lev q c := fun c => by rw [sx_iff hlev, sx_iff hlev, hpq]
  have hq : ∀ a, Sx lev a p ↔ Sx lev a q := fun a => by rw [sx_iff hlev, sx_iff hlev, hpq]
  have a0 : ∀ s a b, ¬Sx lev a b → (aE lev s a b : Module.End ℂ (Cq n V)) = 0 := fun s a b h => dif_neg h
  have c0 : ∀ s a b, ¬Sx lev a b → (cE lev s a b : Module.End ℂ (Cq n V)) = 0 := fun s a b h => dif_neg h
  rw [bdL_eq, adLL_eq hlev hpq]
  refine comm_bd (r := r) (p := p) (q := q) (fun s a b => ?_) (fun s a b => ?_) (fun s a b => ?_)
  · have e := ad_A (r := r) (Sx := Sx lev) (A := aE lev) (C := cE lev) (aE_aE lev) (aE_cE lev) a0 hp hq s a b
    rw [← e, add_mul, mul_add, lE_aE]
    abel
  · have e := ad_C (r := r) (Sx := Sx lev) (A := aE lev) (C := cE lev) (cE_cE lev) (aE_cE lev) c0 hp hq s a b
    rw [← e, add_mul, mul_add, lE_cE]
    abel
  · have hc : Commute (lE E1 E2 s a b) (adA (aE lev) (cE lev) r p q : Module.End ℂ (Cq n V)) := by
      unfold adA
      refine Commute.sub_right (Commute.sum_right _ _ _ fun t _ => Commute.sum_right _ _ _ fun b' _ => ?_)
        (Commute.sum_right _ _ _ fun t _ => Commute.sum_right _ _ _ fun b' _ => ?_)
      · exact Commute.mul_right (lE_cE E1 E2 lev s a b _ _ _) (lE_aE E1 E2 lev s a b _ _ _)
      · exact Commute.mul_right (lE_cE E1 E2 lev s a b _ _ _) (lE_aE E1 E2 lev s a b _ _ _)
    rw [← lE_comm hE, add_mul, mul_add, hc.eq]
    abel
end GlobalTheory.CompanionTheory.LevBd
