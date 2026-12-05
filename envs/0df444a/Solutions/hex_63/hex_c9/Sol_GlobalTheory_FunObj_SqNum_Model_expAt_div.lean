-- Prove2me | solution 1 for GlobalTheory.FunObj.SqNum.Model.expAt_div
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:35:34.057011+00:00
-- url     : https://prove2.me/submissions/43b89ec6-0322-4683-801e-b0455be9eb88

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Theorems.hex_06.hex_fe.Thm_Formalism_L2_Host_HChar_unrAt_iff
import Theorems.hex_db.hex_03.Thm_GlobalTheory_ChiGrid_Chars_basePlace_not_mem_chiGridBadPlaces
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_ChiGrid_Places_mem_S0_of_sum_eq
import Theorems.hex_71.hex_88.Thm_GlobalTheory_FunObj_SqNum_Model_expIn_condF
import Theorems.hex_a3.hex_25.Thm_GlobalTheory_FunObj_SqNum_Model_levelLe_mono
import Theorems.hex_f3.hex_e2.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_levelLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.FunObj.SqNum.Model
variable (D : D7)
variable {D} {T : Type} {L : LevCh D T} {sc : Consts}
theorem solution (G : GridData L sc) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ D.R.m) {θ : HChar D.host.E} (ht : ∀ P, θ.TameAt P)
    (hu : ∀ P : HeightOneSpectrum (𝓞 D.host.E), P.under (𝓞 D.host.F) ∉ S1 D → θ.UnrAt P)
    (P : HeightOneSpectrum (𝓞 D.host.E)) :
    GlobalTheory.CMVal.ExpAt (θ / G.ch.chiH k) P (GlobalTheory.CMVal.expIn (condF G.pl) (P.under (𝓞 D.host.F))) := by
  have back : ∀ n, θ.LevelLe P n → (θ / G.ch.chiH k).LevelLe P n → (G.ch.chiH k).LevelLe P n := fun n a b => by
    have := a.mul b.inv
    rwa [inv_div, mul_div_cancel] at this
  have fwd : ∀ n, θ.LevelLe P n → (G.ch.chiH k).LevelLe P n → (θ / G.ch.chiH k).LevelLe P n := fun n a b => by
    rw [div_eq_mul_inv]; exact a.mul b.inv
  rw [expIn_condF]
  intro n
  split_ifs with h
  · by_cases e : P.under (𝓞 D.host.F) = G.pl.v0
    · have l := G.ch.lev0 k h1 h2 P e
      have u := hu P (e ▸ G.ch.basePlace_not_mem_chiGridBadPlaces)
      rw [condExp, if_pos e]
      refine ⟨fun hn => ?_, fun hn => levelLe_mono (fwd 1 (ht P) l.1) hn⟩
      by_contra c
      obtain rfl : n = 0 := by omega
      exact l.2 ((HChar.unrAt_iff _ _).2 (back 0 (GlobalTheory.Mem.Chr.HChar.UnrAt.levelLe u 0) hn))
    · have l := G.ch.lev1 k h1 h2 P ((G.pl.mem_S0_of_sum_eq.1 h).resolve_left e)
      rw [condExp, if_neg e]
      refine ⟨fun hn => ?_, fun hn => levelLe_mono (fwd 2 (levelLe_mono (ht P) (by omega)) l.1) hn⟩
      by_contra c
      exact l.2 (back 1 (ht P) (levelLe_mono hn (by omega)))
  · refine ⟨fun _ => Nat.zero_le _, fun _ => fwd n (GlobalTheory.Mem.Chr.HChar.UnrAt.levelLe (hu P fun c => h (G.pl.mem_S0_of_sum_eq.2 (Or.inr c))) n)
      (GlobalTheory.Mem.Chr.HChar.UnrAt.levelLe (G.ch.unr k h1 h2 P h) n)⟩
