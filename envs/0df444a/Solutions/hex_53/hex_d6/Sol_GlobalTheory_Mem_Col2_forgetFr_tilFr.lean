-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.forgetFr_tilFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:37:46.693422+00:00
-- url     : https://prove2.me/submissions/e14d301b-d0de-4ced-a6f4-1cc7134634cf

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_4a.hex_91.Thm_GlobalTheory_Mem_Col2_forgetFr_N
import Theorems.hex_7e.hex_06.Thm_GlobalTheory_Mem_Col2_forgetFr_f
import Theorems.hex_f6.hex_d8.Thm_GlobalTheory_Mem_Col2_isLiftFr_forgetFr
import Theorems.hex_85.hex_02.Thm_GlobalTheory_Mem_Col2_tilFr_deco
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_TopStep_isLiftFr_tilH
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal) (hQ : ∀ P : Q, pi ∉ P.1.asIdeal)
include hT hG hQ
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (p : DecoF E n ∅ SG Q) :
    forgetFr (tilFr (ST := ST) hN pi p) = DecoSet.tilH hN pi (forgetFr p) := by
  have hU : ∀ w : uSG SG Q, pi ∉ w.1.asIdeal := fun w => by
    by_cases h : w.1 ∈ SG
    exacts [hG ⟨w.1, h⟩, hQ (rightOf w h)]
  have h1 := tilH_N_f hN hT hG hU p.deco (forgetFr p) rfl
  apply Subtype.ext
  ext1
  · rw [forgetFr_N, tilFr_deco hN hT hG hQ, h1.1]
  · rw [forgetFr_f, tilFr_deco hN hT hG hQ, h1.2]
  · funext w
    by_cases h : w.1 ∈ SG
    · refine (forgetDeco_be_of_mem _ w h).trans ?_
      rw [tilFr_deco hN hT hG hQ]
      have hf := liftFr_spec p.deco.2 ⟨w.1, h⟩
      have hf' : IsLiftFr (forgetFr p).1 w (p.deco.1.liftFr ⟨w.1, h⟩) :=
        ⟨hf.1, fun x hx => (congrFun (forgetDeco_be_of_mem p w h) _).trans (hf.2 x hx)⟩
      exact (be_eq_frBe (DecoSet.tilH hN pi p.deco).2 (isLiftFr_tilH hN _ hT hG ⟨w.1, h⟩ hf _ (unitOf_val (hU w)))).trans
        (be_eq_frBe (DecoSet.tilH hN pi (forgetFr p)).2 (isLiftFr_tilH hN _ hT hU w hf' _ (unitOf_val (hU w)))).symm
    · refine (forgetDeco_be_of_not _ w h).trans ?_
      rw [tilFr_fr hN hT hG hQ]
      exact (be_eq_frBe (DecoSet.tilH hN pi (forgetFr p)).2
        (isLiftFr_tilH hN _ hT hU w (isLiftFr_forgetFr p w h) _ (unitOf_val (hU w)))).symm
end GlobalTheory.Mem.Col2
