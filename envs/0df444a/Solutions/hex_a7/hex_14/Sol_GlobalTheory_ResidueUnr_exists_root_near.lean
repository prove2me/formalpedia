-- Prove2me | solution 1 for GlobalTheory.ResidueUnr.exists_root_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:44:57.33665+00:00
-- url     : https://prove2.me/submissions/0e7b5d5a-6784-4970-9f1c-0b73649779d7

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_b2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnramifiedNearIntegralComplexPadic
import Theorems.hex_db.hex_a2.Thm_GlobalTheory_ResidueUnr_one_le_norm_prod
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.ResidueUnr
open Polynomial
local notation "PX" => (Polynomial.X)
local notation "PC" => (Polynomial.C)
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.ResidueUnr
theorem _root_.solution (x : ℂ_[l]) (m : ℕ) (hm : 0 < m) (h : ‖x ^ m - 1‖ < 1) :
    ∃ ζ : ℂ_[l], ζ ^ m = 1 ∧ ‖x - ζ‖ < 1 := by
  set P : ℂ_[l][X] := PX ^ m - PC 1
  have hPm : P.Monic := monic_X_pow_sub_C 1 hm.ne'
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm hcard
  have hev := congrArg (eval x) hprod
  rw [eval_multiset_prod, Multiset.map_map] at hev
  by_contra hne
  push_neg at hne
  have hall : ∀ a ∈ P.roots, 1 ≤ ‖x - a‖ := by
    intro a ha
    apply hne a _
    have := (mem_roots hPm.ne_zero).1 ha
    simpa [P, sub_eq_zero] using this
  have := one_le_norm_prod (P.roots.map fun a => x - a) (by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    exact hall a ha)
  have e : (Multiset.map (eval x ∘ fun a => PX - PC a) P.roots).prod = (P.roots.map fun a => x - a).prod := by
    congr 1
    exact Multiset.map_congr rfl (fun a _ => by simp)
  rw [e] at hev
  rw [hev] at this
  simp [P] at this
  linarith
end GlobalTheory.ResidueUnr
