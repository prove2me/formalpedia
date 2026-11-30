-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GF.fl_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:51.65485+00:00
-- url     : https://prove2.me/submissions/b0187c20-f9ac-4e8c-ba94-fc96cd4b052f

import Definitions.hex_b7.hex_e9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagLU
import Definitions.hex_03.hex_eb.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagFld
import Theorems.hex_a6.hex_02.Thm_PositivityTheory_UnitarySelfGeneration_GF_fl_of_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar Matrix
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.GF
variable {S : Type} {r : S → ℕ} {Ω : Type} [Field Ω]
namespace PositivityTheory.UnitarySelfGeneration.GF
theorem _root_.solution {Ω' : Type} [Field Ω'] [Algebra Ω Ω'] {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E']
    [Module Ω' E'] (j : E →+ E') (hj : ∀ (a : Ω) e, j (a • e) = algebraMap Ω Ω' a • j e) {n : ℕ} {c c' : Fin n → E}
    (hc' : LinearIndependent Ω' fun k => j (c' k)) {h : Matrix (Fin n) (Fin n) Ω} (hh : ∀ k, c k = ∑ l, h l k • c' l)
    {b : Fin n → E'} {m u : Matrix (Fin n) (Fin n) Ω'} (hb : ∀ k, b k = ∑ l, m l k • j (c l)) {i : ℕ}
    (hf : flagStep Ω' b i = flagStep Ω' (fun k => ∑ l, u l k • j (c' l)) i) :
    fl (h.map (algebraMap Ω Ω') * m) i = fl u i := by
  refine fl_of_indep hc' ?_
  rw [← hf]
  congr 1
  funext k
  simp only [hb, hh, map_sum, hj, Finset.smul_sum, smul_smul, mul_apply, map_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
end PositivityTheory.UnitarySelfGeneration.GF
