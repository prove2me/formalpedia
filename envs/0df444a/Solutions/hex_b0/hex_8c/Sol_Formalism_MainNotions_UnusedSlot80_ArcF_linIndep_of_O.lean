-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcF.linIndep_of_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:43:33.830898+00:00
-- url     : https://prove2.me/submissions/c6e22946-f3f8-4b81-bddd-e5f11b22e1cf

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_a3.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_exists_pow_mul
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
include W
namespace Formalism.MainNotions.UnusedSlot80.ArcF
theorem _root_.solution (hV : ValRing (LL := LL) O v) {M : Type} [AddCommGroup M] [Module LL M] {d : ℕ}
    (u : Fin d → M) (hO : ∀ c : Fin d → O, ∑ k, algebraMap O LL (c k) • u k = 0 → ∀ k, c k = 0) :
    LinearIndependent LL u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  choose m o ho using fun i => exists_pow_mul W hV (g i)
  set N : ℕ := ∑ i, m i with hN
  have hle : ∀ i, m i ≤ N := fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
  set c : Fin d → O := fun i => ((PD.p : ℕ) : O) ^ (N - m i) * o i with hc
  have hc' : ∀ i, algebraMap O LL (c i) = (PD.p : LL) ^ N * g i := by
    intro i
    rw [hc, map_mul, map_pow, map_natCast, ho i, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle i)]
  have h0 := hO c (by
    simp_rw [hc', mul_smul]
    rw [← Finset.smul_sum, hg, smul_zero])
  have := hc' k
  rw [h0 k, map_zero] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact absurd (pow_eq_zero_iff'.1 h).1 (p_ne_zero W)
  · exact h
end Formalism.MainNotions.UnusedSlot80.ArcF
