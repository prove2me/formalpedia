-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ngm_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:11:10.963717+00:00
-- url     : https://prove2.me/submissions/c740f491-79c3-4b64-ac09-44c31f74d657

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_b9.hex_90.Thm_Formalism_MainNotions_KappaEndpoints_ngm_entry
import Theorems.hex_b5.hex_c9.Thm_Formalism_MainNotions_KappaEndpoints_ngm_R_mul
import Theorems.hex_30.hex_e1.Thm_Formalism_MainNotions_KappaEndpoints_ngm_mul_C
import Theorems.hex_7a.hex_07.Thm_Formalism_MainNotions_KappaEndpoints_ngm_R_LP
import Theorems.hex_b7.hex_42.Thm_Formalism_MainNotions_KappaEndpoints_ngm_C_UP
import Theorems.hex_af.hex_93.Thm_Formalism_MainNotions_KappaEndpoints_ngm_row
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
variable {E : Type} [CommRing E] {n : ℕ}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (O : Subring E) {σ : Fin n → Fin n} (hσ : Function.Injective σ) {t ti : Fin n → E}
    (hti : ∀ a, ti a ∈ O) (h1 : ∀ a, ti a * t a = 1) {i : ℕ} (hi : i < n) {Lo Up : Matrix (Fin n) (Fin n) E}
    (h : NgmInv σ i Lo Up) (hZ : NgmInt O (Lo * ngmMono σ t * Up)) :
    ∃ A B A' B' Lo' Up', NgmLP O A B ∧ NgmUP O A' B' ∧ NgmInv σ (i + 1) Lo' Up' ∧
      A * (Lo * ngmMono σ t * Up) * A' = Lo' * ngmMono σ t * Up' := by
  classical
  obtain ⟨Z, hZe⟩ : ∃ Z, Z = Lo * ngmMono σ t * Up := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin n, p = ⟨i, hi⟩ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n, c = σ p := ⟨_, rfl⟩
  have hpv : p.val = i := by rw [hp]
  rw [← hZe] at hZ ⊢
  have hrow : ∀ a : Fin n, a.val ≤ i → ∀ b, Z a b = t a * Up (σ a) b := fun a ha b => by
    rw [hZe]; exact ngm_row t h a ha b
  have hent : ∀ a b, Z a b = ∑ a', Lo a a' * t a' * Up (σ a') b := fun a b => by rw [hZe]; exact ngm_entry σ t Lo Up a b
  have hZp : ∀ b, Z p b = t p * Up c b := fun b => by rw [hrow p (le_of_eq hpv) b, hc]
  have hUcc : Up c c = 1 := h.2.1.1 c
  have hUc : ∀ b, Up c b = ti p * Z p b := fun b => by rw [hZp, ← mul_assoc, h1, one_mul]
  have hne : ∀ a' : Fin n, a' ≠ p → σ a' ≠ c := fun a' ha' he => ha' (hσ (he.trans hc))
  have hlt : ∀ a' : Fin n, a'.val < i + 1 → a' ≠ p → a'.val < i := fun a' h1' h2' => by
    have : a'.val ≠ i := fun he => h2' (Fin.ext (he.trans hpv.symm))
    omega
  obtain ⟨v, hv⟩ : ∃ v : Fin n → E, v = fun a => if p < a then ti p * Z a c else 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin n → E, u = fun b => if b = c then 0 else Up c b := ⟨_, rfl⟩
  obtain ⟨Lo', hLo'⟩ : ∃ Lo' : Matrix (Fin n) (Fin n) E,
      Lo' = fun a a' => if a' = p then (if a = p then 1 else 0) else Lo a a' := ⟨_, rfl⟩
  obtain ⟨Up', hUp'⟩ : ∃ Up' : Matrix (Fin n) (Fin n) E,
      Up' = fun b' b => if b' = c then (if b = c then 1 else 0) else if b = c then 0 else Up b' b - Up b' c * Up c b :=
    ⟨_, rfl⟩
  have eLo : ∀ a a', Lo' a a' = if a' = p then (if a = p then 1 else 0) else Lo a a' := fun a a' => by rw [hLo']
  have eUp : ∀ b' b, Up' b' b = if b' = c then (if b = c then 1 else 0) else if b = c then 0 else
      Up b' b - Up b' c * Up c b := fun b' b => by rw [hUp']
  have ev : ∀ a, v a = if p < a then ti p * Z a c else 0 := fun a => by rw [hv]
  have eu : ∀ b, u b = if b = c then 0 else Up c b := fun b => by rw [hu]
  refine ⟨1 - ngmR p v, 1 - ngmR p (-v), 1 - ngmC c u, 1 - ngmC c (-u), Lo', Up', ngm_R_LP O p v ?_ ?_,
    ngm_C_UP O c u ?_ ?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    rw [ev, if_neg (not_lt.2 ha)]
  · intro a
    rw [ev]
    split_ifs
    · exact O.mul_mem (hti p) (hZ a c)
    · exact O.zero_mem
  · intro b hb
    rw [eu]
    split_ifs with hbc
    · rfl
    · exact h.2.1.2 c b (lt_of_le_of_ne hb hbc)
  · intro b
    rw [eu]
    split_ifs
    · exact O.zero_mem
    · rw [hUc]; exact O.mul_mem (hti p) (hZ p b)
  · intro a
    rw [eLo]
    split_ifs
    · rfl
    · exact h.1.1 a
  · intro a b hab
    rw [eLo]
    split_ifs with hb ha
    · exact absurd hab (by rw [ha, hb]; exact lt_irrefl _)
    · rfl
    · exact h.1.2 a b hab
  · intro b
    rw [eUp]
    split_ifs with hb
    · rfl
    · rw [h.2.1.1 b]
      rcases lt_or_gt_of_ne hb with hlt' | hgt'
      · rw [h.2.1.2 c b hlt', mul_zero, sub_zero]
      · rw [h.2.1.2 b c hgt', zero_mul, sub_zero]
  · intro a b hab
    rw [eUp]
    split_ifs with ha hb hb
    · exact absurd hab (by rw [ha, hb]; exact lt_irrefl _)
    · rfl
    · rfl
    · rw [h.2.1.2 a b hab, zero_sub, neg_eq_zero]
      rcases lt_or_gt_of_ne ha with hlt' | hgt'
      · rw [h.2.1.2 c b (lt_trans hab hlt'), mul_zero]
      · rw [h.2.1.2 a c hgt', zero_mul]
  · intro a a' ha' hne'
    rw [eLo]
    split_ifs with h2 h3
    · exact absurd (h3.trans h2.symm) hne'
    · rfl
    · exact h.2.2.1 a a' (hlt a' ha' h2) hne'
  · intro a' b ha' hb
    rw [eUp]
    by_cases hap : a' = p
    · rw [hap, ← hc, if_pos rfl, if_neg (by rw [hc, ← hap]; exact hb)]
    · rw [if_neg (hne a' hap)]
      split_ifs
      · rfl
      · rw [h.2.2.2.1 a' b (hlt a' ha' hap) hb, h.2.2.2.1 a' c (hlt a' ha' hap) (Ne.symm (hne a' hap)), zero_mul, sub_zero]
  · intro a' b' ha' hb'
    rw [eUp]
    by_cases hap : a' = p
    · rw [hap, ← hc, if_neg (by rw [hc, ← hap]; exact hb'), if_pos rfl]
    · by_cases h2 : b' = c
      · rw [if_pos h2, if_neg (hne a' hap)]
      · rw [if_neg h2, if_neg (hne a' hap), h.2.2.2.2 a' b' (hlt a' ha' hap) hb',
          h.2.2.2.2 a' c (hlt a' ha' hap) (Ne.symm (hne a' hap)), mul_zero, sub_zero]
  · ext a b
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, ngm_mul_C, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
      Matrix.sub_apply, ngm_R_mul, ngm_R_mul, ngm_entry]
    by_cases hb : b = c
    · rw [hb, eu, if_pos rfl, mul_zero, sub_zero, Finset.sum_eq_single p]
      · rw [eLo, if_pos rfl, ← hc, eUp, if_pos rfl, if_pos rfl, mul_one, hZp, hUcc, mul_one, ev]
        rcases lt_trichotomy a p with hlt' | heq | hgt'
        · rw [if_neg (not_lt.2 (le_of_lt hlt')), if_neg (ne_of_lt hlt'), zero_mul, sub_zero,
            hrow a (by have : a.val < p.val := hlt'; omega) c,
            h.2.2.2.1 a c (by have : a.val < p.val := hlt'; omega) (Ne.symm (hne a (ne_of_lt hlt'))), mul_zero]
        · rw [heq, if_neg (lt_irrefl _), if_pos rfl, zero_mul, sub_zero, one_mul, hZp, hUcc, mul_one]
        · rw [if_pos hgt', if_neg (ne_of_gt hgt'), zero_mul]
          have e : ti p * Z a c * t p = (ti p * t p) * Z a c := by ring
          rw [e, h1, one_mul, sub_self]
      · intro a' _ ha'
        rw [eUp, if_neg (hne a' ha'), if_pos rfl, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · have e1 : ∀ a', Lo' a a' * t a' * Up' (σ a') b = Lo a a' * t a' * Up (σ a') b - Lo a a' * t a' * Up (σ a') c * Up c b := by
        intro a'
        by_cases hap : a' = p
        · rw [hap, ← hc, eUp, if_pos rfl, if_neg hb, mul_zero, hUcc, mul_one, sub_self]
        · rw [eLo, if_neg hap, eUp, if_neg (hne a' hap), if_neg hb]
          ring
      rw [Finset.sum_congr rfl (fun a' _ => e1 a'), Finset.sum_sub_distrib, ← Finset.sum_mul, ← hent, ← hent, eu, if_neg hb,
        hZp, hZp, hUcc]
      ring
end Formalism.MainNotions.KappaEndpoints
