-- Prove2me | solution 1 for GlobalTheory.HL.DualInter.exists_dual_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:36.847718+00:00
-- url     : https://prove2.me/submissions/5b9c357e-88da-41f2-9657-453f034cab1c

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_82.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualInterSelfDualHermitianLatticeSubspace
import Theorems.hex_c5.hex_6f.Thm_GlobalTheory_HL_DualInter_sub_l
import Theorems.hex_bd.hex_9f.Thm_GlobalTheory_HL_DualInter_smul_l
import Theorems.hex_d2.hex_88.Thm_GlobalTheory_HL_DualInter_sum_l
import Theorems.hex_e0.hex_a6.Thm_GlobalTheory_HL_DualInter_sub_r
import Theorems.hex_e3.hex_5c.Thm_GlobalTheory_HL_DualInter_sum_r
import Theorems.hex_7d.hex_c6.Thm_GlobalTheory_HL_DualInter_smul_r
import Theorems.hex_75.hex_9b.Thm_GlobalTheory_HL_DualInter_cj_hf
import Theorems.hex_04.hex_e3.Thm_GlobalTheory_HL_DualInter_exists_primitive
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.DualInter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable (L : LocE F E) {n : ℕ} (Hm : Matrix (Fin n) (Fin n) E)
variable {L Hm}
variable [IsNonarchimedeanLocalField F]
namespace GlobalTheory.HL.DualInter
theorem _root_.solution [CharZero F] (h : IsHermND L Hm) {Λ : Submodule L.O (Fin n → E)}
    (hΛ : IsSD L Hm Λ) (m : ℕ) (y : Fin m → Fin n → E) (hy : LinearIndependent E y) :
    ∃ b c : Fin m → Fin n → E, (∀ i, b i ∈ Λ) ∧ (∀ j, c j ∈ Λ) ∧
      Submodule.span E (Set.range b) = Submodule.span E (Set.range y) ∧
      ∀ i j, hf L Hm (b i) (c j) = if i = j then 1 else 0 := by
  induction m with
  | zero => exact ⟨y, y, fun i => i.elim0, fun i => i.elim0, rfl, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨b, c, hb, hc, hspan, hbc⟩ := ih (Fin.tail y) (hy.comp _ (Fin.succ_injective m))
    set w := ∑ j, hf L Hm (y 0) (c j) • b j with hw
    have hwm : w ∈ Submodule.span E (Set.range b) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hz : ∀ j, hf L Hm (y 0 - w) (c j) = 0 := fun j => by
      simp [hw, sub_l, sum_l, smul_l, hbc]
    obtain ⟨t, ht, htm, c', hc', htc⟩ := exists_primitive h hΛ (y := y 0 - w) (fun s hs => by
      refine hy.eq_zero_of_smul_mem_span 0 s ?_
      rw [smul_sub, sub_eq_zero] at hs
      rw [hs]
      refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ (hspan ▸ hwm))
      rintro _ ⟨j, rfl⟩
      exact ⟨j.succ, by simp, rfl⟩)
    have hc0 : c' - ∑ j, hf L Hm c' (b j) • c j ∈ Λ :=
      Λ.sub_mem hc' (Λ.sum_mem fun j _ => Λ.smul_mem ⟨_, (hΛ.2 _).2 (hb j) _ hc'⟩ (hc j))
    refine ⟨Fin.cons (t • (y 0 - w)) b, Fin.cons (c' - ∑ j, hf L Hm c' (b j) • c j) c,
      fun i => Fin.cases htm hb i, fun i => Fin.cases hc0 hc i, ?_, fun i j => ?_⟩
    · rw [Fin.range_cons, Fin.range_fin_succ y, Submodule.span_insert, Submodule.span_insert,
        ← hspan, ← Submodule.span_singleton_smul_eq ht (y 0)]
      have hwt := Submodule.smul_mem _ t hwm
      rw [smul_sub]
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
        rw [Submodule.span_singleton_le_iff_mem]
      · exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_right hwt)
      · have := Submodule.add_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (t • y 0 - t • w))) (Submodule.mem_sup_right hwt)
        rwa [sub_add_cancel] at this
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, sub_r, sum_r, smul_r, htc]
        simp [smul_l L Hm t, hz]
      · simp [smul_l L Hm t, hz, (Fin.succ_ne_zero j).symm]
      · simp [sub_r, sum_r, smul_r, hbc, cj_hf h]
      · simp [hbc]
end GlobalTheory.HL.DualInter
