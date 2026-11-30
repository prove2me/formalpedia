-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.invVol_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:48.457692+00:00
-- url     : https://prove2.me/submissions/bc9347b4-6b02-45cb-9dc7-25d4e9e79978

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_58.Thm_GlobalTheory_DegCnt_IdealPow_mul_mem
import Theorems.hex_88.hex_8a.Thm_GlobalTheory_IndexProd_invVol_eq_inf_mul_sup_and_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution {G W ι : Type} [Group G] [AddCommGroup W] [LinearOrder ι] (f : ι → G → W)
    (P Q : ι → AddSubgroup W) (S : Finset ι) :
    ∀ R A B : Subgroup G, A ≤ R → B ≤ R →
      (∀ a ∈ S, ∀ s ∈ R, ∀ t ∈ R, f a (s * t) = f a s + f a t) →
      (∀ s ∈ R, (∀ a ∈ S, f a s = 0) → s ∈ A ∧ s ∈ B) →
      (∀ a ∈ S, ∀ s ∈ A, f a s ∈ P a) →
      (∀ a ∈ S, ∀ y ∈ Q a, ∃ s ∈ B, f a s = y ∧ ∀ b ∈ S, a < b → f b s = 0) →
      (∀ a ∈ S, (Q a).relIndex (P a) ≠ 0) →
      GlobalTheory.HL.invVol A B ≤ ∏ a ∈ S, ((Q a).relIndex (P a) : ℝ) := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    intro R A B hA hB _ hker _ _ _
    have e1 : A = R := le_antisymm hA fun s hs => (hker s hs (by simp)).1
    have e2 : B = R := le_antisymm hB fun s hs => (hker s hs (by simp)).2
    rw [e1, e2]
    simp [GlobalTheory.HL.invVol]
  | insert m S hlt ih =>
    intro R A B hA hB hhom hker hAP hQB hfin
    have hm : m ∉ S := fun h => lt_irrefl m (hlt m h)
    have hmS : m ∈ insert m S := Finset.mem_insert_self m S
    have hnn : ∀ X Y : Subgroup G, (0 : ℝ) ≤ GlobalTheory.HL.invVol X Y := fun X Y => by
      unfold GlobalTheory.HL.invVol
      positivity
    by_cases hAB : A.relIndex B = 0
    · have h0 : GlobalTheory.HL.invVol A B = 0 := by simp [GlobalTheory.HL.invVol, hAB]
      rw [h0]
      exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    by_cases hBA : B.relIndex A = 0
    · have h0 : GlobalTheory.HL.invVol A B = 0 := by simp [GlobalTheory.HL.invVol, hBA]
      rw [h0]
      exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    have hf1 : f m 1 = 0 := by
      have h := hhom m hmS 1 R.one_mem 1 R.one_mem
      rw [mul_one] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have hinv : ∀ s ∈ R, f m s⁻¹ = -f m s := fun s hs => by
      have h := hhom m hmS s hs s⁻¹ (R.inv_mem hs)
      rw [mul_inv_cancel, hf1] at h
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h]
    let pre : AddSubgroup W → Subgroup G := fun X =>
      { carrier := {s | s ∈ R ∧ f m s ∈ X}
        one_mem' := ⟨R.one_mem, by rw [hf1]; exact X.zero_mem⟩
        mul_mem' := fun {s t} hs ht => ⟨R.mul_mem hs.1 ht.1, by
          rw [hhom m hmS s hs.1 t ht.1]; exact X.add_mem hs.2 ht.2⟩
        inv_mem' := fun {s} hs => ⟨R.inv_mem hs.1, by rw [hinv s hs.1]; exact X.neg_mem hs.2⟩ }
    have hpre : ∀ X s, s ∈ pre X ↔ s ∈ R ∧ f m s ∈ X := fun _ _ => Iff.rfl
    have hM : ∀ s, s ∈ pre ⊥ ↔ s ∈ R ∧ f m s = 0 := fun s => by
      rw [hpre, AddSubgroup.mem_bot]
    have hMR : pre ⊥ ≤ R := fun s hs => ((hM s).1 hs).1
    have hnorm : ∀ s ∈ R, ∀ t ∈ pre ⊥, s * t * s⁻¹ ∈ pre ⊥ := by
      intro s hs t ht
      rw [hM] at ht ⊢
      refine ⟨R.mul_mem (R.mul_mem hs ht.1) (R.inv_mem hs), ?_⟩
      rw [hhom m hmS _ (R.mul_mem hs ht.1) _ (R.inv_mem hs), hhom m hmS _ hs _ ht.1, ht.2, hinv s hs]
      abel
    obtain ⟨hsplit, -⟩ :=
      GlobalTheory.IndexProd.invVol_eq_inf_mul_sup_and_mono G R (pre ⊥) A B hMR hA hB hnorm hAB hBA
    have hI := ih (pre ⊥) (A ⊓ pre ⊥) (B ⊓ pre ⊥) inf_le_right inf_le_right
      (fun a ha s hs t ht => hhom a (Finset.mem_insert_of_mem ha) s (hMR hs) t (hMR ht))
      (fun s hs h0 => by
        have hsR := (hM s).1 hs
        have hAB' := hker s hsR.1 fun a ha => by
          rcases Finset.mem_insert.1 ha with rfl | ha'
          · exact hsR.2
          · exact h0 a ha'
        exact ⟨⟨hAB'.1, hs⟩, ⟨hAB'.2, hs⟩⟩)
      (fun a ha s hs => hAP a (Finset.mem_insert_of_mem ha) s hs.1)
      (fun a ha y hy => by
        obtain ⟨s, hs, hfs, hb⟩ := hQB a (Finset.mem_insert_of_mem ha) y hy
        exact ⟨s, ⟨hs, (hM s).2 ⟨hB hs, hb m hmS (hlt a ha)⟩⟩, hfs,
          fun b hb' hab => hb b (Finset.mem_insert_of_mem hb') hab⟩)
      (fun a ha => hfin a (Finset.mem_insert_of_mem ha))
    have hpos : GlobalTheory.HL.invVol A B ≠ 0 := by
      unfold GlobalTheory.HL.invVol
      exact div_ne_zero (Nat.cast_ne_zero.2 hBA) (Nat.cast_ne_zero.2 hAB)
    have hY0 : GlobalTheory.HL.invVol (A ⊔ pre ⊥) (B ⊔ pre ⊥) ≠ 0 := fun h0 => hpos (by rw [hsplit, h0, mul_zero])
    have hA1B1 : (A ⊔ pre ⊥).relIndex (B ⊔ pre ⊥) ≠ 0 := fun h0 => hY0 (by simp [GlobalTheory.HL.invVol, h0])
    have hB1A1 : (B ⊔ pre ⊥).relIndex (A ⊔ pre ⊥) ≠ 0 := fun h0 => hY0 (by simp [GlobalTheory.HL.invVol, h0])
    have hA1R : A ⊔ pre ⊥ ≤ R := sup_le hA hMR
    have hB1R : B ⊔ pre ⊥ ≤ R := sup_le hB hMR
    obtain ⟨-, hmono⟩ := GlobalTheory.IndexProd.invVol_eq_inf_mul_sup_and_mono G R (pre ⊥) (A ⊔ pre ⊥)
      (B ⊔ pre ⊥) hMR hA1R hB1R hnorm hA1B1 hB1A1
    have hB2 : pre (Q m) ≤ B ⊔ pre ⊥ := by
      intro s hs
      rw [hpre] at hs
      obtain ⟨b, hb, hfb, -⟩ := hQB m hmS (f m s) hs.2
      have hbs : b⁻¹ * s ∈ pre ⊥ := by
        rw [hM]
        refine ⟨R.mul_mem (R.inv_mem (hB hb)) hs.1, ?_⟩
        rw [hhom m hmS _ (R.inv_mem (hB hb)) _ hs.1, hinv b (hB hb), hfb]
        abel
      have hs' : b * (b⁻¹ * s) = s := mul_inv_cancel_left b s
      rw [← hs']
      exact (B ⊔ pre ⊥).mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hbs)
    have hA1P : A ⊔ pre ⊥ ≤ pre (P m) := sup_le (fun s hs => (hpre _ _).2 ⟨hA hs, hAP m hmS s hs⟩)
      (fun s hs => (hpre _ _).2 ⟨hMR hs, by rw [((hM s).1 hs).2]; exact (P m).zero_mem⟩)
    let ψ : R →* Multiplicative W :=
      { toFun := fun s => Multiplicative.ofAdd (f m s)
        map_one' := by
          show Multiplicative.ofAdd (f m 1) = 1
          rw [hf1, ofAdd_zero]
        map_mul' := fun s t => by
          show Multiplicative.ofAdd (f m ((s : G) * t)) =
            Multiplicative.ofAdd (f m s) * Multiplicative.ofAdd (f m t)
          rw [hhom m hmS s s.2 t t.2, ofAdd_add] }
    have hcomap : (pre (Q m)).subgroupOf R = (AddSubgroup.toSubgroup (Q m)).comap ψ := by
      ext s
      exact ⟨fun h => h.2, fun h => ⟨s.2, h⟩⟩
    have hmap : ((A ⊔ pre ⊥).subgroupOf R).map ψ ≤ AddSubgroup.toSubgroup (P m) := by
      rintro _ ⟨s, hs, rfl⟩
      exact ((hpre _ _).1 (hA1P (Subgroup.mem_subgroupOf.1 hs))).2
    have hQP : (AddSubgroup.toSubgroup (Q m)).relIndex (AddSubgroup.toSubgroup (P m)) ≠ 0 := by
      rw [AddSubgroup.relIndex_toSubgroup]
      exact hfin m hmS
    have hkey : (pre (Q m)).relIndex (A ⊔ pre ⊥) =
        (AddSubgroup.toSubgroup (Q m)).relIndex (((A ⊔ pre ⊥).subgroupOf R).map ψ) := by
      rw [← Subgroup.relIndex_subgroupOf (H := pre (Q m)) hA1R, hcomap, Subgroup.relIndex_comap]
    have hB2A1 : (pre (Q m)).relIndex (A ⊔ pre ⊥) ≠ 0 := by
      rw [hkey]
      exact fun h0 => hQP (Subgroup.relIndex_eq_zero_of_le_right hmap h0)
    have hA1B2 : (A ⊔ pre ⊥).relIndex (pre (Q m)) ≠ 0 := fun h0 =>
      hA1B1 (Subgroup.relIndex_eq_zero_of_le_right hB2 h0)
    have h5 : (pre (Q m)).relIndex (A ⊔ pre ⊥) ≤ (Q m).relIndex (P m) := by
      rw [hkey, ← AddSubgroup.relIndex_toSubgroup]
      exact Subgroup.relIndex_le_of_le_right hmap hQP
    have hY : GlobalTheory.HL.invVol (A ⊔ pre ⊥) (B ⊔ pre ⊥) ≤ ((Q m).relIndex (P m) : ℝ) :=
      ((hmono (pre (Q m)) hB2 hB2A1 hA1B2).2).trans (by exact_mod_cast h5)
    rw [hsplit, Finset.prod_insert hm, mul_comm ((Q m).relIndex (P m) : ℝ)]
    exact mul_le_mul hI hY (hnn _ _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
end GlobalTheory.DegCnt.MidLayer
