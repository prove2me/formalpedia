-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.RandomMatching.segmentMatchingEvent_fraction_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:30:25.048993+00:00
-- url     : https://prove2.me/submissions/b6ab5d25-c7ce-443c-b739-dfb17251be83

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching
import Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.RandomMatching
theorem h49_card_sme {K P a s : ℕ}
    (i j : Fin K) (hne : i ≠ j) (u v : Fin a → Fin P)
    (hv : Function.Injective v) :
    (segmentMatchingEvent s i j u v).card ≤
      (a.choose s) ^ 2 * 2 ^ (K * P - s) := by
  classical
  let E : IncreasingPositions a s × IncreasingPositions a s → Finset (Fin K → Fin P → Bool) :=
    fun fg => Finset.univ.filter fun c => ∀ t, c i (u (fg.1.1 t)) = c j (v (fg.2.1 t))
  have hsub : segmentMatchingEvent s i j u v ⊆ Finset.univ.biUnion E := by
    intro c hc
    simp only [segmentMatchingEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨f, g, h⟩ := hc
    exact Finset.mem_biUnion.mpr ⟨(f, g), Finset.mem_univ _, by simp [E, h]⟩
  have hE : ∀ fg, (E fg).card ≤ 2 ^ (K * P - s) := by
    rintro ⟨f, g⟩
    let T : Finset (Fin K × Fin P) := Finset.univ.image fun t => (j, v (g.1 t))
    have hT : T.card = s := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro t1 t2 h
      simp only [Prod.mk.injEq] at h
      exact g.2.injective (hv h.2)
    have hcardT : Fintype.card {x : Fin K × Fin P // x ∉ T} = K * P - s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hT, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    let φ : (Fin K → Fin P → Bool) → ({x : Fin K × Fin P // x ∉ T} → Bool) :=
      fun c x => c x.1.1 x.1.2
    have hinj : Set.InjOn φ (E (f, g)) := by
      intro c hc c' hc' heq
      simp only [E, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc hc'
      have hoff : ∀ x : Fin K × Fin P, x ∉ T → c x.1 x.2 = c' x.1 x.2 := fun x hx =>
        congrFun heq ⟨x, hx⟩
      funext k p
      by_cases hkp : (k, p) ∈ T
      · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hkp
        simp only [Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        have hn : (i, u (f.1 t)) ∉ T := by
          intro hm
          obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hm
          simp only [Prod.mk.injEq] at ht'
          exact hne ht'.1.symm
        rw [← hc t, ← hc' t]
        exact hoff _ hn
      · exact hoff (k, p) hkp
    calc (E (f, g)).card ≤ (Finset.univ : Finset ({x : Fin K × Fin P // x ∉ T} → Bool)).card :=
          Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
      _ = 2 ^ (K * P - s) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcardT]
  have hIP : Fintype.card (IncreasingPositions a s) = a.choose s := by
    rw [Fintype.card_congr (increasingPositionsEquiv a s), Fintype.card_finset_len, Fintype.card_fin]
  calc (segmentMatchingEvent s i j u v).card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ fg, (E fg).card := Finset.card_biUnion_le
    _ ≤ ∑ _fg : IncreasingPositions a s × IncreasingPositions a s, 2 ^ (K * P - s) :=
        Finset.sum_le_sum fun fg _ => hE fg
    _ = (a.choose s) ^ 2 * 2 ^ (K * P - s) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hIP, smul_eq_mul, sq]

theorem solution {K P a s : ℕ}
    (i j : Fin K) (hne : i ≠ j) (u v : Fin a → Fin P)
    (hv : Function.Injective v) (hs : s ≤ a) :
    ((segmentMatchingEvent s i j u v).card : ℝ) / (2 : ℝ) ^ (K * P) ≤
      ((a.choose s : ℝ) ^ 2) / (2 : ℝ) ^ s := by
  have hc := h49_card_sme (s := s) i j hne u v hv
  have haP : a ≤ P := by simpa using Fintype.card_le_of_injective v hv
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact i.elim0)
  have hsKP : s ≤ K * P := by nlinarith
  have hc' : ((segmentMatchingEvent s i j u v).card : ℝ) ≤ ((a.choose s : ℝ))^2 * 2^(K*P - s) := by
    exact_mod_cast hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((segmentMatchingEvent s i j u v).card : ℝ) * 2^s ≤ ((a.choose s : ℝ))^2 * 2^(K*P - s) * 2^s := by
        gcongr
    _ = ((a.choose s : ℝ))^2 * 2^(K*P) := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hsKP]

