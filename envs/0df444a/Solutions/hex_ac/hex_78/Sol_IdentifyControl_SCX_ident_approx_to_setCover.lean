-- Prove2me | solution 1 for IdentifyControl.SCX.ident_approx_to_setCover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:22:35.59406+00:00
-- url     : https://prove2.me/submissions/c453a68c-7f5d-40b0-9e5d-891db6294942

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Theorems.hex_a3.hex_6e.Thm_SetCoverThreshold_SetCover_SCT_mealy_polyTime
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Definitions.hex_ab.hex_49.Def_SetCoverThreshold_SetCover_Instance
import Theorems.hex_f3.hex_94.Thm_IdentifyControl_SCX_gadgetInst_spec
import Theorems.hex_99.hex_7b.Thm_IdentifyControl_SCX_gadget_encoder
import Theorems.hex_d9.hex_bb.Thm_IdentifyControl_SCX_gadget_decoder
import Theorems.hex_95.hex_9c.Thm_IdentifyControl_gadget_extract
import Theorems.hex_e1.hex_6e.Thm_IdentifyControl_gadget_build
import Theorems.hex_10.hex_ba.Thm_IdentifyControl_estimate_half

set_option autoImplicit false

open IdentifyControl IdentifyControl.SCX SetCoverThreshold.SetCover

lemma t62_count_ofFn {m : ℕ} (S : Finset (Fin m)) :
    (List.ofFn fun i : Fin m => decide (i ∈ S)).count true = S.card := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  have : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_rhs => rw [this]
  rw [Fin.univ_def]
  simp [Finset.filter, List.countP_eq_length_filter, Function.comp_def]

lemma t62_id : CookPvsNP.PolyTimeComputable (fun x : List (Option Bool) => x) := by
  have h : (fun x : List (Option Bool) => x) = SCT.mealy (fun (_ : Unit) (a : Option Bool) => ((), [a])) () := by
    funext x
    induction x with
    | nil => rfl
    | cons a x ih => simp only [SCT.mealy]; rw [← ih]; rfl
  rw [h]
  exact SCT.mealy_polyTime _ _

theorem ident_approx_main (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (n₀ : ℕ)
    (A : List Sym → List Sym) (hA : CookPvsNP.PolyTimeComputable A)
    (hspec : ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
      IsIdentifying I.toSet S ∧
      (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
        (S.card : ℝ) ≤ c * Real.log I.card * S'.card)) :
    SetCoverThreshold.SetCover.ApproximableWithin (fun n => c * (2 + δ) * Real.log n) := by
  obtain ⟨G, hG, hGe⟩ := gadget_encoder
  obtain ⟨D, hD, hDe⟩ := gadget_decoder
  obtain ⟨N, hN⟩ := estimate_half δ hδ
  have hAG : CookPvsNP.PolyTimeComputable (A ∘ G) := CookPvsNP.polyTimeComputable_comp G A hG hA
  have hT := CookPvsNP.polyTimeComputable_tagged_pair _ _ t62_id hAG
  refine ⟨_, CookPvsNP.polyTimeComputable_comp _ D hT hD, max N (max n₀ 1), ?_⟩
  intro I hn hcovI
  have hN1 : N ≤ I.n := le_trans (le_max_left _ _) hn
  have hn0 : n₀ ≤ I.n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ I.n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hcov : ∀ u : Fin I.n, ∃ T, u ∈ I.sets.get T := by
    intro u
    obtain ⟨T, hT, hu⟩ := hcovI u
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hT
    exact ⟨i, hu⟩
  obtain ⟨hcard, e, he⟩ := gadgetInst_spec I hcovI
  obtain ⟨S, hAS, hSid, hSr⟩ := hspec (gadgetInst I)
  have hll : 0 < ll I.n := Nat.pow_pos (by norm_num)
  have hout : ((D ∘ fun x => x.map (some ∘ Sum.inl) ++ none :: ((A ∘ G) x).map (some ∘ Sum.inr))
      I.encode).length = S.card / ll I.n := by
    simp only [Function.comp_apply, hGe, hAS, encSet]
    rw [hDe, List.length_replicate, t62_count_ofFn]
  rw [hout]
  set S₀ : Finset (Arc I.n I.sets.length) := S.map e.symm.toEmbedding with hS₀
  have hS₀e : S₀.map e.toEmbedding = S := by
    rw [hS₀, Finset.map_map]
    convert Finset.map_refl
    ext x; simp
  have hS₀id : IsIdentifying (Xsc I.sets.get) S₀ := by
    rw [he, hS₀e]; exact hSid
  have hS₀card : S₀.card = S.card := by rw [hS₀, Finset.card_map]
  constructor
  · obtain ⟨C, hC, hCle⟩ := gadget_extract I.sets.get hcov S₀ hS₀id
    refine ⟨C, hC, ?_⟩
    rw [Nat.le_div_iff_mul_le hll]
    rw [hS₀card] at hCle
    nlinarith
  · intro C₀ hC₀
    obtain ⟨S', hS'id, hS'card⟩ := gadget_build I.sets.get hcov C₀ hC₀
    have hS'J : IsIdentifying (gadgetInst I).toSet (S'.map e.toEmbedding) := (he S').mp hS'id
    have hJn : n₀ ≤ (gadgetInst I).card := by
      rw [hcard]
      calc n₀ ≤ I.n := hn0
        _ ≤ 1 * (I.n + 1) := by omega
        _ ≤ ll I.n * (I.n + 1) := Nat.mul_le_mul_right _ hll
    have hr := hSr hJn _ hS'J
    rw [Finset.card_map, hS'card, hcard] at hr
    have hC₀pos : 1 ≤ C₀.card := by
      obtain ⟨T, hT, _⟩ := hC₀ ⟨0, hn1⟩
      exact Finset.card_pos.mpr ⟨T, hT⟩
    have hest := hN I.n C₀.card hN1 hC₀pos
    have hllR : (0 : ℝ) < ll I.n := by exact_mod_cast hll
    have hdiv : ((S.card / ll I.n : ℕ) : ℝ) ≤ (S.card : ℝ) / ll I.n := Nat.cast_div_le
    have key : (S.card : ℝ) / ll I.n ≤
        c * (Real.log ((ll I.n : ℝ) * (I.n + 1)) * ((kk I.n : ℝ) / ll I.n + C₀.card)) := by
      rw [div_le_iff₀ hllR]
      have hr' : (S.card : ℝ) ≤ c * Real.log ((ll I.n : ℝ) * (I.n + 1)) *
          ((kk I.n : ℝ) + ll I.n * C₀.card) := by
        have := hr; push_cast at this; exact this
      have h1 : ((kk I.n : ℝ) / ll I.n + C₀.card) * ll I.n = (kk I.n : ℝ) + ll I.n * C₀.card := by
        field_simp
      have h2 : c * (Real.log ((ll I.n : ℝ) * (I.n + 1)) * ((kk I.n : ℝ) / ll I.n + C₀.card)) * ll I.n =
          c * Real.log ((ll I.n : ℝ) * (I.n + 1)) * ((kk I.n : ℝ) + ll I.n * C₀.card) := by
        rw [← h1]; ring
      linarith
    calc ((S.card / ll I.n : ℕ) : ℝ) ≤ (S.card : ℝ) / ll I.n := hdiv
      _ ≤ c * (Real.log ((ll I.n : ℝ) * (I.n + 1)) * ((kk I.n : ℝ) / ll I.n + C₀.card)) := key
      _ ≤ c * ((2 + δ) * Real.log I.n * C₀.card) := by
          exact mul_le_mul_of_nonneg_left hest hc.le
      _ = c * (2 + δ) * Real.log I.n * C₀.card := by ring

theorem solution (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (n₀ : ℕ)
    (A : List Sym → List Sym) (hA : CookPvsNP.PolyTimeComputable A)
    (hspec : ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
      IsIdentifying I.toSet S ∧
      (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
        (S.card : ℝ) ≤ c * Real.log I.card * S'.card)) :
    SetCoverThreshold.SetCover.ApproximableWithin (fun n => c * (2 + δ) * Real.log n) :=
  ident_approx_main c δ hc hδ n₀ A hA hspec
