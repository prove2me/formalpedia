-- Prove2me | solution 1 for PositivityTheory.HtPt.Rd.chain_partial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:28:03.013019+00:00
-- url     : https://prove2.me/submissions/21dc622e-0350-4ba5-952f-b598e6c9bce5

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_aa.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdBase
import Definitions.hex_f2.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterExistsStatement
import Definitions.hex_c6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupRestrictionStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
import Definitions.hex_83.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalIdealStatement
import Definitions.hex_c4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupCharactersStatement
import Definitions.hex_65.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdChain
import Theorems.hex_e8.hex_50.Thm_PositivityTheory_HtPt_Rd_IsChain_quot
import Theorems.hex_4b.hex_7d.Thm_PositivityTheory_HtPt_Rd_IsChain_mem
import Theorems.hex_44.hex_68.Thm_PositivityTheory_HtPt_Rd_IsChain_sub
import Theorems.hex_5b.hex_89.Thm_PositivityTheory_HtPt_Rd_chain_le
import Theorems.hex_1d.hex_24.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_fundamental_ideal
import Theorems.hex_f3.hex_da.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_subgroup_characters
import Theorems.hex_8f.hex_02.Thm_GlobalTheory_T_stable_hopf_order_fundamental_ideal
import Theorems.hex_33.hex_43.Thm_GlobalTheory_T_stable_hopf_order_subgroup_characters
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_T_stable_hopf_order_subgroup_restriction
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_T_stable_hopf_order_subgroup_translation
import Theorems.hex_98.hex_48.Thm_GlobalTheory_T_teichmuller_character_exists
import Theorems.hex_83.hex_88.Thm_PositivityTheory_HtPt_Rd_quot_step
import Theorems.hex_a1.hex_a3.Thm_PositivityTheory_HtPt_Rd_sub_stepRes
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd
variable (hex : type_of% @GlobalTheory.T.teichmuller_character_exists) (hsq : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_restriction)
  (hsplit : type_of% @GlobalTheory.T.stable_hopf_order_fundamental_ideal) (hos : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_characters)
  (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
  (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] (hv : v.Integers R)
  (hp : v (p : C) < 1) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ)
  (hF : Fintype.card F = p ^ f)
include hex hsq hsplit hos hv hp hF
namespace PositivityTheory.HtPt.Rd
theorem _root_.solution (hstep : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_translation) (χ : MulChar F R) (n : ℕ) (N : Type)
    [AddCommGroup N] [Module F N] [Fintype N]
    [DecidableEq N] (AA : HopfOrder (C := C) R N) (hst : FStable F AA.carrier)
    (K : ℕ → Submodule F N) (t : ℕ → N) (h : IsChain n K t) (s : ℕ → NNReal)
    (hs : ∀ i < n, HasLen v R (OmType (stepOrder AA.carrier (K i) (t i)) χ) (s i))
    (hr : HasLen v R (OmType AA.carrier χ) (∏ i ∈ Finset.range n, s i)) (j : ℕ) :
    HasLen v R (OmType (AA.carrier.map (LinearMap.funLeft R C (Subtype.val : K j → N))) χ)
      (∏ i ∈ Finset.range (min j n), s i) := by
  classical
  obtain ⟨σ, hσ⟩ := hex p C v R hv hp F f hF
  have : Finite (N ⧸ K j) := Finite.of_surjective _ (K j).mkQ_surjective
  let _ : Fintype (N ⧸ K j) := Fintype.ofFinite _
  let _ : Fintype (K j) := Fintype.ofFinite _
  obtain ⟨⟨AK, hK, hKs⟩, ⟨AQ, hQ, hQs⟩, -⟩ := hsq p C v R hv hp F f hF N AA hst (K j)
  obtain ⟨a, -, ha⟩ := (hsplit p C v R hv hp F f hF _ AK hKs σ hσ).1 χ
  obtain ⟨b, hb0, hb⟩ := (hsplit p C v R hv hp F f hF _ AQ hQs σ hσ).1 χ
  have h1 := chain_le hex hsq hsplit hos p C v R hv hp F f hF χ _ _ AQ hQs _ _ (h.quot j)
    (fun i => s (j + i)) b (fun i hi => by
      rw [hQ, quot_step _ (h.mono (by omega))]
      exact hs _ (by omega)) hb
  have h2 := chain_le hex hsq hsplit hos p C v R hv hp F f hF χ _ _ AK hKs _ _ (h.sub j)
    s a (fun i hi => by
      rw [(hstep p C v R hv hp F f hF _ AK hKs _ _ ((h.sub j).notMem i hi)).2, hK,
        sub_stepRes _ (h.mono (by omega)), dif_pos (h.mem hi),
        ← (hstep p C v R hv hp F f hF _ AA hst _ _ (h.notMem i (by omega))).2]
      exact hs _ (by omega)) ha
  rw [hK] at ha
  rw [hQ] at hb
  have h4 := hos p C v R hv hp F f hF N AA hst (K j) χ _ _ _ ha hb hr
  have h5 : ∏ i ∈ Finset.range n, s i =
      (∏ i ∈ Finset.range (min j n), s i) * ∏ i ∈ Finset.range (n - j), s (j + i) := by
    rcases le_total j n with h6 | h6
    · rw [min_eq_left h6, ← Finset.prod_range_add, Nat.add_sub_cancel' h6]
    · rw [min_eq_right h6, Nat.sub_eq_zero_of_le h6, Finset.prod_range_zero, mul_one]
  rw [h5] at h4
  have h7 : a ≤ ∏ i ∈ Finset.range (min j n), s i :=
    le_of_mul_le_mul_right (h4.trans (mul_le_mul_right h1 _)) (pos_iff_ne_zero.2 hb0)
  rw [← le_antisymm h7 h2]
  exact ha
end PositivityTheory.HtPt.Rd
