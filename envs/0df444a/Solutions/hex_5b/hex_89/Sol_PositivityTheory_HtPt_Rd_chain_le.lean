-- Prove2me | solution 1 for PositivityTheory.HtPt.Rd.chain_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:25:05.012454+00:00
-- url     : https://prove2.me/submissions/69320600-c922-4eda-801d-279c7dd07555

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
import Theorems.hex_1d.hex_24.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_fundamental_ideal
import Theorems.hex_f3.hex_da.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_subgroup_characters
import Theorems.hex_8f.hex_02.Thm_GlobalTheory_T_stable_hopf_order_fundamental_ideal
import Theorems.hex_33.hex_43.Thm_GlobalTheory_T_stable_hopf_order_subgroup_characters
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_T_stable_hopf_order_subgroup_restriction
import Theorems.hex_98.hex_48.Thm_GlobalTheory_T_teichmuller_character_exists
import Theorems.hex_34.hex_2c.Thm_PositivityTheory_HtPt_Rd_hasLen_line
import Theorems.hex_8e.hex_cc.Thm_PositivityTheory_HtPt_Rd_hasLen_trivial
import Theorems.hex_83.hex_88.Thm_PositivityTheory_HtPt_Rd_quot_step
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
theorem _root_.solution (χ : MulChar F R) (n : ℕ) : ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N]
    [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier →
    ∀ (K : ℕ → Submodule F N) (t : ℕ → N), IsChain n K t → ∀ (s : ℕ → NNReal) (r : NNReal),
    (∀ i < n, HasLen v R (OmType (stepOrder AA.carrier (K i) (t i)) χ) (s i)) →
    HasLen v R (OmType AA.carrier χ) r → ∏ i ∈ Finset.range n, s i ≤ r := by
  classical
  induction n with
  | zero =>
    intro N _ _ _ _ AA hst K t h s r hs hr
    have : Subsingleton N := (Submodule.subsingleton_iff F).1
      (subsingleton_of_bot_eq_top (h.zero.symm.trans h.top))
    rw [hasLen_trivial hv hr]
    simp
  | succ n ih =>
    intro N _ _ _ _ AA hst K t h s r hs hr
    obtain ⟨σ, hσ⟩ := hex p C v R hv hp F f hF
    have : Finite (N ⧸ K 1) := Finite.of_surjective _ (K 1).mkQ_surjective
    let _ : Fintype (N ⧸ K 1) := Fintype.ofFinite _
    let _ : Fintype (K 1) := Fintype.ofFinite _
    obtain ⟨-, ⟨AQ, hQ, hQs⟩, -⟩ := hsq p C v R hv hp F f hF N AA hst (K 1)
    obtain ⟨b, -, hb⟩ := (hsplit p C v R hv hp F f hF _ AQ hQs σ hσ).1 χ
    have h1 := ih _ AQ hQs _ _ (h.quot 1) (fun i => s (1 + i)) b (fun i hi => by
      rw [hQ, quot_step _ (h.mono (by omega))]
      exact hs _ (by omega)) hb
    have ht : t 0 ≠ 0 := fun h0 => h.notMem 0 (by omega) (h0 ▸ Submodule.zero_mem _)
    have h2 := hs 0 (by omega)
    rw [h.zero] at h2
    have h3 := hasLen_line _ ht h2
    have hK : Submodule.span F {t 0} = K 1 := by
      rw [h.succ 0 (by omega), h.zero, bot_sup_eq]
    rw [hK] at h3
    rw [hQ] at hb
    have h4 := hos p C v R hv hp F f hF N AA hst (K 1) χ _ _ _ h3 hb hr
    rw [add_comm n 1, Finset.prod_range_add]
    refine le_trans ?_ h4
    rw [Finset.prod_range_one]
    exact mul_le_mul_right h1 _
end PositivityTheory.HtPt.Rd
