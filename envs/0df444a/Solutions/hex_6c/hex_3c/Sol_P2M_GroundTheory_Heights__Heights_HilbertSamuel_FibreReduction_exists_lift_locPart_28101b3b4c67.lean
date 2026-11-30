-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_locPart_28101b3b4c67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:56:00.504827+00:00
-- url     : https://prove2.me/submissions/04635dfa-b43f-4568-8872-318580b58463

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_42.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_cellMon_lift_fe37fbcf1afc
import Theorems.hex_69.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_monomial_one_1b44b87f2f87
import Theorems.hex_35.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_monomial_one_of_zmod_971defb50c45
import Theorems.hex_c0.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_mk_mem_locPart_df53c0e0f35b
import Theorems.hex_a1.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_quotPart_5336937d9549
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_40.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mk_005246ee0b4a
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_ee.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_zero_bab5d903878b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution [Fact p.Prime] (I : ∀ k, Finset (ι k)) (a : K → ℤ)
    {x : LocalizedModule (KH.cellMon (ZMod p) I) (MRingOver (ZMod p) ι ⧸ GenOnFibres.idealOver y (ZMod p))}
    (hx : x ∈ KH.locPart ι (KH.quotPart (ZMod p) (GenOnFibres.idealOver y (ZMod p))) (KH.cellMon (ZMod p) I) a) :
    ∃ x' ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) (KH.cellMon ℤ I) a, redLoc y p I x' = x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, ⟨t, ht⟩, e, hte, hm, rfl⟩ := hx
    obtain ⟨d, rfl, hd⟩ := cellMon_lift ht
    obtain ⟨m', hm', rfl⟩ := exists_lift_quotPart y p _ hm
    refine ⟨LocalizedModule.mk m' ⟨_, hd⟩,
      mk_mem_locPart (homog_monomial_one_of_zmod p hte) hm', ?_⟩
    rw [redLoc_mk]
    congr 1
    exact Subtype.ext (map_monomial_one p d)
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨w', hw', rfl⟩ := hx'
    exact ⟨w + w', add_mem hw hw', map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨r.val • w, nsmul_mem hw _, ?_⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
