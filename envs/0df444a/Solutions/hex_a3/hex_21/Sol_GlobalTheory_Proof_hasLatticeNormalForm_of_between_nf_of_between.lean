-- Prove2me | solution 1 for GlobalTheory.Proof.hasLatticeNormalForm_of_between.nf_of_between
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:22:23.099479+00:00
-- url     : https://prove2.me/submissions/50cd5bd2-4d9b-4bd5-a1cf-efdf2eef8e5a

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_3c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormBoundsUnfolding
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetween
import Theorems.hex_71.hex_35.Thm_GlobalTheory_Proof_hasLatticeNormalForm_of_between_read_bounds
import Theorems.hex_7a.hex_e4.Thm_GlobalTheory_Proof_hasLatticeNormalForm_of_between_nfLat_of_eq_zero
import Theorems.hex_f6.hex_c3.Thm_GlobalTheory_QNormal_lamYat_coe
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_QNormal_mem_stdAt_iff
import Theorems.hex_61.hex_04.Thm_GlobalTheory_T_normal_form_bounds_unfolding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.hasLatticeNormalForm_of_between
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm GlobalTheory.Proof.normal_form_bounds_unfolding
namespace GlobalTheory.Proof.hasLatticeNormalForm_of_between
theorem _root_.solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), P ∉ Pr.vGs → ∀ (h ρ : AutY X R j) (e : Fin (cOf R j) → ℤ) (z : Sp X.E (R.N j)), ρ ∈ Loc.R1 X.E (R.N j) (cOf R j) → Between j P h → (ρ * h) '' {v | IntV P v} = GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm.nfLat P (R.N j) (cOf R j) e z → GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm.NF Pr j P (ρ * h) := by
  intro X Pr R j P hP h ρ e z hρ hb hL
  obtain ⟨he, hz⟩ := read_bounds P j h ρ e z hρ hb.1 hb.2 hL
  rcases Nat.eq_zero_or_pos (cOf R j) with hc | hc
  · exact ⟨e, 0, he, zero_mem _, by rw [lamYat_coe hP, hL, nfLat_of_eq_zero P hc e z 0]⟩
  · exact ⟨e, z, he, (mem_stdAt_iff _).2 (hz hc), by rw [lamYat_coe hP, hL]⟩
end GlobalTheory.Proof.hasLatticeNormalForm_of_between
