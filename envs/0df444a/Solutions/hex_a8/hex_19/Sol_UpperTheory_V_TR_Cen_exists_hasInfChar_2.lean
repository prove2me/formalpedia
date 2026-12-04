-- Prove2me | solution 2 for UpperTheory.V.TR.Cen.exists_hasInfChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:29:42.908268+00:00
-- url     : https://prove2.me/submissions/4ead7294-4353-4cae-9c3a-9c49ec1ffea9

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Theorems.hex_fa.hex_db.Thm_UpperTheory_V_TR_Cen_exists_cap_scalar
import Theorems.hex_a6.hex_74.Thm_GlobalTheory_CuspRep_exists_multiset_qdet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host
open GlobalTheory.CuspRep (Af GA finGL)
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.Cen
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
namespace UpperTheory.V.TR.Cen
theorem _root_.solution (π : CuspSub E a) (v : InfinitePlace E) : ∃ m, π.HasInfChar v m := by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ h0
  obtain ⟨m, hm, h⟩ := GlobalTheory.CuspRep.exists_multiset_qdet (Eop (a := a) v) (((a : ℂ) - 1) / 2) φ f hf
  refine ⟨m, hm, fun u ψ hψ => ?_⟩
  obtain ⟨c, h1⟩ := exists_cap_scalar π
  have h2 : f (cap v u φ) = _ := h u
  rw [h1 v u φ hφ, map_smul, hf, smul_eq_mul, mul_one] at h2
  rw [h1 v u ψ hψ, h2]
end UpperTheory.V.TR.Cen
