-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DiaRep.eq_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:22:07.751631+00:00
-- url     : https://prove2.me/submissions/c6ca4b9f-6bf1-431f-a768-cc32e12de674

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_4a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondRepresentation
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DiaRep
set_option linter.unusedSectionVars false
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ)
namespace GlobalTheory.Mem.Col2.DiaRep
theorem _root_.solution (hf : S.Free) (b : S.β) (g h : S.G b) (d : S.D b) (e : g • d = h • d) : g = h := by
  have h1 : (h⁻¹ * g) • d = d := by rw [mul_smul, e, inv_smul_smul]
  have h2 := hf b _ d h1
  exact (inv_mul_eq_one.1 h2).symm
end GlobalTheory.Mem.Col2.DiaRep
