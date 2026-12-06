-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.DiaRep.evPt_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:48:25.72578+00:00
-- url     : https://prove2.me/submissions/42b5393f-e60e-4b85-b755-4d64708cc90b

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_4a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondRepresentation
import Theorems.hex_a5.hex_c8.Thm_GlobalTheory_Mem_Col2_DiaRep_tr_mul_apply
import Theorems.hex_65.hex_30.Thm_GlobalTheory_Mem_Col2_DiaRep_mk_smul
import Theorems.hex_f5.hex_ab.Thm_GlobalTheory_Mem_Col2_DiaRep_mv_smul_eq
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
theorem _root_.solution (hf : S.Free) (φ : S.Cl → Fr emb σ n → ℂ) (b : S.β) (g : S.G b) (d : S.D b) :
    evPt S emb σ φ b (g • d) = S.tr emb σ b g (evPt S emb σ φ b d) := by
  unfold evPt
  rw [mv_smul_eq S hf, tr_mul_apply, mk_smul]
end GlobalTheory.Mem.Col2.DiaRep
