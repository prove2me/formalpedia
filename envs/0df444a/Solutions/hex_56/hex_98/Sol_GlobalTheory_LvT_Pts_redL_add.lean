-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.redL_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:15:54.389038+00:00
-- url     : https://prove2.me/submissions/cff4686e-e251-4f5c-9bba-107b6b339d9c

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_48.hex_7b.Thm_GlobalTheory_LvT_Pts_redL_spec
import Theorems.hex_21.hex_8a.Thm_GlobalTheory_LvT_Pts_redL_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
variable {E : Type} [Field E] [NumberField E]
variable {n : ℕ}
variable {M : Submodule (𝓞 E) (Fin n → E)} {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution {x y : Fin n → E} (hx : x ∈ localization₂ P.asIdeal M) (hy : y ∈ localization₂ P.asIdeal M) :
    redL M P (x + y) = redL M P x + redL M P y := by
  obtain ⟨s, hs, hx⟩ := (memLoc P M _).1 hx
  obtain ⟨t, ht, hy⟩ := (memLoc P M _).1 hy
  have h1 : (s * t) • x ∈ M := by rw [mul_comm, mul_smul]; exact M.smul_mem _ hx
  have h2 : (s * t) • y ∈ M := by rw [mul_smul]; exact M.smul_mem _ hy
  refine redL_eq (mul_notMem hs ht) (by rw [smul_add]; exact M.add_mem h1 h2) ?_
  rw [smul_add, redL_spec (mul_notMem hs ht) h1, redL_spec (mul_notMem hs ht) h2, ← Submodule.Quotient.mk_add]
  congr 1
  exact Subtype.ext (smul_add _ _ _).symm
end GlobalTheory.LvT.Pts
