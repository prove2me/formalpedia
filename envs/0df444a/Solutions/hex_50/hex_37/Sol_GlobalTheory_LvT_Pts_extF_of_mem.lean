-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.extF_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:04.408672+00:00
-- url     : https://prove2.me/submissions/e02322eb-8cda-46c8-8261-7ca503e698f6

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
theorem _root_.solution (g : Module.Dual (Res P) (TDat.Red M P)) {x : Fin n → E} (hx : x ∈ localization₂ P.asIdeal M) :
    TDat.extF M P g x = g (redL M P x) := by
  obtain ⟨s, hs, hx'⟩ := (memLoc P M _).1 hx
  have h : ∃ a : Res P, ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∃ z : M, (z : Fin n → E) = s • x ∧
      g (Submodule.Quotient.mk z) = Ideal.Quotient.mk P.asIdeal s * a :=
    ⟨g (redL M P x), s, hs, ⟨_, hx'⟩, rfl, by rw [← redL_spec hs hx', map_smul]; rfl⟩
  unfold TDat.extF
  rw [dif_pos h]
  obtain ⟨t, ht, ⟨z, hz⟩, e, h2⟩ := h.choose_spec
  obtain rfl : z = t • x := e
  apply mul_left_cancel₀ (mk_ne_zero ht)
  rw [← h2, ← redL_spec ht hz, map_smul]
  rfl
end GlobalTheory.LvT.Pts
