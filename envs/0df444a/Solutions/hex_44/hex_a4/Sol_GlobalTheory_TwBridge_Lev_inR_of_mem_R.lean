-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.inR_of_mem_R
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:28:21.928299+00:00
-- url     : https://prove2.me/submissions/dd825bf9-5d3b-4b2d-ad14-d57592a8355d

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Theorems.hex_16.hex_4c.Thm_GlobalTheory_TwBridge_Lev_inR_embX
import Theorems.hex_b4.hex_ad.Thm_GlobalTheory_TwBridge_Lev_inR_mul
import Theorems.hex_41.hex_10.Thm_GlobalTheory_TwBridge_Lev_inR_of_inN
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Lev
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
theorem solution {g : GL (n ⊕ Fin c) k} (h : g ∈ GlobalTheory.RootEx.R k n c 1) : InR g.val := by
  let S : Subgroup (GL (n ⊕ Fin c) k) :=
    { carrier := {g | InR g.val ∧ InR (g⁻¹).val}
      one_mem' := by
        have : InR (1 : GL (n ⊕ Fin c) k).val := by simpa using inR_embX (c := c) (1 : GL n k)
        exact ⟨this, by rwa [inv_one]⟩
      mul_mem' := fun {a b} ha hb => ⟨inR_mul ha.1 hb.1, by rw [_root_.mul_inv_rev]; exact inR_mul hb.2 ha.2⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  have : GlobalTheory.RootEx.R k n c 1 ≤ S := by
    refine sup_le ?_ fun u hu => ⟨inR_of_inN (Model.mem_N_iff.1 hu), inR_of_inN (Model.mem_N_iff.1 (inv_mem hu))⟩
    rintro _ ⟨γ, rfl⟩
    exact ⟨inR_embX γ, by rw [← map_inv]; exact inR_embX _⟩
  exact (this h).1
