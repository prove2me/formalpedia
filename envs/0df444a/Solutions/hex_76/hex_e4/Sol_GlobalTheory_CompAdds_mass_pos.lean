-- Prove2me | solution 1 for GlobalTheory.CompAdds.mass_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:53:40.857918+00:00
-- url     : https://prove2.me/submissions/99bfb5d3-997f-4faa-a60a-2cdfac480336

import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemOfMemSpan
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerRealizeEqZero
import Definitions.hex_8c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGramComp
import Definitions.hex_8e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegScale
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalMulVecApply
import Definitions.hex_b0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentRanksDegreesAddWithMasses
import Theorems.hex_1c.hex_c3.Thm_GlobalTheory_CompAdds_pos_of_hasGram
import Theorems.hex_f1.hex_86.Thm_GlobalTheory_CompAdds_normRes_nonneg
import Theorems.hex_e6.hex_25.Thm_GlobalTheory_CompAdds_normRes_conj
import Theorems.hex_2c.hex_d0.Thm_GlobalTheory_CompAdds_mass_nonneg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_40.hex_68.Thm_GlobalTheory_BadShare_mass_nonneg
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompAdds
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (V : (c.F →+* ℂ) → HSp D)
  (dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r)
variable {U V dict} {G : WTZ D.host.E}
namespace GlobalTheory.CompAdds
theorem _root_.solution (hO : Orthogonal U V dict G) (Z : Comp Xo c) (hR : HasGram (normRes U V dict Z G))
    (hr : rankOn U Z G ≠ 0) (σ : c.F →+* ℂ) : 0 < mass U V dict Z σ := by
  have hne : latOn U Z G ≠ ⊥ := fun h0 => hr (by
    rw [show rankOn U Z G = Module.finrank c.F (Submodule.span c.F ((latOn U Z G : Submodule _ _) : Set (cuspOn U Z G)))
      from rfl, h0, Submodule.bot_coe, Submodule.span_zero_singleton, finrank_bot])
  obtain ⟨f, -, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hp := pos_of_hasGram hR (normRes_nonneg U V dict Z G) (normRes_conj U V dict Z G) hf σ
  have h1 := (hO σ).2 Z f
  refine lt_of_le_of_ne (mass_nonneg U V dict Z σ) fun h0 => ?_
  rw [← h0, zero_mul] at h1
  exact hp.ne' ((pow_eq_zero_iff two_ne_zero).1 h1)
end GlobalTheory.CompAdds
