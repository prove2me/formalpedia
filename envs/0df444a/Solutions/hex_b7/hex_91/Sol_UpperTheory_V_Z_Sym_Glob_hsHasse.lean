-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.hsHasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:23:52.880953+00:00
-- url     : https://prove2.me/submissions/4066eaeb-f89b-47a7-aefd-ab70396f3736

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_c7.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_HsHasse
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_QNorm_hasseNormSt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.Z.Sym.Loc in
private theorem hs_eq_one_iff {K : Type} [Field K] (d x : K) :
    hs d x = 1 ↔ ∃ a b : K, x = a ^ 2 - d * b ^ 2 := by
  unfold hs
  constructor
  · intro h
    by_contra hn
    rw [if_neg (fun ⟨a, b, e⟩ => hn ⟨a, b, e.symm⟩)] at h
    norm_num at h
  · rintro ⟨a, b, e⟩
    exact if_pos ⟨a, b, e.symm⟩
end

set_option autoImplicit false

namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Glob.HsHasse := by
  intro F _ _ d x hd hx hr hf
  rw [hs_eq_one_iff]
  exact GlobalTheory.QNorm.hasseNormSt F d x hd hx (fun σ => (hs_eq_one_iff _ _).1 (hr σ))
    (fun v => (hs_eq_one_iff _ _).1 (hf v))
end UpperTheory.V.Z.Sym.Glob
