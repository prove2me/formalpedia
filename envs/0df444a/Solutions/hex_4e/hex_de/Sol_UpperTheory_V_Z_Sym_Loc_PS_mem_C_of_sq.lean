-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.mem_C_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:35.852805+00:00
-- url     : https://prove2.me/submissions/ee81ffee-3391-4a03-90b8-b40787a18960

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_86.hex_ff.Thm_UpperTheory_V_Z_Sym_Loc_PS_quo_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution {z : (Etau K τ)ˣ} (h : z ^ 2 ∈ Cint O τ) : z ∈ Cint O τ := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨IsIntegral.of_pow (n := 2) (by norm_num) ?_, IsIntegral.of_pow (n := 2) (by norm_num) ?_⟩
  · rwa [pow_two, ← quo_mul, ← pow_two]
  · rw [pow_two, ← quo_mul, ← pow_two]
    rwa [← inv_pow] at h2
end UpperTheory.V.Z.Sym.Loc.PS
