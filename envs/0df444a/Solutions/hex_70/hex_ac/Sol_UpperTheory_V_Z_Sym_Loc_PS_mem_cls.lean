-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.mem_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:25:38.996482+00:00
-- url     : https://prove2.me/submissions/91da538d-5fbe-4d6c-b6a5-50cadff549e5

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_4c.hex_b7.Thm_UpperTheory_V_Z_Sym_Loc_PS_sc_val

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
theorem _root_.solution {S S' : Set (Etau K τ)} : S' ∈ cls τ S ↔ ∃ s : Kˣ, S' = ml (sc τ s) S := by
  have e : ∀ s : Kˣ, ml (sc τ s) S = (fun x => (s : K) • x) '' S := fun s => by
    simp only [ml, sc_val, Algebra.smul_def]
  show (∃ s : Kˣ, S' = _) ↔ _
  exact exists_congr fun s => by rw [e]
end UpperTheory.V.Z.Sym.Loc.PS
