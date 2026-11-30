-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.lat_ml
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:25:45.063452+00:00
-- url     : https://prove2.me/submissions/33778a5f-9882-4f5e-89ca-ac264cac048c

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_ed.hex_0f.Thm_UpperTheory_V_Z_Sym_Loc_PS_fg_ml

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
theorem _root_.solution {S : Set (Etau K τ)} (h : IsLat O τ S) (z : (Etau K τ)ˣ) : IsLat O τ (ml z S) := by
  refine ⟨fg_ml h.fg z, ?_⟩
  have e : ml z S = ⇑(LinearMap.mulLeft K (z : Etau K τ)) '' S := rfl
  rw [e, ← Submodule.map_span, h.span, Submodule.map_top, LinearMap.range_eq_top]
  intro w
  exact ⟨((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) * w, by simp⟩
end UpperTheory.V.Z.Sym.Loc.PS
