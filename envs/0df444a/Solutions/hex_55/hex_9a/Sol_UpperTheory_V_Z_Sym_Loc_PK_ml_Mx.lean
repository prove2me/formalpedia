-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.ml_Mx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:52.47182+00:00
-- url     : https://prove2.me/submissions/692c3488-f273-41b0-9041-6817b77895cd

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_c8.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_IntDown
import Theorems.hex_a2.hex_ce.Thm_UpperTheory_V_Z_Sym_Loc_PS_mem_ml


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc.PK
theorem _root_.solution {u : (Etau K τ)ˣ} (h : IsIntegral O (u : Etau K τ)) (h' : IsIntegral O ((u⁻¹ : (Etau K τ)ˣ) : Etau K τ)) : PS.ml u (Mx O τ) = Mx O τ := by
  ext w
  rw [PS.mem_ml]
  exact ⟨fun hw => show IsIntegral O w by simpa using h.mul hw, fun hw => h'.mul hw⟩
end UpperTheory.V.Z.Sym.Loc.PK
