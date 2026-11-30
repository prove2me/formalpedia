-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.exists_DX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:18.101445+00:00
-- url     : https://prove2.me/submissions/f2fd22e6-d896-48ed-ac39-26f80e5c5c06

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Theorems.hex_a2.hex_2c.Thm_UpperTheory_V_Z_Sym_Glob_FK_shape_qm
import Theorems.hex_0b.hex_1c.Thm_UpperTheory_V_Z_Sym_Glob_FK_mem_DX
import Theorems.hex_59.hex_24.Thm_UpperTheory_V_Z_Sym_Glob_FK_det_qm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}
variable (O : Type) [CommRing O] [Algebra O K]
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution {a b : Lsq K Δ} (h : a.re ^ 2 - Δ * a.im ^ 2 + b.re ^ 2 - Δ * b.im ^ 2 ≠ 0) : ∃ g : DX Δ, mt g = qm a b := by
  have hu : IsUnit (qm a b).det := by
    rw [det_qm]
    exact ((Units.mk0 _ h).map (algebraMap K (Lsq K Δ)).toMonoidHom).isUnit
  refine ⟨⟨Matrix.GeneralLinearGroup.mk'' (qm a b) hu, (mem_DX _).2 (shape_qm a b)⟩, rfl⟩
end UpperTheory.V.Z.Sym.Glob.FK
