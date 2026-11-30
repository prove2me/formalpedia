-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.mem_KD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:10.119338+00:00
-- url     : https://prove2.me/submissions/e2ac89cb-2465-4ff1-a184-feec758f4006

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Theorems.hex_2f.hex_21.Thm_UpperTheory_V_Z_Sym_Glob_FK_shape_mt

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
theorem _root_.solution (g : DX Δ) : g ∈ KD Δ O ↔ mt g ∈ RL Δ O ∧ mt g⁻¹ ∈ RL Δ O := by
  rw [KD, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    have e1 : mt g = (u : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq K Δ))).map Subtype.val := by
      show ((g : GL (Fin 2) (Lsq K Δ)) : Matrix (Fin 2) (Fin 2) (Lsq K Δ)) = _
      rw [← hu]; rfl
    have e2 : mt g⁻¹ = ((u⁻¹ : GL (Fin 2) (integralClosure O (Lsq K Δ))) : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq K Δ))).map Subtype.val := by
      show (((g⁻¹ : DX Δ) : GL (Fin 2) (Lsq K Δ)) : Matrix (Fin 2) (Fin 2) (Lsq K Δ)) = _
      rw [Subgroup.coe_inv, ← hu, ← map_inv]; rfl
    refine ⟨⟨shape_mt g, fun i j => ?_⟩, ⟨shape_mt g⁻¹, fun i j => ?_⟩⟩
    · rw [e1]; exact ((u : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq K Δ))) i j).2
    · rw [e2]; exact (((u⁻¹ : GL (Fin 2) (integralClosure O (Lsq K Δ))) : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq K Δ))) i j).2
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    let f := (integralClosure O (Lsq K Δ)).val.toRingHom
    let A : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq K Δ)) := Matrix.of fun i j => ⟨mt g i j, h1 i j⟩
    let B : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq K Δ)) := Matrix.of fun i j => ⟨mt g⁻¹ i j, h2 i j⟩
    have hA : A.map f = mt g := rfl
    have hB : B.map f = mt g⁻¹ := rfl
    have inj : Function.Injective (fun M : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq K Δ)) => M.map f) :=
      fun M N h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
    have hAB : A * B = 1 := inj (by
      simp only [Matrix.map_mul, hA, hB, Matrix.map_one f (map_zero f) (map_one f)]
      show mt (g * g⁻¹) = 1
      rw [mul_inv_cancel]; rfl)
    have hBA : B * A = 1 := inj (by
      simp only [Matrix.map_mul, hA, hB, Matrix.map_one f (map_zero f) (map_one f)]
      show mt (g⁻¹ * g) = 1
      rw [inv_mul_cancel]; rfl)
    exact ⟨⟨A, B, hAB, hBA⟩, Units.ext hA⟩
end UpperTheory.V.Z.Sym.Glob.FK
