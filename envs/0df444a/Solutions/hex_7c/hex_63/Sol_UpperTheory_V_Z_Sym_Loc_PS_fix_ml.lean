-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.fix_ml
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:25:59.776177+00:00
-- url     : https://prove2.me/submissions/aabb0fcb-52b4-47cb-a609-7c4a8dc39a72

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_9b.hex_97.Thm_UpperTheory_V_Z_Sym_Loc_PS_nU_val
import Theorems.hex_a2.hex_ce.Thm_UpperTheory_V_Z_Sym_Loc_PS_mem_ml
import Theorems.hex_ed.hex_0f.Thm_UpperTheory_V_Z_Sym_Loc_PS_fg_ml
import Theorems.hex_4d.hex_73.Thm_UpperTheory_V_Z_Sym_Loc_PS_stab_ml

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
theorem _root_.solution {S : Set (Etau K τ)} {t : K} (z : (Etau K τ)ˣ) (h : IsFixP O τ (t * nU z) S) : IsFixP O τ t (ml z S) := by
  have key : ∀ x y : Etau K τ, t * (nU z : K) * (x * star (((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) * y)).im
      = t * (((z : Etau K τ) * x) * star y).im := by
    intro x y
    have hz : star (z : Etau K τ) * star (((z⁻¹ : (Etau K τ)ˣ) : Etau K τ)) = 1 := by
      rw [← star_mul, Units.inv_mul, star_one]
    have e1 : ((z : Etau K τ) * x) * star y
        = algebraMap K (Etau K τ) (nU z) * (x * star (((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) * y)) := by
      rw [nU_val, algebraMap_norm_eq_mul_star, star_mul]
      linear_combination (-((z : Etau K τ) * x * star y)) * hz
    rw [e1]
    simp
    ring
  refine ⟨fg_ml h.fg z, fun y => ?_, stab_ml h.stab z⟩
  rw [mem_ml, h.dual]
  constructor
  · rintro H _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← key x y]
    exact H x hx
  · intro H x hx
    rw [key x y]
    exact H _ ⟨x, hx, rfl⟩
end UpperTheory.V.Z.Sym.Loc.PS
