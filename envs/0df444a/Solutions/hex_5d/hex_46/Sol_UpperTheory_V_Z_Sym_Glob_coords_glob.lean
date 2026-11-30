-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.coords_glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:27:06.8691+00:00
-- url     : https://prove2.me/submissions/6ecc105f-f77e-4f6b-a154-0d15dd21184a

import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
import Theorems.hex_e6.hex_a4.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_coords
import Theorems.hex_1e.hex_7d.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_glob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {a : Lsq F Δ} (h : ∀ v : Pl F, IsIntegral (Ov v) (lmap (cv v) Δ a)) {m : ℕ} (hm : IsIntegral ℤ ((m : F) * Δ)) :
    IsIntegral ℤ (2 * m * Δ * a.re) ∧ IsIntegral ℤ (2 * m * Δ * a.im) := by
  have := fun v : Pl F => isIntegral_coords (h v) (m := (m : Kv v)) (isIntegral_natCast _)
    (by simpa using isIntegral_glob.1 hm v)
  refine ⟨isIntegral_glob.2 fun v => ?_, isIntegral_glob.2 fun v => ?_⟩
  · simpa [lmap, map_ofNat] using (this v).1
  · simpa [lmap, map_ofNat] using (this v).2
end UpperTheory.V.Z.Sym.Glob
