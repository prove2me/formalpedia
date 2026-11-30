-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.stab_re_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:27:12.428674+00:00
-- url     : https://prove2.me/submissions/ed599ebf-cb1c-464b-971d-778b968d5c2c

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
import Theorems.hex_cb.hex_09.Thm_UpperTheory_V_Z_Sym_Glob_stab_star_int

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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ : K}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {x : Lsq K Δ} (h : IsIntegral O x) : IsIntegral O (2 * x.re) := by
  have h2 := h.add (stab_star_int h)
  have e : x + star x = algebraMap K (Lsq K Δ) (2 * x.re) := by
    ext <;> simp <;> ring
  rw [e] at h2
  exact (isIntegral_algebraMap_iff (fun a b hab => by simpa using congrArg QuadraticAlgebra.re hab)).1 h2
end UpperTheory.V.Z.Sym.Glob
