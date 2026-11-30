-- Prove2me | solution 1 for KStar.TotallyRealRoots.length_torsionBy_fracMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:34:17.767136+00:00
-- url     : https://prove2.me/submissions/f9f23092-813f-4567-95e0-a7286d2f2f4c

import Definitions.hex_92.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_FinrankAdjoinRootsEqRootDeg
import Definitions.hex_11.hex_ee.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAbelian
import Definitions.hex_b5.hex_5b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_SumArith
import Definitions.hex_6d.hex_7f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_Generate
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
import Definitions.hex_ee.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_CostCond
import Definitions.hex_9f.hex_dc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthFrac
import Definitions.hex_80.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_RestrictScalarsTwistInvOver
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_12.hex_ea.Thm_KStar_Selmer_coefMap_apply
import Theorems.hex_32.hex_7e.Thm_KStar_Selmer_length_kernel_fraction_module_eq_addVal_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
open IsDiscreteValuationRing
variable (l : ℕ) [Fact l.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[l] O]
variable {l O}
variable [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
omit [Algebra ℤ_[l] O]
namespace KStar.TotallyRealRoots
theorem _root_.solution (b : O) :
    Module.length O (Submodule.torsionBy O (Selmer.FracMod O K) b) = addVal O b := by
  classical
  let Φ : Matrix (Fin 1) (Fin 1) O := Matrix.of (fun _ _ => b)
  have hdet : Φ.det = b := by simp [Φ, Matrix.det_unique]
  conv_rhs => rw [← hdet]
  rw [← Selmer.length_kernel_fraction_module_eq_addVal_det (K := K) Φ]
  let e : (Fin 1 → Selmer.FracMod O K) ≃ₗ[O] Selmer.FracMod O K := LinearEquiv.funUnique (Fin 1) O _
  have hmap : (Selmer.H1c Φ (Selmer.FracMod O K)).map (e : (Fin 1 → Selmer.FracMod O K) →ₗ[O] Selmer.FracMod O K) =
      Submodule.torsionBy O (Selmer.FracMod O K) b := by
    ext x
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, Submodule.mem_torsionBy_iff]
    simp only [Selmer.H1c, LinearMap.mem_ker]
    constructor
    · intro hx
      have h0 := congrFun hx 0
      rw [Selmer.coefMap_apply] at h0
      simpa [Φ, e] using h0
    · intro hx
      funext i
      rw [Selmer.coefMap_apply]
      simpa [Φ, e] using hx
  rw [← hmap]
  exact ((e.submoduleMap _).length_eq).symm
end KStar.TotallyRealRoots
