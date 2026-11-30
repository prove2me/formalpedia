-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.Dm_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:26:07.245335+00:00
-- url     : https://prove2.me/submissions/e906a011-1fac-4511-93f4-ef627202a033

import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
import Definitions.hex_31.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSAbs
import Definitions.hex_c9.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSApx
import Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSClsD
import Theorems.hex_da.hex_27.Thm_UpperTheory_V_Z_Sym_Glob_det_Dm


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
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution [IsTotallyReal F] (hneg : ∀ σ : F →+* ℝ, σ Δ < 0) (x : Dm Δ) (hx : x ≠ 0) :
    IsUnit (x : Matrix (Fin 2) (Fin 2) (Lsq F Δ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_Dm x.2]
  refine IsUnit.map _ (Ne.isUnit fun h => hx ?_)
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  set σ := (IsTotallyReal.complexEmbedding_isReal φ).embedding
  have hs := congrArg σ h
  simp only [map_sub, map_add, map_mul, map_pow, map_zero] at hs
  have hn := neg_pos.2 (hneg σ)
  have p1 := mul_nonneg hn.le (sq_nonneg (σ (x.1 0 0).im))
  have p2 := mul_nonneg hn.le (sq_nonneg (σ (x.1 0 1).im))
  have p3 := sq_nonneg (σ (x.1 0 0).re)
  have p4 := sq_nonneg (σ (x.1 0 1).re)
  have z : ∀ t : F, σ t ^ 2 = 0 → t = 0 := fun t ht => by simpa using ht
  have z' : ∀ t : F, -σ Δ * σ t ^ 2 = 0 → t = 0 := fun t ht => z t ((mul_eq_zero.1 ht).resolve_left hn.ne')
  have e0 : x.1 0 0 = 0 := QuadraticAlgebra.ext (z _ (by linarith)) (z' _ (by linarith))
  have e1 : x.1 0 1 = 0 := QuadraticAlgebra.ext (z _ (by linarith)) (z' _ (by linarith))
  refine Subtype.ext ?_
  ext i j : 1
  fin_cases i <;> fin_cases j
  · exact e0
  · exact e1
  · exact x.2.2.trans (by simp [e1])
  · exact x.2.1.trans (by simp [e0])
end UpperTheory.V.Z.Sym.Glob
