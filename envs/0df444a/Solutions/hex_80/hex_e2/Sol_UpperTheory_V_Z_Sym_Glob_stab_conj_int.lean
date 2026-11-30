-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.stab_conj_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:23:46.355523+00:00
-- url     : https://prove2.me/submissions/252f87e9-25ae-48d4-84a3-a7347428bc78

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab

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
theorem _root_.solution {v : Pl F} {d a : Kv v} (g x : U3 d)
    (h1 : ∀ i j, IsIntegral (Ov v) (a • (g : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) i j))
    (h2 : ∀ i j, IsIntegral (Ov v) (a • ((g⁻¹ : U3 d) : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) i j))
    (h : g⁻¹ * x * g ∈ KU (Ov v) d) (i j : Fin 3) :
    IsIntegral (Ov v) ((a * a) • (x : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) i j) := by
  set G : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d) := (g : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) with hG
  set Gi : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d) := ((g⁻¹ : U3 d) : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) with hGi
  set Y : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d) := ((g⁻¹ * x * g : U3 d) : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) with hYd
  have hxe : (x : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) = G * Y * Gi := by
    have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    conv_lhs => rw [e]
    rfl
  have hY : ∀ k l, IsIntegral (Ov v) (Y k l) := fun k l => (h k l).1
  have hm : (a * a) • (G * Y * Gi) = (a • G) * Y * (a • Gi) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hxe, ← Matrix.smul_apply, hm]
  let S := integralClosure (Ov v) (Lsq (Kv v) d)
  show ((a • G) * Y * (a • Gi)) i j ∈ S
  rw [Matrix.mul_apply]
  refine S.sum_mem (fun l _ => S.mul_mem ?_ ?_)
  · rw [Matrix.mul_apply]
    refine S.sum_mem (fun k _ => S.mul_mem ?_ (hY k l))
    rw [Matrix.smul_apply]
    exact h1 i k
  · rw [Matrix.smul_apply]
    exact h2 l j
end UpperTheory.V.Z.Sym.Glob
