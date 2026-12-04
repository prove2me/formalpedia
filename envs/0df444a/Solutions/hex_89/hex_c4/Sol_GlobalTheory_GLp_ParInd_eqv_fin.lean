-- Prove2me | solution 1 for GlobalTheory.GLp.ParInd.eqv_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:46:07.009803+00:00
-- url     : https://prove2.me/submissions/14d7e908-3631-4e9c-afbe-e09b85d9d11b

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperMulInc
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrincipalCongruenceFixedVectorsIff
import Theorems.hex_16.hex_7a.Thm_GlobalTheory_GLp_ParInd_exists_blocks
import Theorems.hex_a0.hex_e0.Thm_GlobalTheory_GLp_ParInd_entN_map
import Theorems.hex_fb.hex_34.Thm_GlobalTheory_GLp_ParInd_red_val
import Theorems.hex_57.hex_0d.Thm_GlobalTheory_GLp_ParInd_exists_par_lift
import Theorems.hex_3d.hex_0f.Thm_GlobalTheory_GLp_ParInd_eqv_int
import Theorems.hex_0f.hex_76.Thm_GlobalTheory_GLp_ParInd_map_fix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f2.hex_14.Thm_GlobalTheory_GLp_OneLabel_red_val
import Theorems.hex_6a.hex_00.Thm_GlobalTheory_GLp_finite_group_acts_on_fixK1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.ParInd
variable {g : ℕ} [Fact g.Prime] {a b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W]
variable {π : Representation ℂ (GL (Fin (a + b)) ℚ_[g]) V} {σ : Representation ℂ (GL (Fin a) ℚ_[g]) W}
  {ν₁ ν₂ : ℚ_[g]ˣ →* ℂˣ} {Λ : V →ₗ[ℂ] W} {χ : (ZMod g)ˣ →* ℂˣ}
namespace GlobalTheory.GLp.ParInd
theorem _root_.solution (hΛ : Eqv π σ ν₁ ν₂ Λ)
    (h1 : ∀ u : ℤ_[g]ˣ, ν₁ (Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom u) = 1)
    (h2 : ∀ u : ℤ_[g]ˣ, ν₂ (Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom u) =
      χ (Units.map (PadicInt.toZMod (p := g)).toMonoidHom u))
    (p : Gn g (a + b)) (x : Gn g a) (y : Gn g b) (hp : InPar a p.val)
    (hx : ∀ i j : Fin a, x.val i j = entN p.val i j)
    (hy : ∀ i j : Fin b, y.val i j = entN p.val (a + i) (a + j)) (v : V) (hv : v ∈ fixK1 π) :
    Λ (π (lift g _ p) v) = ((χ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ) • σ (lift g a x) (Λ v) := by
  obtain ⟨k, rfl, hk⟩ := exists_par_lift a p hp
  obtain ⟨x', y', hx', hy'⟩ := exists_blocks k hk
  have ex : red g a x' = x := by
    ext i j
    rw [hx, red_val, red_val, entN_map, Matrix.map_apply, hx']
  have ey : red g b y' = y := by
    ext i j
    rw [hy, red_val, red_val, entN_map, Matrix.map_apply, hy']
  rw [← ((GlobalTheory.GLp.finite_group_acts_on_fixK1 g _ V π).2 v hv).2.1, eqv_int hΛ h1 h2 k x' y' hk hx' hy', ey,
    ((GlobalTheory.GLp.finite_group_acts_on_fixK1 g _ W σ).2 _ (map_fix hΛ h1 h2 v hv)).2.1, ex]
end GlobalTheory.GLp.ParInd
