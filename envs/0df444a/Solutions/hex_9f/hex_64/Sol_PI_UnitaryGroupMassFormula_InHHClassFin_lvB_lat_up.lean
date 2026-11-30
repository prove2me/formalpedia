-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InHHClassFin.lvB_lat_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:30:57.253729+00:00
-- url     : https://prove2.me/submissions/c0163920-6319-4038-90c4-4ef0dbe8e498

import Definitions.hex_83.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_LevelA
import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_86.hex_64.Def_Lemmata_IntegerMulIntegral_IntMulIntegral
import Definitions.hex_74.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_LevelB
import Theorems.hex_ad.hex_92.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_lvB_denom_fam
import Theorems.hex_82.hex_5e.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_lvB_incl_int
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain Formalism.UG Formalism.UG.P PI.InHHClassFin
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace PI.UnitaryGroupMassFormula.InHHClassFin
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.FG) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ y ∈ Formalism.MainNotions.S.lamAf (F := F) L, ∀ i, levelafC E d * y i ∈
      tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F) := by
  classical
  obtain ⟨s, hs⟩ := hL
  obtain ⟨d, hd0, hd⟩ := lvB_denom_fam (F := F) (E := E)
    (fun p : s × Fin n =>
      inclE (F := F) (FiniteAdeleRing (𝓞 F) F) ((p.1 : Fin n → E) p.2))
  refine ⟨d, hd0, ?_⟩
  have hL' : ∀ x ∈ L, ∀ i, levelafC E d * inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (x i) ∈
      tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F) := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact fun i => hd ⟨⟨x, Finset.mem_coe.1 hx⟩, i⟩
    | zero => intro i; simp
    | add x y _ _ hx hy =>
      intro i
      simp only [Pi.add_apply, map_add, mul_add]
      exact add_mem (hx i) (hy i)
    | smul a x _ hx =>
      intro i
      simp only [Pi.smul_apply]
      rw [Algebra.smul_def, map_mul, mul_left_comm]
      exact mul_mem (lvB_incl_int a) (hx i)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    exact fun i => hL' x x.2 i
  | zero => intro i; simp
  | add x y _ _ hx hy =>
    intro i
    simp only [Pi.add_apply, mul_add]
    exact add_mem (hx i) (hy i)
  | smul r y _ hy =>
    intro i
    simp only [Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    rw [mul_left_comm]
    exact mul_mem r.2 (hy i)
end PI.UnitaryGroupMassFormula.InHHClassFin
