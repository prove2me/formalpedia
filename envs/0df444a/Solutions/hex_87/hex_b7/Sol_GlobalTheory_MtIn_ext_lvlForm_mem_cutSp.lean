-- Prove2me | solution 1 for GlobalTheory.MtIn.ext_lvlForm_mem_cutSp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:35.545538+00:00
-- url     : https://prove2.me/submissions/6d4bfdc1-bc1e-4480-8aae-7a14e60b81b4

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Theorems.hex_b8.hex_46.Thm_Formalism_IndefR_Bridge_ClassPres_extL_apply
import Theorems.hex_26.hex_61.Thm_Formalism_IndefR_Bridge_ClassPres_extMem_holds
import Theorems.hex_39.hex_65.Thm_GlobalTheory_MtIn_lvlForm_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtIn
variable {G Γ W K : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Field K] [NumberField K]
  [StarRing K] {ι : Γ →* G} {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (pres : Bridge.ClassPres ι S σ ρ J χ) {Q : Subgroup G} {ch : Q →* ℂˣ} {G₀ : Type} [Group G₀] [Fintype G₀]
  {act : Representation K G₀ S.Forms} (tie : Bridge.ActTie ι pres Q ch act) (P : Subgroup G₀) (ψ : P →* Kˣ)
theorem solution (x : Fin (S.lvlDim act P ψ) → K) :
    pres.ext (lvlForm S act P ψ x).1 ∈ cutSp ι ρ J χ Q ch tie.red P ((Units.map σ.toMonoidHom).comp ψ) := by
  refine Submodule.mem_inf.2 ⟨Bridge.ClassPres.extMem_holds pres _, ?_⟩
  intro κ hκ h
  have e1 := tie.act_eq (tie.red κ) κ rfl (lvlForm S act P ψ x)
  have e2 : act (tie.red κ) (lvlForm S act P ψ x) = ((ψ ⟨tie.red κ, hκ⟩ : Kˣ) : K) • lvlForm S act P ψ x :=
    lvlForm_eig x ⟨tie.red κ, hκ⟩
  rw [e2, ← Bridge.ClassPres.extL_apply, map_smulₛₗ, Bridge.ClassPres.extL_apply] at e1
  have e3 := congrFun e1 h
  simp only [Pi.smul_apply, Bridge.g0Act] at e3
  have h1 : ((ch κ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe, Units.val_mul, RingHom.id_apply,
    RingHom.toMonoidHom_eq_coe]
  rw [mul_smul, e3, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
