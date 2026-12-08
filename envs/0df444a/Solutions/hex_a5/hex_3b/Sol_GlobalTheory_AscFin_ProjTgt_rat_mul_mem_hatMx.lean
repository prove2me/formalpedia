-- Prove2me | solution 1 for GlobalTheory.AscFin.ProjTgt.rat_mul_mem_hatMx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:09:43.168322+00:00
-- url     : https://prove2.me/submissions/d7930f93-da7c-4c2e-a665-6477cbceef3e

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
import Theorems.hex_25.hex_48.Thm_GlobalTheory_AscFin_ProjTgt_rat_mul_of_tmul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.ProjTgt
variable {D : D7}
namespace GlobalTheory.AscFin.ProjTgt
theorem _root_.solution {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)} (𝔪 : Ideal (𝓞 D.host.E)) (M : Matrix (Fin m) (Fin m) D.host.E)
    (hM : ∀ t ∈ Λ', M *ᵥ t ∈ Λ') {u : Mx D m n} (hu : u ∈ hatMx (𝔪 • homLat Λ Λ')) :
    HMul.hMul (α := Mx D m m) (β := Mx D m n) (rat M) u ∈ hatMx (𝔪 • homLat Λ Λ') := by
  have hH : ∀ x ∈ 𝔪 • homLat Λ Λ', M * x ∈ 𝔪 • homLat Λ Λ' := by
    intro x hx
    refine Submodule.smul_induction_on hx (fun r hr y hy => ?_) (fun y z hy hz => ?_)
    · have e1 : M * (r • y) = r • (M * y) := Matrix.mul_smul M r y
      rw [e1]
      refine Submodule.smul_mem_smul hr ?_
      intro z hz
      rw [← Matrix.mulVec_mulVec]
      exact hM _ (hy z hz)
    · rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
  have key : hatMx (𝔪 • homLat Λ Λ') ≤ (hatMx (𝔪 • homLat Λ Λ')).comap (mulLeftHom (n := n) (rat M)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro w ⟨α, hα, x, hx, rfl⟩
    refine AddSubgroup.subset_closure ⟨α, hα, M * x, hH x hx, ?_⟩
    exact rat_mul_of_tmul M _ x
  exact AddSubgroup.mem_comap.1 (key hu)
end GlobalTheory.AscFin.ProjTgt
