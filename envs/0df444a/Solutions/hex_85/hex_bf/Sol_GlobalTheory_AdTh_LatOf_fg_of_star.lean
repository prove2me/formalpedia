-- Prove2me | solution 1 for GlobalTheory.AdTh.LatOf.fg_of_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:07:32.149938+00:00
-- url     : https://prove2.me/submissions/9955810c-f8be-4399-baff-4b785de588d2

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_8d.hex_e4.Thm_Formalism_L2_Pj_barE_eq_star
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.LatOf
open GlobalTheory.LatVac
variable {D : D7}
namespace GlobalTheory.AdTh.LatOf
theorem _root_.solution {n : ℕ} {Λ Λ' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (h : Λ.FG)
    (hs : ∀ v, v ∈ Λ' ↔ star v ∈ Λ) : Λ'.FG := by
  obtain ⟨s, hfin, rfl⟩ := Submodule.fg_def.1 h
  refine Submodule.fg_def.2 ⟨star '' s, hfin.image _, le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hs _).2 (by rw [star_star]; exact Submodule.subset_span hw)
  · have key : ∀ w ∈ Submodule.span (𝓞 D.host.E) s, star w ∈ Submodule.span (𝓞 D.host.E) (star '' s) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw => exact Submodule.subset_span ⟨w, hw, rfl⟩
      | zero => rw [star_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
      | smul c x _ hx =>
        have e : star (c • x) = Formalism.L2.Pj.barE D c • star x := by
          funext i
          change star ((c : D.host.E) * x i) = ((Formalism.L2.Pj.barE D c : 𝓞 D.host.E) : D.host.E) * star (x i)
          rw [star_mul', Formalism.L2.Pj.barE_eq_star]
        rw [e]
        exact Submodule.smul_mem _ _ hx
    have := key _ ((hs v).1 hv)
    rwa [star_star] at this
end GlobalTheory.AdTh.LatOf
