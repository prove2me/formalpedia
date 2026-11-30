-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.Sd.no_sd_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:32:40.546755+00:00
-- url     : https://prove2.me/submissions/7eee2b24-ac21-4ccb-aee9-7016066acefe

import Mathlib
import Definitions.hex_9a.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ChiZeroRight
import Definitions.hex_0d.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ComponentsOfD1EqZero
import Theorems.hex_88.hex_dc.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_exists_not_mem_oev
import Theorems.hex_cf.hex_b5.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_coe_ObS
import Theorems.hex_ca.hex_3b.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isCompact_obox
import Theorems.hex_05.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isOpen_obox
import Theorems.hex_a2.hex_f6.Thm_PI_VolStabSW_HasDens_sub
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_PI_VolStabSW_secondCountable_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp PI.UnitaryGroupMassFormula.LocJacTyp.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain Topology Filter PI.LocJacTyp
open PI.VolStabSW.SdUniqW
open scoped TensorProduct
attribute [local instance] PI.VolStabSW.secondCountable_Fv PI.VolStabSW.locallyCompact_Fv finDim
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) (ψ : AddChar (AF F) ℂ)
variable [SecondCountableTopology (Fv F v ⊗[F] E)]
namespace PI.UnitaryGroupMassFormula.LocJacTyp.Sd
theorem _root_.solution (ι : Type) [Fintype ι] [Nonempty ι] (htriv : ∀ r, psiV F ψ v r = 1) :
    ¬ ∃ μ : Measure (ι → Fv F v ⊗[F] E), SelfDual μ (chi (E := E) v ψ ι) := by
  classical
  rintro ⟨μ, hμ⟩
  have := hμ.1
  obtain ⟨t0, ht0⟩ := exists_not_mem_oev (E := E) v
  obtain ⟨i0⟩ := ‹Nonempty ι›
  set t : ι → Fv F v ⊗[F] E := Pi.single i0 t0
  set L := ObS (E := E) v ι
  have hLo : IsOpen (L : Set (ι → Fv F v ⊗[F] E)) := by rw [coe_ObS]; exact isOpen_obox v ι
  have hLc : IsCompact (L : Set (ι → Fv F v ⊗[F] E)) := by rw [coe_ObS]; exact isCompact_obox v ι
  have hcl : IsClopen (L : Set (ι → Fv F v ⊗[F] E)) := ⟨AddSubgroup.isClosed_of_isOpen L hLo, hLo⟩
  have hnt : -t ∉ L := by
    intro h
    have h2 : t ∈ L := by simpa using L.neg_mem h
    rw [← SetLike.mem_coe, coe_ObS] at h2
    exact ht0 (by simpa [t] using h2 i0 trivial)
  set f : (ι → Fv F v ⊗[F] E) → ℂ := (L : Set (ι → Fv F v ⊗[F] E)).indicator (fun _ => (1 : ℂ))
  have hfc : Continuous f := by
    rw [show f = (L : Set _).piecewise (fun _ => (1 : ℂ)) (fun _ => 0) from
      (Set.piecewise_eq_indicator).symm]
    exact continuous_const.piecewise (by simp [hcl.frontier_eq]) continuous_const
  have hfs : HasCompactSupport f := HasCompactSupport.intro hLc fun x hx => Set.indicator_of_notMem hx _
  have hfi : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs
  have hχ1 : ∀ x y, chi (E := E) v ψ ι x y = 1 := fun x y => htriv _
  have hT : ∀ y, ∫ x, (f x - f (x - t)) * chi (E := E) v ψ ι x y ∂μ = 0 := by
    intro y
    simp only [hχ1, mul_one]
    rw [integral_sub hfi (hfi.comp_sub_right t), integral_sub_right_eq_self, sub_self]
  have hI : Integrable (fun y => ∫ x, (f x - f (x - t)) * chi (E := E) v ψ ι x y ∂μ) μ := by
    simp only [hT]; exact integrable_zero _ _ _
  have h := hμ.2 (fun x => f x - f (x - t)) (hfc.sub (hfc.comp (continuous_id.sub continuous_const)))
    (hfs.sub (hfs.comp_homeomorph (Homeomorph.subRight t))) hI 0
  simp only [hT, zero_mul, integral_zero, neg_zero, zero_sub] at h
  have h1 : f 0 = 1 := by simp [f, L.zero_mem]
  have h2 : f (-t) = 0 := Set.indicator_of_notMem hnt _
  rw [h1, h2] at h
  norm_num at h
end PI.UnitaryGroupMassFormula.LocJacTyp.Sd
