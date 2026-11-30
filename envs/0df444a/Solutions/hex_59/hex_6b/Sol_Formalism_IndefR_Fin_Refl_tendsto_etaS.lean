-- Prove2me | solution 1 for Formalism.IndefR.Fin.Refl.tendsto_etaS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:50:41.298668+00:00
-- url     : https://prove2.me/submissions/f4251654-122e-4c17-89f4-1dd4b95918c3

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Theorems.hex_e6.hex_73.Thm_Formalism_IndefR_Fin_Refl_tendsto_fin
import Theorems.hex_99.hex_16.Thm_Formalism_IndefR_Fin_Refl_etaS_fst
import Theorems.hex_ef.hex_31.Thm_Formalism_IndefR_Fin_Refl_etaS_in
import Theorems.hex_fd.hex_42.Thm_Formalism_IndefR_Fin_Refl_etaS_out
import Theorems.hex_5b.hex_fa.Thm_Formalism_IndefR_Fin_U1_exists_finset_norm_one
import Theorems.hex_d3.hex_52.Thm_Formalism_IndefR_Fin_U1_norm_le_one_iff_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  IsDedekindDomain NumberField Topology Filter Formalism.IndefR.Fin.U1
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Refl
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.Refl
theorem _root_.solution (a : AF F) :
    Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 F)) => etaS S * a) atTop (𝓝 a) := by
  classical
  have h1 : ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (etaS S * a).1 = a.1 := fun S => funext fun w => by
    show piI w (etaS S) * a.1 w = a.1 w
    rw [etaS_fst, one_mul]
  have h2 : Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 F)) => (etaS S * a).2 - a.2) atTop (𝓝 0) := by
    refine tendsto_fin _ fun N hN => ?_
    obtain ⟨S1, hS1⟩ := exists_finset_norm_one (N : F) (Nat.cast_ne_zero.2 hN)
    have hfin := Filter.eventually_cofinite.mp a.2.2
    filter_upwards [Filter.eventually_ge_atTop (S1 ∪ hfin.toFinset)] with S hS v
    show ‖piF v (etaS S) * a.2 v - a.2 v‖ ≤ _
    by_cases hv : v ∈ S
    · rw [etaS_in S v hv, one_mul, sub_self, norm_zero]; exact norm_nonneg _
    · have hv1 : v ∉ S1 := fun h => hv (hS (Finset.mem_union_left _ h))
      have hv2 : v ∉ hfin.toFinset := fun h => hv (hS (Finset.mem_union_right _ h))
      have hN1 := hS1 v hv1
      rw [map_natCast] at hN1
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv2
      rw [etaS_out S v hv, zero_mul, zero_sub, norm_neg, hN1]
      exact (norm_le_one_iff_int v _).2 hv2
  have h3 : Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 F)) => ((a.1, (etaS S * a).2) : Ainf F × Af F)) atTop
      (𝓝 (a.1, a.2)) := tendsto_const_nhds.prodMk_nhds (tendsto_sub_nhds_zero_iff.1 h2)
  have h4 : (fun S : Finset (HeightOneSpectrum (𝓞 F)) => ((a.1, (etaS S * a).2) : Ainf F × Af F)) =
      fun S => etaS S * a := funext fun S => Prod.ext (h1 S).symm rfl
  rw [h4] at h3
  exact h3
end Formalism.IndefR.Fin.Refl
