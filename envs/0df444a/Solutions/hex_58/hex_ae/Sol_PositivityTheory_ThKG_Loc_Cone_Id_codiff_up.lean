-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.codiff_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:28:59.234643+00:00
-- url     : https://prove2.me/submissions/15b728ca-aee4-4bf8-bf45-70c72998eede

import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Definitions.hex_e1.hex_a8.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealB
import Theorems.hex_16.hex_80.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inD_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_9a.hex_f0.Thm_GlobalTheory_LFun_valuation_up
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.StdDual (codiff codiff_ne_zero)
namespace PositivityTheory.ThKG.Loc.Cone.Id
theorem _root_.solution (hu : Algebra.Unramified (𝓞 F) (𝓞 E)) {w : HeightOneSpectrum (𝓞 E)} {x : F}
    (hx : (w.under (𝓞 F)).valuation F x = exp (-count F (w.under (𝓞 F)) (codiff F))) :
    w.valuation E (algebraMap F E x) = exp (-count E w (codiff E)) := by
  refine exp_count_eq codiff_ne_zero codiff_ne_zero (algebraMap F E) (fun t ht => ?_) (fun t ht => ?_)
    (fun s t e => by rw [valuation_up rfl, valuation_up rfl, e]) hx
  · refine (inD_iff _).1 fun o => ?_
    rw [← Algebra.trace_trace (S := F), mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    exact (inD_iff t).2 ht ⟨Algebra.trace F E o, Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe o)⟩
  · have : Module.Finite (𝓞 F) (𝓞 E) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have htop : differentIdeal (𝓞 F) (𝓞 E) = ⊤ := by
      by_contra hn
      obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hn
      exact (not_dvd_differentIdeal_iff (A := 𝓞 F) (P := P)).2 inferInstance (Ideal.dvd_iff_le.2 hle)
    have e := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E)
    rw [htop, Ideal.top_mul] at e
    rw [← coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at ht
    rw [← coeIdeal_differentIdeal ℤ ℚ E (𝓞 E), e]
    obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ht
    exact (FractionalIdeal.mem_coeIdeal _).2 ⟨algebraMap _ _ c, Ideal.mem_map_of_mem _ hc, rfl⟩
end PositivityTheory.ThKG.Loc.Cone.Id
