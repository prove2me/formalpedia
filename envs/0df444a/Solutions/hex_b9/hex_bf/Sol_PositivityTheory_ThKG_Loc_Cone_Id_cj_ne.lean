-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.cj_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:28:08.077125+00:00
-- url     : https://prove2.me/submissions/84c661a2-f8d1-41df-8aa5-ab55594e170c

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_a5.hex_c7.Thm_PositivityTheory_ThKG_Loc_Cone_Id_mem_cj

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
variable (hσ : ∀ x, σ (σ x) = x)
theorem solution {𝔞 : FI E} (h : 𝔞 ≠ 0) : cj hσ 𝔞 ≠ 0 := by
  exact fun e => h (FractionalIdeal.eq_zero_iff.2 fun x hx => by
    have : σ x ∈ cj hσ 𝔞 := (mem_cj hσ).2 (by rwa [hσ])
    rw [e, FractionalIdeal.mem_zero_iff] at this
    exact (map_eq_zero σ).1 this)
