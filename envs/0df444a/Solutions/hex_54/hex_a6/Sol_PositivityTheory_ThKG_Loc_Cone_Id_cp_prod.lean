-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.cp_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:08:41.404371+00:00
-- url     : https://prove2.me/submissions/7778cfd5-815e-497a-b804-9d0b39f6b291

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_d1.hex_37.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_loc_ne
import Theorems.hex_39.hex_28.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_loc_self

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
theorem solution (S : Finset (HeightOneSpectrum (𝓞 E))) (y : ∀ w : HeightOneSpectrum (𝓞 E), (w.adicCompletion E)ˣ)
    (u : HeightOneSpectrum (𝓞 E)) : cp F u ((∏ w ∈ S, locIdele F w (y w) : (AE F E)ˣ) : AE F E) = by
      classical exact if u ∈ S then (y u : u.adicCompletion E) else 1 := by
  classical
  rw [Units.coe_prod, map_prod]
  split_ifs with h
  · rw [Finset.prod_eq_single_of_mem u h fun w _ hw => cp_loc_ne hw.symm _, cp_loc_self]
  · exact Finset.prod_eq_one fun w hw => cp_loc_ne (fun e : u = w => h (e ▸ hw)) _
