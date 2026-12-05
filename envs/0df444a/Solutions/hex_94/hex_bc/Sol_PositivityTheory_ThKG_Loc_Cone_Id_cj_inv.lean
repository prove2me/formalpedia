-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.cj_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:36:33.916234+00:00
-- url     : https://prove2.me/submissions/bfa25b1d-cf4e-4649-af59-c91234fbb7e7

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_b9.hex_bf.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cj_ne
import Theorems.hex_a5.hex_c7.Thm_PositivityTheory_ThKG_Loc_Cone_Id_mem_cj
import Theorems.hex_ac.hex_ad.Thm_PositivityTheory_ThKG_Loc_Cone_Id_mem_one_conj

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
theorem solution {𝔞 : FI E} (h : 𝔞 ≠ 0) : cj hσ 𝔞⁻¹ = (cj hσ 𝔞)⁻¹ := by
  exact FractionalIdeal.ext fun x => by
    rw [mem_cj, FractionalIdeal.mem_inv_iff h, FractionalIdeal.mem_inv_iff (cj_ne hσ h)]
    constructor
    · intro H y hy
      have := mem_one_conj (σ := σ) (H _ hy)
      rwa [map_mul, hσ, hσ] at this
    · intro H y hy
      have := mem_one_conj (σ := σ) (H (σ y) ((mem_cj hσ).2 (by rwa [hσ])))
      rwa [map_mul, hσ] at this
