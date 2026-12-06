-- Prove2me | solution 2 for P2M_GlobalTheory_FunObj_Comparison__local_factors_9085b5e9d1a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:38:58.044682+00:00
-- url     : https://prove2.me/submissions/fb1b5553-d42d-45af-9b4b-76ee8615751a

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_4d.hex_ea.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_cosetSet_221b1b3d9f79
import Theorems.hex_58.hex_9b.Thm_P2M_GlobalTheory_FunObj_Comparison__cosetSet_of_notMem_3977f386d248
import Theorems.hex_9a.hex_7c.Thm_P2M_GlobalTheory_FunObj_Comparison__omega_eq_prod_stepFn_fec66044c1d4
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
open Classical
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution {G : GridData L sc} (B : Frames G) (t : T) {μ₀ : T} (hL : L.Is μ₀) :
    (∀ e : AE D, IsIdemSum e G.pl.W0 → ∀ (i : ℕ) (hi : i < D.R.m) (κ : G.CosAt i)
      (x : Mx D (G.V (.grid i 0)).rank (G.V (.grid (i + 1) 0)).rank), IsHalf e x →
      (x ∈ cosSet e κ ↔ ∀ w ∈ G.pl.W0,
        B.coord t w (X := (i, 0)) (Y := (i + 1, 0)) ⟨hi.le, Nat.zero_le _⟩ ⟨hi, Nat.zero_le _⟩
          (x.map (cpt (D := D) w ∘ toEAf D)) ∈ cosetSet t w B hi κ)) ∧
    (∀ w ∉ G.pl.W0, ∀ (i : ℕ) (hi : i < D.R.m) (κ : G.CosAt i), cosetSet t w B hi κ = {x | IntM x}) ∧
    ∀ (j : ℕ) (hj : j < D.R.m) (b : ℕ) (hb : b = D.R.r + (j + 1) * D.R.t)
      (N : Matrix (Fin b) (Fin (Yc D j).rank) (EAf D)), IsIntM N →
      omegaG (L.datYt t j L.triv) (L.chi (j + 1)) (fun PP => redM PP N) *
          omegaQ (L.Q t) D.R.r (L.xiR t) 1 (fun PP => redM PP N) =
        ∏ w ∈ L.Pg ∪ L.Q t, stepFn L t w j
          ((N.map (cpt (D := D) w)).submatrix (ixOf G t w hb) (ixOf G t w (rank_Yc hj.le))) :=
  ⟨fun _ he _ hi κ _ hx => mem_cosSet_iff_cosetSet B t hL he hi κ hx, fun w hw _ hi κ => cosetSet_of_notMem B t w hL hw hi κ,
    fun j hj _ hb N hN => omega_eq_prod_stepFn G t hL hj (rank_Yc hj.le) hb (r_le_Y j) N hN⟩
end GlobalTheory.FunObj.Comparison₂
