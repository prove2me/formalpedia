-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TowerModel.nonempty_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:59:55.952632+00:00
-- url     : https://prove2.me/submissions/1e0620ae-c7cf-4051-a5bf-ce3400ef3a91

import Mathlib
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepsOnto
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopMultAndExtVInjective
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OntoOfSurjectiveDescents
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_f3.hex_f0.Thm_GlobalTheory_Ker_exists_infFam_and_stdChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TowerModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Core.Rk.TowerModel
theorem _root_.solution (D : D7) (L : LevCh D Unit) (hY : ∀ j, Nonempty (DSModel (Yc D j) (parB (Ptw D) (min j D.R.m))))
    (hX : Nonempty (DSModel D.sp.X' (parB (Ptw D) D.R.m))) :
    ∃ W : Tower D, W.toLevCh = L ∧ IsInfFam W.θ ∧ IsStdChar D W.ψ (-1) ∧ ¬ W.Pre := by
  obtain ⟨MX⟩ := hX
  obtain ⟨⟨θ, hθ⟩, ψ, hψ⟩ := GlobalTheory.Ker.exists_infFam_and_stdChar D
  exact ⟨{ toLevCh := L, θ := θ, ψ := ψ, MY := fun j => (hY j).some, MX := MX, νY := fun _ => 0, fdY := fun _ => ∅,
           νX := 0, fdX := ∅, ωY := fun _ => 1, ωX := 1, vac := fun _ => 0, vacX := 0, vY := fun _ => 0, vX := 0,
           ItY := fun _ => 0, ItX := 0, ioY := fun _ => 0, ioX := 0 }, rfl, hθ, hψ, fun h => h.ItX.ne rfl⟩
end GlobalTheory.Core.Rk.TowerModel
